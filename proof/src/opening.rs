//! Openings for the late-prime experiment. Both input forms reveal all
//! integers. The commitment always absorbs the original words in wire order.
use crate::{
    field::{
        Element, Field, Projection, Public, Table, Trace, CANDIDATE_LIMIT, FREE_BITS, HORNER,
        PRIME_LOWER_BITS,
    },
    plan::{Gate, Layout, Plan},
    record,
    tape::{Boundary, Changes, Tape, TapeInputs},
};
use std::{borrow::Borrow, fmt::Write as _};

mod fresh;
pub use fresh::{Opening, VerificationOrder};
mod prepared;
pub use prepared::PreparedProjection;
#[cfg(test)]
mod replies;
#[cfg(test)]
pub(crate) use replies::{Batch as ReplyBatch, PreparedReplies};

fn integer_header(graph: &Plan, nonce: &[u8; 32], mut emit: impl FnMut(&[u8])) {
    emit(b"No/integer-opening/v1");
    emit(&graph.digest());
    emit(nonce);
}

pub(crate) fn integer_hasher(graph: &Plan, nonce: &[u8; 32]) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    integer_header(graph, nonce, |bytes| {
        h.update(bytes);
    });
    h
}

impl Plan {
    pub fn bounds(&self, t: u64) -> Result<String, String> {
        if t == 0 {
            return Err("expected a positive 64-bit root budget".into());
        }
        let graph = self;
        let mut bits = 0;
        for e in &graph.gates {
            let exponent = match e {
                Gate::Add(_) => graph.bits + 1,
                Gate::Mul(_) => graph.bits * 2,
                Gate::Eq(_) => graph.bits,
                Gate::Lt(_) | Gate::Le(_) | Gate::Ne(_) => 0,
            };
            bits = bits.max(exponent);
        }
        let bad = bits.saturating_sub(1) / PRIME_LOWER_BITS;
        let draws = u128::from(t) * u128::from(CANDIDATE_LIMIT);
        let denominator = 1u128 << FREE_BITS;
        let numerator = (draws * bad as u128).min(denominator);
        Ok(format!(
        "projection_only width={} B={bits} bad_primes={bad} roots={t} draws={draws} upper={numerator}/{denominator}",
        graph.bits
    ))
    }

    /// Check a full assignment and encode only the retained private words.
    pub fn boundary(&self, full: &str) -> Result<String, String> {
        Tape::compile(self)?.encode_boundary(full_line(full)?)
    }
    /// Parse a full assignment or validate the exact reconstruction of a
    /// compact boundary. Full assignments may be committed before validation.
    pub fn record(&self, input: &str) -> Result<Record<'_>, String> {
        self.opening(input)?.decode(None)
    }
}

pub(crate) fn full_line(input: &str) -> Result<&str, String> {
    let mut lines = input.lines();
    let line = lines.next().ok_or("missing record")?;
    if lines.next().is_some() {
        return Err("expected exactly one revision".into());
    }
    Ok(line)
}

pub struct Record<'a> {
    graph: &'a Plan,
    payload: Payload<Boundary<'a>>,
}

// Full assignments may be committed before checking. A compact input
// is accepted only after every bounded integer obligation succeeds.
enum Payload<C> {
    Full(Vec<Vec<u64>>),
    Compact(C),
}

impl<'a> Record<'a> {
    fn kind(&self) -> &'static str {
        match self.payload {
            Payload::Compact(_) => "reconstructed",
            Payload::Full(_) => "full",
        }
    }

    fn check(&self, required: impl Fn(usize) -> bool) -> Result<(), String> {
        if let Payload::Full(words) = &self.payload {
            self.graph.check_words(words, required)?;
        }
        Ok(())
    }

    fn emit_payload(&self, mut emit: impl FnMut(&[u8])) {
        let mut word = |w: &[u64]| self.graph.emit_word(w, &mut emit);
        match &self.payload {
            Payload::Full(words) => words.iter().for_each(|w| word(w)),
            Payload::Compact(b) => b.visit(word),
        }
    }

    #[cfg(test)]
    pub(crate) fn message_bytes(&self, nonce: &[u8; 32]) -> Vec<u8> {
        let mut bytes = Vec::new();
        let mut collect = |part: &[u8]| bytes.extend_from_slice(part);
        integer_header(self.graph, nonce, &mut collect);
        self.emit_payload(collect);
        bytes
    }

    #[cfg(test)]
    pub(crate) fn checked_tape(self) -> Result<(Tape<'a>, Vec<u64>), String> {
        self.into_tape(None)
    }

    fn into_tape(self, hash: Option<&mut blake3::Hasher>) -> Result<(Tape<'a>, Vec<u64>), String> {
        match self.payload {
            Payload::Compact(b) => Ok(match hash {
                Some(h) => b.into_tape(Some(&mut |_, word| self.graph.absorb_word(h, word))),
                None => b.into_tape(None),
            }),
            Payload::Full(words) => {
                if let Some(h) = hash {
                    self.graph.absorb(h, &words);
                }
                let tape = Tape::compile(self.graph)?;
                let compact = tape.compact(words)?;
                Ok((tape, compact))
            }
        }
    }

    fn digest_with_payload(&self, mut h: blake3::Hasher) -> [u8; 32] {
        self.emit_payload(|bytes| {
            h.update(bytes);
        });
        *h.finalize().as_bytes()
    }

    /// BLAKE3 of the expanded little-endian integer payload alone.
    /// For independent encoding checks, not a statement commitment.
    pub fn payload_digest(&self) -> [u8; 32] {
        self.digest_with_payload(blake3::Hasher::new())
    }

    /// Bind the exact statement, caller-supplied 32-byte nonce and every
    /// integer in declaration order before field selection.
    pub fn root(&self, nonce: &[u8; 32]) -> [u8; 32] {
        self.digest_with_payload(integer_hasher(self.graph, nonce))
    }
}

impl Record<'_> {
    /// Build the canonical projected column or check it against a pinned root.
    pub fn trace(
        &self,
        nonce: &[u8; 32],
        check: Option<([u8; 32], &[u8])>,
    ) -> Result<String, String> {
        let r = self;
        let graph = self.graph;
        let root = self.root(nonce);
        let digest = blake3::Hash::from_bytes(root).to_hex();
        if check.is_some_and(|(pin, _)| pin != root) {
            return Err("integer commitment mismatch".into());
        }
        let field = Field::select(&root)?;
        let expanded;
        let words = match &r.payload {
            Payload::Full(w) => w,
            Payload::Compact(b) => {
                expanded = b.materialize();
                &expanded
            }
        };
        let values: Vec<_> = words.iter().map(|w| field.project(w)).collect();
        let mut column = format!("NO-TRACE-1 {digest} {} {}", field.modulus(), values.len());
        for &x in &values {
            column.push('\n');
            for limb in field.canonical(x).iter().rev() {
                write!(column, "{limb:016x}").unwrap();
            }
        }
        let Some((_, supplied)) = check else {
            return Ok(column);
        };
        column.push('\n');
        if supplied != column.as_bytes() {
            return Err("noncanonical or mismatched wire column".into());
        }
        r.check(|_| true)?;
        for e in &graph.gates {
            if !record::residue(e, &values, &field) {
                return Err(e.error());
            }
        }
        let link = field.link(root, words, &values)?;
        Ok(format!(
            "verified {} opening root={digest} q={} attempts={} {link}",
            r.kind(),
            field.modulus(),
            field.attempts
        ))
    }
}

// For every opening point z, the five column polynomials evaluated at z
// equal the Lagrange weights pulled through the row gather and the affine
// definitions, then paired with the retained (including public) inputs.
// Over the original domain, inactive rows have zero in all five columns.
// Release the compact words and any owned recipe before composition and FRI.
fn tape_opening<'a>(
    field: &Field,
    layout: Layout,
    tape: impl Borrow<Tape<'a>>,
    inputs: TapeInputs,
    used: usize,
    n: usize,
    point: Element,
) -> Result<([Element; 5], usize), String> {
    let seeds = field.reverse_lagrange(n, used, point);
    inputs.open(tape.borrow(), layout, field, seeds)
}

fn word_bytes(words: &Vec<Vec<u64>>) -> usize {
    words.capacity() * size_of::<Vec<u64>>()
        + words
            .iter()
            .map(|w| w.capacity() * size_of::<u64>())
            .sum::<usize>()
}

#[cfg(test)]
fn compare_openings(shape: &str, graph: &Plan, words: Vec<Vec<u64>>) -> usize {
    let root = [47; 32];
    let f = Field::select(&root).unwrap();
    let gates = &graph.gates;
    let wires: Vec<_> = words.iter().map(|w| f.project(w)).collect();
    let reference = f.audit(gates, &wires, None, root).unwrap();
    let tape = Tape::compile(graph).unwrap();
    let (table, rows) = f.trace_rows(gates, |i| f.project(&words[i]), 0).unwrap();
    let n = table[0].len();
    // Direct streaming control. Pack all words like the compact inputs and
    // accumulate five scalars from the same prefix products. No dense
    // wire projection, recipe, or adjoint storage is needed.
    let limbs = graph.bits / 16;
    let flat = words.concat();
    let flat_full_bytes = flat.capacity() * size_of::<u64>();
    let streamed = |point| {
        let mut out = [crate::field::ZERO; 5];
        let project = |i: usize| f.project(&flat[i * limbs..(i + 1) * limbs]);
        let gather = gates
            .iter()
            .rev()
            .filter_map(|&gate| f.trace_row(gate, project));
        for (row, w) in gather.zip(f.reverse_lagrange(n, rows, point)) {
            for (acc, x) in out.iter_mut().zip(row) {
                *acc = f.add(*acc, f.mul(w, x));
            }
        }
        Ok(out)
    };
    let direct = f
        .quotient(table, root, Trace::Expanded, false, Some(streamed))
        .unwrap();
    assert_eq!(direct.statement, reference.statement);
    assert_eq!(direct.proof, reference.proof);
    drop(flat);
    let full_bytes = word_bytes(&words);
    let compact = tape.compact(words).unwrap();
    let (table, replay_rows) = f
        .trace_table(tape.rows(Layout::Expanded, &f, &compact).unwrap(), 0)
        .unwrap();
    assert_eq!(replay_rows, rows);
    let forward = tape.live_slots();
    let compact_bytes = compact.capacity() * size_of::<u64>();
    let tape_bytes = tape.bytes();
    let mut adjoints = 0;
    let open = |point| {
        let (values, cells) = tape_opening(
            &f,
            Layout::Expanded,
            tape,
            TapeInputs::Packed(compact, None),
            rows,
            n,
            point,
        )?;
        adjoints = cells;
        Ok(values)
    };
    let proof = f
        .quotient(table, root, Trace::Expanded, false, Some(open))
        .unwrap();
    assert_eq!(adjoints, 3 * forward);
    assert_eq!(proof.statement, reference.statement);
    assert_eq!(proof.proof, reference.proof);
    let projection = Projection::Dense {
        wires: &wires,
        rows: &mut gates.iter().filter_map(|g| g.row()),
    };
    f.verify_quotient_fri(
        root,
        Public::parse(&reference.statement).unwrap(),
        &proof.proof,
        Some(projection),
    )
    .unwrap();
    println!(
        "{shape} rows={rows} forward_elements={forward} stream_elements={rows} \
         horner_elements={} lagrange_elements={} tape_elements={} \
         adjoint_elements={adjoints} full_bytes={full_bytes} flat_full_bytes={flat_full_bytes} \
         compact_bytes={compact_bytes} tape_bytes={tape_bytes}",
        5 * n,
        rows + 3 * wires.len(),
        rows + adjoints,
    );
    adjoints
}

#[test]
fn wide_tapes_open_after_early_comparisons_and_reuse() {
    // q = (x+y)*k, z = q+q, t = z+k. Reading z before its definition
    // keeps it at the boundary. Its ring rows reuse x and y's slots.
    for (width, zeros) in [(272, 78), (512, 150)] {
        let k = "0".repeat(zeros);
        let graph = Plan::parse(&format!(
            "NO-NAT-1 {width}\nv\nv\nk 1{k}\nv\nv\nv\nv\n\
             lt 2 5\nadd 0 1 3\nmul 2 3 4\nle 4 5\nadd 4 4 5\nadd 5 2 6\neq 6 6\n"
        ))
        .unwrap();
        let words = graph
            .words(&format!("$values 2 3 5 5{k} 10{k} 11{k}"))
            .unwrap();
        assert!(graph.gates.iter().all(|e| record::exact(e, &words)));
        // A change above bit 256 in the replayed product must be caught
        // before projecting to the (smaller) selected field.
        assert!(words[2][16..].iter().any(|&x| x != 0));
        let mut wrong = words.clone();
        wrong[4][16] ^= 1;
        assert!(Tape::compile(&graph).unwrap().compact(wrong).is_err());
        let cells = compare_openings(&format!("wide-{width}"), &graph, words);
        assert!(cells <= 3 * 3);
    }
}

#[test]
fn narrow_tapes_open_like_horner_and_dense_projection() {
    for count in [7, 64, 257] {
        for shape in ["chain", "fanout", "fresh"] {
            let mut source = String::from("NO-NAT-1 16\nv\n");
            let mut words = vec![vec![3]];
            for i in 0..count {
                let x = match shape {
                    "chain" => words.len() - 1,
                    "fanout" => 0,
                    _ => {
                        source.push_str("v\n");
                        words.push(vec![i + 1]);
                        words.len() - 1
                    }
                };
                writeln!(source, "v\nadd {x} 0 {}", words.len()).unwrap();
                words.push(vec![words[x][0] + 3]);
            }
            let graph = Plan::parse(&source).unwrap();
            // Match the exact allocation used by Plan::words.
            words.shrink_to_fit();
            let adjoints = compare_openings(shape, &graph, words);
            // At most the shared input, the current operand, and the
            // destination are live. Each requires three column weights.
            assert!(adjoints <= 3 * 3, "{shape} {count}: {adjoints}");
        }
    }
}

pub enum Producer {
    Tape { stats: bool },
    Horner,
}

pub struct Proof {
    pub statement: String,
    pub proof: Vec<u8>,
    pub stats: Option<String>,
}

impl Record<'_> {
    /// Prove the residual trace of the committed assignment. Both algorithms
    /// produce identical statements and proof bytes for a fixed pin and layout.
    pub fn prove(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        producer: Producer,
    ) -> Result<Proof, String> {
        self.prove_with_layout(pin, nonce, Layout::Residual, producer)
    }

    /// Select the committed rows independently of the opening algorithm.
    /// Expanded uses every ring gate and the original NO-FRI-4 transcript.
    pub fn prove_with_layout(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        producer: Producer,
    ) -> Result<Proof, String> {
        self.produce(pin, nonce, layout, producer, None, Field::extend)
    }

    /// Prove this record using a checked second endpoint for the column
    /// openings. Both records must use the same plan. All projections and
    /// weights are recomputed in this record's field and transcript.
    pub fn prove_from(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        previous: Record<'_>,
    ) -> Result<Proof, String> {
        if previous.graph.digest() != self.graph.digest() {
            return Err("previous record uses a different plan".into());
        }
        let (_, old) = previous.into_tape(None)?;
        self.produce(
            pin,
            nonce,
            layout,
            Producer::Tape { stats: true },
            Some(Changes::new(old)),
            Field::extend,
        )
    }

    fn produce<C: crate::field::Extended>(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        producer: Producer,
        changes: Option<Changes>,
        extend: impl FnOnce(&Field, &mut Table, Element) -> Result<C, String>,
    ) -> Result<Proof, String> {
        let r = self;
        let graph = r.graph;
        if let Producer::Tape { stats } = producer {
            let storage = stats.then(|| match &r.payload {
                Payload::Full(words) => (word_bytes(words), 0, 0),
                Payload::Compact(b) => (0, b.peak_words(), b.index_bytes()),
            });
            let mut hash = integer_hasher(graph, nonce);
            let (tape, compact) = r.into_tape(Some(&mut hash))?;
            if *hash.finalize().as_bytes() != pin {
                return Err("integer commitment mismatch".into());
            }
            return prove_tape(
                tape,
                TapeInputs::Packed(compact, changes),
                pin,
                layout,
                storage,
                extend,
            );
        }
        let root = r.root(nonce);
        if pin != root {
            return Err("integer commitment mismatch".into());
        }
        ring_rows(graph)?;
        let field = Field::select(&root)?;
        r.check(|_| true)?;
        let (tape, words) = match r.payload {
            Payload::Full(words) => (Tape::compile(graph)?, words),
            Payload::Compact(b) => {
                let words = b.materialize();
                (b.into_recipe(), words)
            }
        };
        let values: Vec<_> = words.iter().map(|w| field.project(w)).collect();
        drop(words);
        let rows = tape
            .committed(layout)
            .map(|row| field.gather(row, |i| values[i]));
        let (table, used) = field.trace_table(rows, 0)?;
        let cert = field.quotient(table, root, Trace::new(layout, used), false, HORNER)?;
        Ok(Proof {
            statement: cert.statement,
            proof: cert.proof,
            stats: None,
        })
    }
}

// A one-shot producer consumes its tape at the opening. A revision
// session lends the same compiled recipe and supplies fresh checked inputs.
pub(crate) fn prove_tape<'a, C: crate::field::Extended>(
    recipe: impl Borrow<Tape<'a>>,
    mut inputs: TapeInputs,
    root: [u8; 32],
    layout: Layout,
    storage: Option<(usize, usize, usize)>,
    extend: impl FnOnce(&Field, &mut Table, Element) -> Result<C, String>,
) -> Result<Proof, String> {
    let tape = recipe.borrow();
    let graph = tape.graph;
    let expanded = ring_rows(graph)?;
    let field = Field::select(&root)?;
    let mut report = None;
    let residuals = if storage.is_some() {
        tape.gates().count()
    } else {
        0
    };
    let (table, used) = inputs.table(tape, layout, &field)?;
    let (compact_bytes, changes) = inputs.storage();
    let extra = changes.map(|c| (c.count(), c.bytes()));
    let forward = tape.live_slots() + changes.map_or(0, Changes::forward_elements);
    let n = table[0].len();
    let width = graph.wires.len();
    let flat_full_bytes = width * (graph.bits / 16) * size_of::<u64>();
    let slots = tape.slots();
    let supplied = tape.supplied();
    let tape_bytes = tape.bytes();
    let mut adjoints = 0;
    let open = |point| {
        let (values, cells) = tape_opening(&field, layout, recipe, inputs, used, n, point)?;
        adjoints = cells;
        Ok(values)
    };
    let cert = field.quotient_with(
        table,
        root,
        Trace::new(layout, used),
        false,
        Some(open),
        extend,
    )?;
    // Opening buffers only. Model a dense Lagrange transpose with the
    // same active prefix products as the live tape for a fair comparison.
    if let Some((full_bytes, exact_words, exact_index_bytes)) = storage {
        let omitted = expanded - used;
        let mut stats = format!(
            "witness_slots={} tape_slots={slots} supplied_slots={supplied} events={} tape_events={residuals} \
             expanded_rows={expanded} omitted_rows={omitted} ring_rows={used} domain={n} forward_elements={forward} coefficient_copies=0 \
             horner_elements={} lagrange_elements={} stream_elements={used} \
             tape_elements={} adjoint_elements={adjoints} full_bytes={full_bytes} \
             exact_words={exact_words} exact_index_bytes={exact_index_bytes} flat_full_bytes={flat_full_bytes} compact_bytes={compact_bytes} tape_bytes={tape_bytes}",
            graph.wires.iter().filter(|k| k.is_none()).count(),
            graph.gates.len(),
            5 * n,
            used + 3 * width,
            used + adjoints,
        );
        if let Some((count, bytes)) = extra {
            write!(stats, " delta_products={count} delta_bytes={bytes}").unwrap();
        }
        report = Some(stats);
    }
    Ok(Proof {
        statement: cert.statement,
        proof: cert.proof,
        stats: report,
    })
}

// A reduction can eliminate the entire ring trace, but it cannot turn an
// unrelated comparison-only statement into a ring proof.
pub(crate) fn ring_rows(plan: &Plan) -> Result<usize, String> {
    let count = plan.gates.iter().filter(|g| g.row().is_some()).count();
    if count == 0 {
        Err("expected at least one ring gate".into())
    } else {
        Ok(count)
    }
}

fn parse_claim(public: &str, bytes: &[u8]) -> Result<Public, String> {
    if bytes.len() > MAX_PROOF_BYTES {
        return Err("oversized FRI proof".into());
    }
    Public::parse(public)
}

/// Check the FRI transcript against an independently pinned root and statement.
///
/// With `None`, success covers only the authenticated sampled composition,
/// folds and terminal value. The root seeds the transcript. No plan or
/// integer opening is checked, even when the statement names a row count.
///
/// With `Some((record, nonce))`, also match the plan and assignment to the
/// root and compare all five outside evaluations with the plan's projected
/// rows. Full openings check side comparisons and omitted definitions
/// exactly and use sampled FRI checks for retained ring gates. Compact
/// reconstruction checks every integer gate exactly.
/// See [`Opening::verify_projection`] for a fresh opening and [`Plan::replay`]
/// for exact replay without a proof.
pub fn verify_fri(
    root: [u8; 32],
    public: &str,
    bytes: &[u8],
    opening: Option<(Record<'_>, &[u8; 32])>,
) -> Result<String, String> {
    let claim = parse_claim(public, bytes)?;
    if let Some((record, nonce)) = opening {
        let actual = record.root(nonce);
        return verify_linked(root, actual, record, claim, bytes);
    }
    Field::select(&root)?.verify_quotient_fri(root, claim, bytes, None)?;
    Ok(verification_report(
        "FRI transcript only (sampled composition, folds and terminal value), \
         no plan or integer opening checked",
        claim.trace,
        bytes.len(),
    ))
}

fn projection_rows(tape: &Tape, claim: Public) -> Result<usize, String> {
    let layout = claim.trace.layout();
    let used = tape.committed(layout).count();
    validate_trace(layout, used, claim)?;
    Ok(used)
}

fn validate_trace(layout: Layout, used: usize, claim: Public) -> Result<(), String> {
    if Trace::new(layout, used) != claim.trace || used.next_power_of_two().max(2) != claim.size / 4
    {
        return Err("wrong public trace length".into());
    }
    Ok(())
}

fn verify_linked(
    root: [u8; 32],
    actual: [u8; 32],
    r: Record<'_>,
    claim: Public,
    bytes: &[u8],
) -> Result<String, String> {
    if actual != root {
        return Err("integer commitment mismatch".into());
    }
    let graph = r.graph;
    ring_rows(graph)?;
    let layout = claim.trace.layout();
    // The prover cannot decide which equations go uncommitted. Derive the
    // same ordered schedule independently and require exact equality for
    // every omitted affine definition as well as every side condition.
    let scope = match r.payload {
        Payload::Compact(b) => {
            let used = projection_rows(b.tape(), claim)?;
            let field = Field::select(&root)?;
            let f = &field;
            let query = Projection::Stream {
                visit: Box::new(move |push| {
                    b.rows(f, layout).for_each(push);
                    Ok(())
                }),
                used,
            };
            field.verify_quotient_fri(root, claim, bytes, Some(query))?;
            COMPACT_PROJECTION
        }
        Payload::Full(ref words) => {
            let tape = Tape::compile(graph)?;
            r.check(|i| tape.requires_exact(layout, i))?;
            projection_rows(&tape, claim)?;
            let field = Field::select(&root)?;
            let wires: Vec<_> = words.iter().map(|w| field.project(w)).collect();
            drop(r);
            let query = Projection::Dense {
                wires: &wires,
                rows: &mut tape.committed(layout),
            };
            field.verify_quotient_fri(root, claim, bytes, Some(query))?;
            FULL_PROJECTION
        }
    };
    Ok(verification_report(scope, claim.trace, bytes.len()))
}

const FULL_PROJECTION: &str = "linked projection with full integer opening \
    (commitment, five outside evaluations, exact side comparisons and omitted definitions, \
    sampled FRI checks for retained ring gates)";
const COMPACT_PROJECTION: &str = "linked projection with reconstructed integer opening \
    (commitment, five outside evaluations, all integer gates checked exactly, sampled FRI checks)";

fn verification_report(kind: &str, trace: Trace, len: usize) -> String {
    let layout = match trace {
        Trace::Expanded => "expanded".into(),
        Trace::Residual(active) => format!("residual rows={active}"),
    };
    format!("checked {kind}, {len} bytes, layout={layout}")
}

pub const MAX_PROOF_BYTES: usize = 2 << 20;

#[test]
fn all_definitions_leave_only_zero_padding() {
    let p = Plan::parse("NO-NAT-1 16\nv\nv\nadd 0 0 1\n").unwrap();
    let nonce = [1; 32];
    let record = p.record("$values 1 2").unwrap();
    let root = record.root(&nonce);
    let cert = record.prove(root, &nonce, Producer::Horner).unwrap();
    assert!(
        cert.statement.starts_with("NO-FRI-5:0:8:512:"),
        "{}",
        cert.statement
    );
    verify_fri(root, &cert.statement, &cert.proof, None).unwrap();
    for header in ["NO-FRI-5:1", "NO-FRI-5:00", "NO-FRI-4"] {
        let changed = cert.statement.replacen("NO-FRI-5:0", header, 1);
        assert!(verify_fri(root, &changed, &cert.proof, None).is_err());
    }
    let bad = p.record("$values 1 3").unwrap();
    let err = verify_fri(bad.root(&nonce), &cert.statement, &[], Some((bad, &nonce))).unwrap_err();
    assert!(err.contains("incorrect add"), "{err}");
}

#[test]
fn exact_replay_frontier_follows_reads_and_declaration_order() {
    // The same chain in two address orders. With the final result
    // declared first, the hash cannot consume any derived word early.
    let depth = 1024usize;
    for reverse in [false, true] {
        let id = |i| if reverse { depth - i } else { i };
        let mut src = format!("NO-NAT-1 16\n{}k 1\n", "v\n".repeat(depth + 1));
        let mut full = "$values".to_string();
        for i in 0..=depth {
            write!(full, " {}", id(i) + 1).unwrap();
            if i > 0 {
                writeln!(src, "add {} {} {}", id(i - 1), depth + 1, id(i)).unwrap();
            }
        }
        let p = Plan::parse(&src).unwrap();
        let original = p.record(&full).unwrap();
        let compact = p.record("$boundary 1").unwrap();
        assert_eq!(compact.payload_digest(), original.payload_digest());
        for nonce in [[8; 32], [42; 32]] {
            assert_eq!(compact.root(&nonce), original.root(&nonce));
        }
        let Payload::Compact(boundary) = compact.payload else {
            panic!("expected a boundary")
        };
        let peak = boundary.peak_words();
        assert_eq!(peak, if reverse { depth } else { 2 });
        println!("reverse={reverse} wires={} exact_words={peak} exact_index_bytes={} compact_bytes=8 tape_bytes={}",
            p.wires.len(),boundary.index_bytes(),boundary.tape().bytes());
    }
}

#[test]
fn late_comparisons_keep_the_original_integer_live() {
    let p = Plan::parse(
        "NO-NAT-1 16\nv\nk 1\nv\nv\nv\nv\n\
        add 0 1 2\nadd 0 2 3\nadd 3 1 4\nlt 2 3\n",
    )
    .unwrap();
    let compact = p.record("$boundary 1 99").unwrap();
    let full = p.record("$values 1 2 3 4 99").unwrap();
    assert_eq!(compact.payload_digest(), full.payload_digest());
    // The final retained variable is unused by every gate, but still hashed.
    assert_ne!(
        p.record("$boundary 1 98").unwrap().payload_digest(),
        full.payload_digest()
    );
}
