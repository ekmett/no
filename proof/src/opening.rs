//! Openings for the late-prime experiment. Both input forms reveal all
//! integers. The commitment always absorbs the original words in wire order.
use crate::{
    field::{
        Element, Field, Projection, Public, Trace, CANDIDATE_LIMIT, FREE_BITS, HORNER,
        PRIME_LOWER_BITS,
    },
    plan::{Gate, Layout, Plan},
    record,
    tape::Tape,
};
use std::fmt::Write as _;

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
    /// Parse a full assignment or reconstruct an exact, checked boundary.
    /// Full assignments may be committed before validation.
    pub fn record(&self, input: &str) -> Result<Record<'_>, String> {
        let (words, checked) = if input.starts_with("$boundary") {
            let tape = Tape::compile(self)?;
            let decoded = tape.decode_boundary(input)?;
            (decoded.words, Some((tape, decoded.compact)))
        } else {
            (self.words(full_line(input)?)?, None)
        };
        Ok(Record {
            graph: self,
            words,
            checked,
        })
    }
}

fn full_line(input: &str) -> Result<&str, String> {
    let mut lines = input.lines();
    let line = lines.next().ok_or("missing record")?;
    if lines.next().is_some() {
        return Err("expected exactly one revision".into());
    }
    Ok(line)
}

pub struct Record<'a> {
    graph: &'a Plan,
    words: Vec<Vec<u64>>,
    // Decoding a boundary checks all original integer constraints. A full
    // record may be committed before checking, including in negative tests.
    checked: Option<(Tape<'a>, Vec<u64>)>,
}

impl<'a> Record<'a> {
    fn kind(&self) -> &'static str {
        if self.checked.is_some() {
            "reconstructed"
        } else {
            "full"
        }
    }

    fn check(&self, required: impl Fn(usize) -> bool) -> Result<(), String> {
        if self.checked.is_none() {
            for (i, e) in self.graph.gates.iter().enumerate() {
                if required(i) && !record::exact(e, &self.words) {
                    return Err(e.error());
                }
            }
        }
        Ok(())
    }

    // Horner and the verifier work directly from the original words.
    // A compact opening has already passed every exact check and carries
    // its compiled public schedule. Compile only once per record.
    fn scheduled(
        self,
        required: impl Fn(&Tape, usize) -> bool,
    ) -> Result<(Tape<'a>, Vec<Vec<u64>>), String> {
        let tape = if let Some((tape, _)) = self.checked {
            tape
        } else {
            let tape = Tape::compile(self.graph)?;
            self.check(|i| required(&tape, i))?;
            tape
        };
        Ok((tape, self.words))
    }

    // The full word vector dies here, before projecting any field rows.
    fn into_tape(self) -> Result<(Tape<'a>, Vec<u64>), String> {
        if let Some(boundary) = self.checked {
            return Ok(boundary);
        }
        let tape = Tape::compile(self.graph)?;
        let compact = tape.compact(self.words)?;
        Ok((tape, compact))
    }

    /// BLAKE3 of the expanded little-endian integer payload alone.
    /// For independent encoding checks, not a statement commitment.
    pub fn payload_digest(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        self.graph.absorb(&mut h, &self.words);
        *h.finalize().as_bytes()
    }

    /// Bind the exact statement, caller-supplied 32-byte nonce and every
    /// integer in declaration order before field selection.
    pub fn root(&self, nonce: &[u8; 32]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"No/integer-opening/v1");
        h.update(&self.graph.digest());
        h.update(nonce);
        self.graph.absorb(&mut h, &self.words);
        *h.finalize().as_bytes()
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
        let values: Vec<_> = r.words.iter().map(|w| field.project(w)).collect();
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
        let link = field.link(root, &r.words, &values)?;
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
// Consume both buffers so that neither survives into composition or FRI.
fn tape_opening(
    field: &Field,
    layout: Layout,
    tape: Tape,
    compact: Vec<u64>,
    used: usize,
    n: usize,
    point: Element,
) -> Result<([Element; 5], usize), String> {
    let seeds = field.reverse_lagrange(n, used, point);
    tape.open(layout, field, &compact, seeds)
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
        let (values, cells) = tape_opening(&f, Layout::Expanded, tape, compact, rows, n, point)?;
        adjoints = cells;
        Ok(values)
    };
    let proof = f
        .quotient(table, root, Trace::Expanded, false, Some(open))
        .unwrap();
    assert_eq!(adjoints, 3 * forward);
    assert_eq!(proof.statement, reference.statement);
    assert_eq!(proof.proof, reference.proof);
    let projection = Projection {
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
        let r = self;
        let graph = r.graph;
        let root = r.root(nonce);
        if pin != root {
            return Err("integer commitment mismatch".into());
        }
        let expanded = ring_rows(graph)?;
        let field = Field::select(&root)?;
        let mut report = None;
        let cert = if let Producer::Tape { stats } = producer {
            let full_bytes = stats.then(|| word_bytes(&r.words));
            let (tape, compact) = r.into_tape()?;
            let residuals = if stats { tape.gates().count() } else { 0 };
            let (table, used) = field.trace_table(tape.rows(layout, &field, &compact)?, 0)?;
            let forward = tape.live_slots();
            let n = table[0].len();
            let width = graph.wires.len();
            let flat_full_bytes = width * (graph.bits / 16) * size_of::<u64>();
            let slots = tape.slots();
            let compact_bytes = compact.capacity() * size_of::<u64>();
            let tape_bytes = tape.bytes();
            let mut adjoints = 0;
            let open = |point| {
                let (values, cells) = tape_opening(&field, layout, tape, compact, used, n, point)?;
                adjoints = cells;
                Ok(values)
            };
            let cert = field.quotient(table, root, Trace::new(layout, used), false, Some(open))?;
            // Opening buffers only. Model a dense Lagrange transpose with the
            // same active prefix products as the live tape for a fair comparison.
            if let Some(full_bytes) = full_bytes {
                let omitted = expanded - used;
                report = Some(format!(
                "witness_slots={} tape_slots={slots} events={} tape_events={residuals} \
                 expanded_rows={expanded} omitted_rows={omitted} ring_rows={used} domain={n} forward_elements={forward} coefficient_copies=0 \
                 horner_elements={} lagrange_elements={} stream_elements={used} \
                 tape_elements={} adjoint_elements={adjoints} full_bytes={full_bytes} \
                 flat_full_bytes={flat_full_bytes} compact_bytes={compact_bytes} tape_bytes={tape_bytes}",
                graph.wires.iter().filter(|k| k.is_none()).count(),
                graph.gates.len(),
                5 * n,
                used + 3 * width,
                used + adjoints,
            ));
            }
            cert
        } else {
            let (tape, words) = r.scheduled(|_, _| true)?;
            let values: Vec<_> = words.iter().map(|w| field.project(w)).collect();
            drop(words);
            let rows = tape
                .committed(layout)
                .map(|row| field.gather(row, |i| values[i]));
            let (table, used) = field.trace_table(rows, 0)?;
            field.quotient(table, root, Trace::new(layout, used), false, HORNER)?
        };
        Ok(Proof {
            statement: cert.statement,
            proof: cert.proof,
            stats: report,
        })
    }
}

// A reduction can eliminate the entire ring trace, but it cannot turn an
// unrelated comparison-only statement into a ring proof.
fn ring_rows(plan: &Plan) -> Result<usize, String> {
    let count = plan.gates.iter().filter(|g| g.row().is_some()).count();
    if count == 0 {
        Err("expected at least one ring gate".into())
    } else {
        Ok(count)
    }
}

/// Verify the sampled quotient and FRI openings. To also check the
/// projection, supply a record and the nonce that opens the pinned root.
pub fn verify_fri(
    root: [u8; 32],
    public: &str,
    bytes: &[u8],
    opening: Option<(Record<'_>, &[u8; 32])>,
) -> Result<String, String> {
    if bytes.len() > MAX_PROOF_BYTES {
        return Err("oversized FRI proof".into());
    }
    let claim = Public::parse(public)?;
    let kind = if let Some((r, nonce)) = opening {
        let graph = r.graph;
        if r.root(nonce) != root {
            return Err("integer commitment mismatch".into());
        }
        ring_rows(graph)?;
        let layout = claim.trace.layout();
        let kind = r.kind();
        // The prover cannot decide which equations go uncommitted. Derive the
        // same ordered schedule independently and require exact equality for
        // every omitted affine definition as well as every side condition.
        let (tape, words) = r.scheduled(|tape, i| tape.requires_exact(layout, i))?;
        if Trace::new(layout, tape.committed(layout).count()) != claim.trace {
            return Err("wrong public trace length".into());
        }
        let field = Field::select(&root)?;
        let wires: Vec<_> = words.iter().map(|w| field.project(w)).collect();
        drop(words);
        let query = Projection {
            wires: &wires,
            rows: &mut tape.committed(layout),
        };
        field.verify_quotient_fri(root, claim, bytes, Some(query))?;
        format!("sampled projection with {kind} integer opening")
    } else {
        Field::select(&root)?.verify_quotient_fri(root, claim, bytes, None)?;
        "sampled quotient and FRI openings".into()
    };
    let layout = match claim.trace {
        Trace::Expanded => "expanded".into(),
        Trace::Residual(active) => format!("residual rows={active}"),
    };
    Ok(format!(
        "verified {kind}, {} bytes, layout={layout}",
        bytes.len()
    ))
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
