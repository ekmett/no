//! Openings for the late-prime experiment. Both input forms reveal all
//! integers. The commitment always absorbs the original words in wire order.
use crate::record::{
    self,
    variable::{Element, Field, CANDIDATE_LIMIT, FREE_BITS, PRIME_LOWER_BITS},
    Graph,
};
use crate::tape::Tape;
use std::{
    fmt::Write as _,
    fs::{self, File, OpenOptions},
    io::{Read, Write},
};

fn plan(path: &str) -> Result<Graph, String> {
    Graph::parse(fs::read_to_string(path).map_err(|e| e.to_string())?)
}

pub fn bounds(path: &str, trials: &str) -> Result<String, String> {
    let graph = plan(path)?;
    let t = trials
        .parse::<u64>()
        .ok()
        .filter(|&n| n > 0)
        .ok_or("expected a positive 64-bit root budget")?;
    let mut bits = 0;
    for e in &graph.events {
        let exponent = match e.op.as_str() {
            "add" => graph.bits + 1,
            "mul" => graph.bits * 2,
            "eq" => graph.bits,
            "lt" | "le" | "ne" => 0, // separate, exact obligations
            _ => return Err("unknown residual".into()),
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

fn full_line(input: &str) -> Result<&str, String> {
    let mut lines = input.lines();
    let line = lines.next().ok_or("missing record")?;
    if lines.next().is_some() {
        return Err("expected exactly one revision".into());
    }
    Ok(line)
}

pub fn boundary(path: &str, record: &str) -> Result<String, String> {
    let graph = plan(path)?;
    let input = fs::read_to_string(record).map_err(|e| e.to_string())?;
    Tape::compile(&graph)?.encode_boundary(full_line(&input)?)
}

struct Record<'a> {
    graph: &'a Graph,
    words: Vec<Vec<u64>>,
    // Decoding a boundary checks all original integer constraints. A full
    // record may be committed before checking, including in negative tests.
    checked: Option<(Tape<'a>, Vec<u64>)>,
}

impl<'a> Record<'a> {
    fn read(graph: &'a Graph, record: &str) -> Result<Self, String> {
        let input = fs::read_to_string(record).map_err(|e| e.to_string())?;
        let (words, checked) = if input.starts_with("$boundary") {
            let tape = Tape::compile(graph)?;
            let decoded = tape.decode_boundary(&input)?;
            (decoded.words, Some((tape, decoded.compact)))
        } else {
            (graph.words(full_line(&input)?)?, None)
        };
        Ok(Self {
            graph,
            words,
            checked,
        })
    }

    fn kind(&self) -> &'static str {
        if self.checked.is_some() {
            "reconstructed"
        } else {
            "full"
        }
    }

    fn check(&self, required: impl Fn(&str) -> bool) -> Result<(), String> {
        if self.checked.is_none() {
            for e in &self.graph.events {
                if required(&e.op) && !record::exact(e, &self.words) {
                    return Err(format!("incorrect {} at {:?}", e.op, e.ids));
                }
            }
        }
        Ok(())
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

    fn open(&self, secret: &str) -> Result<[u8; 32], String> {
        let mut nonce = [0; 32];
        let mut input = File::open(secret).map_err(|e| e.to_string())?;
        input
            .read_exact(&mut nonce)
            .map_err(|_| "expected 32 nonce bytes")?;
        if input.read(&mut [0]).map_err(|e| e.to_string())? != 0 {
            return Err("expected 32 nonce bytes".into());
        }
        Ok(self.root(&nonce))
    }

    // The plan fixes the number of wires and the width of each limb vector.
    fn root(&self, nonce: &[u8; 32]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"No/integer-opening/v1");
        h.update(&self.graph.digest());
        h.update(nonce);
        self.graph.absorb(&mut h, &self.words);
        *h.finalize().as_bytes()
    }
}

fn hex(bytes: [u8; 32]) -> String {
    blake3::Hash::from_bytes(bytes).to_hex().to_string()
}

pub fn commit(path: &str, record: &str, secret: &str) -> Result<String, String> {
    let graph = plan(path)?;
    let r = Record::read(&graph, record)?;
    let mut nonce = [0; 32];
    File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut nonce))
        .map_err(|e| e.to_string())?;
    let mut options = OpenOptions::new();
    options.create_new(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options
        .open(secret)
        .and_then(|mut f| f.write_all(&nonce))
        .map_err(|e| format!("cannot create fresh nonce file: {e}"))?;
    Ok(hex(r.root(&nonce)))
}

// An exact byte comparison to the unique encoding checks every supplied
// element, the length, order, modulus and root. No residue aliases are allowed.
pub fn trace(
    path: &str,
    record: &str,
    secret: &str,
    check: Option<(&str, &str)>,
) -> Result<String, String> {
    let graph = plan(path)?;
    let r = Record::read(&graph, record)?;
    let root = r.open(secret)?;
    let digest = hex(root);
    if let Some((pinned, _)) = check {
        if pinned != digest {
            return Err("integer commitment mismatch".into());
        }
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
    if fs::read(supplied).map_err(|e| e.to_string())? != column.as_bytes() {
        return Err("noncanonical or mismatched wire column".into());
    }
    r.check(|_| true)?;
    for e in &graph.events {
        if !record::residue(e, &values, &field) {
            return Err(format!("incorrect {} at {:?}", e.op, e.ids));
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

// For every opening point z, the five column polynomials evaluated at z
// equal the Lagrange weights pulled through the row gather and the affine
// definitions, then paired with the retained (including public) inputs.
// Over the original domain, inactive rows have zero in all five columns.
// Consume both buffers so that neither survives into composition or FRI.
fn tape_opening(
    field: &Field,
    tape: Tape,
    compact: Vec<u64>,
    used: usize,
    n: usize,
    point: Element,
) -> Result<([Element; 5], usize), String> {
    let seeds = field.reverse_lagrange(n, used, point);
    tape.open(field, &compact, seeds)
}

fn word_bytes(words: &Vec<Vec<u64>>) -> usize {
    words.capacity() * size_of::<Vec<u64>>()
        + words
            .iter()
            .map(|w| w.capacity() * size_of::<u64>())
            .sum::<usize>()
}

#[cfg(test)]
fn compare_openings(shape: &str, graph: &Graph, words: Vec<Vec<u64>>) -> usize {
    let root = [47; 32];
    let f = Field::select(&root).unwrap();
    let gates = || {
        graph
            .events
            .iter()
            .map(|e| (e.op.as_str(), e.ids.as_slice()))
    };
    let wires: Vec<_> = words.iter().map(|w| f.project(w)).collect();
    let reference = f.audit(gates(), &wires, None, root).unwrap();
    let tape = Tape::compile(graph).unwrap();
    let (table, rows) = f.trace_rows(gates(), |i| f.project(&words[i]), 0).unwrap();
    let n = table[0].len();
    // Direct streaming control. Pack all words like the compact inputs and
    // accumulate five scalars from the same prefix products. No dense
    // wire projection, recipe, or adjoint storage is needed.
    let limbs = graph.bits / 16;
    let flat = words.concat();
    let flat_full_bytes = flat.capacity() * size_of::<u64>();
    let streamed = |point| {
        let mut out = [record::variable::ZERO; 5];
        let project = |i: usize| f.project(&flat[i * limbs..(i + 1) * limbs]);
        let gather = gates()
            .rev()
            .filter_map(|(op, ids)| f.trace_row(op, ids, project));
        for (row, w) in gather.zip(f.reverse_lagrange(n, rows, point)) {
            for (acc, x) in out.iter_mut().zip(row) {
                *acc = f.add(*acc, f.mul(w, x));
            }
        }
        Ok(out)
    };
    let direct = f.quotient(table, root, false, Some(streamed)).unwrap();
    assert_eq!(direct.statement, reference.statement);
    assert_eq!(direct.proof, reference.proof);
    drop(flat);
    let full_bytes = word_bytes(&words);
    let compact = tape.compact(words).unwrap();
    let (table, replay_rows) = f.trace_table(tape.rows(&f, &compact).unwrap(), 0).unwrap();
    assert_eq!(replay_rows, rows);
    let forward = tape.live_slots();
    let compact_bytes = compact.capacity() * size_of::<u64>();
    let tape_bytes = tape.bytes();
    let mut adjoints = 0;
    let open = |point| {
        let (values, cells) = tape_opening(&f, tape, compact, rows, n, point)?;
        adjoints = cells;
        Ok(values)
    };
    let proof = f.quotient(table, root, false, Some(open)).unwrap();
    assert_eq!(adjoints, 3 * forward);
    assert_eq!(proof.statement, reference.statement);
    assert_eq!(proof.proof, reference.proof);
    let projection = record::variable::Projection {
        wires: &wires,
        gates: &mut gates(),
    };
    f.verify_quotient_fri(root, &reference.statement, &proof.proof, Some(projection))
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
        let graph = Graph::parse(format!(
            "NO-NAT-1 {width}\nv\nv\nk 1{k}\nv\nv\nv\nv\n\
             lt 2 5\nadd 0 1 3\nmul 2 3 4\nle 4 5\nadd 4 4 5\nadd 5 2 6\neq 6 6\n"
        ))
        .unwrap();
        let words = graph
            .words(&format!("$values 2 3 5 5{k} 10{k} 11{k}"))
            .unwrap();
        assert!(graph.events.iter().all(|e| record::exact(e, &words)));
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
            let graph = Graph::parse(source).unwrap();
            // Match the exact allocation used by Graph::words.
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

pub fn prove_fri(
    pin: &str,
    path: &str,
    record: &str,
    secret: &str,
    output: &str,
    producer: Producer,
) -> Result<String, String> {
    let graph = plan(path)?;
    let r = Record::read(&graph, record)?;
    let root = r.open(secret)?;
    if pin != hex(root) {
        return Err("integer commitment mismatch".into());
    }
    let field = Field::select(&root)?;
    let mut report = None;
    let cert = if let Producer::Tape { stats } = producer {
        let full_bytes = stats.then(|| word_bytes(&r.words));
        let (tape, compact) = r.into_tape()?;
        let residuals = if stats { tape.gates().count() } else { 0 };
        let (table, used) = field.trace_table(tape.rows(&field, &compact)?, 0)?;
        let forward = tape.live_slots();
        let n = table[0].len();
        let width = graph.wires.len();
        let flat_full_bytes = width * (graph.bits / 16) * size_of::<u64>();
        let slots = tape.slots();
        let compact_bytes = compact.capacity() * size_of::<u64>();
        let tape_bytes = tape.bytes();
        let mut adjoints = 0;
        let open = |point| {
            let (values, cells) = tape_opening(&field, tape, compact, used, n, point)?;
            adjoints = cells;
            Ok(values)
        };
        let cert = field.quotient(table, root, false, Some(open))?;
        // Opening buffers only. Model a dense Lagrange transpose with the
        // same active prefix products as the live tape for a fair comparison.
        if let Some(full_bytes) = full_bytes {
            report = Some(format!(
                "witness_slots={} tape_slots={slots} events={} tape_events={residuals} \
                 ring_rows={used} domain={n} forward_elements={forward} coefficient_copies=0 \
                 horner_elements={} lagrange_elements={} stream_elements={used} \
                 tape_elements={} adjoint_elements={adjoints} full_bytes={full_bytes} \
                 flat_full_bytes={flat_full_bytes} compact_bytes={compact_bytes} tape_bytes={tape_bytes}",
                graph.wires.iter().filter(|k| k.is_none()).count(),
                graph.events.len(),
                5 * n,
                used + 3 * width,
                used + adjoints,
            ));
        }
        cert
    } else {
        r.check(|_| true)?;
        let values: Vec<_> = r.words.iter().map(|w| field.project(w)).collect();
        let gates = graph
            .events
            .iter()
            .map(|e| (e.op.as_str(), e.ids.as_slice()));
        field.audit(gates, &values, None, root)?
    };
    File::create_new(output)
        .and_then(|mut f| f.write_all(&cert.proof))
        .map_err(|e| e.to_string())?;
    if let Some(report) = report {
        eprintln!("{report}");
    }
    Ok(cert.statement)
}

pub fn verify_fri(
    pin: &str,
    public: &str,
    path: &str,
    opening: Option<(&str, &str, &str)>,
) -> Result<String, String> {
    let root = *blake3::Hash::from_hex(pin)
        .map_err(|_| "invalid integer commitment")?
        .as_bytes();
    if pin != hex(root) {
        return Err("noncanonical integer commitment".into());
    }
    let mut bytes = Vec::new();
    const LIMIT: u64 = 2 << 20;
    File::open(path)
        .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > LIMIT {
        return Err("oversized FRI proof".into());
    }
    if let Some((path, values, nonce)) = opening {
        let graph = plan(path)?;
        let r = Record::read(&graph, values)?;
        if r.open(nonce)? != root {
            return Err("integer commitment mismatch".into());
        }
        // The full-record diagnostic samples ring gates, with exact order
        // checks. Boundary decoding already checked every integer gate.
        r.check(|op| matches!(op, "lt" | "le" | "ne"))?;
        let kind = r.kind();
        let field = Field::select(&root)?;
        let wires: Vec<_> = r.words.iter().map(|w| field.project(w)).collect();
        drop(r);
        let mut gates = graph
            .events
            .iter()
            .map(|e| (e.op.as_str(), e.ids.as_slice()));
        let query = record::variable::Projection {
            wires: &wires,
            gates: &mut gates,
        };
        field.verify_quotient_fri(root, public, &bytes, Some(query))?;
        Ok(format!(
            "verified sampled projection with {kind} integer opening, {} bytes",
            bytes.len()
        ))
    } else {
        let field = Field::select(&root)?;
        field.verify_quotient_fri(root, public, &bytes, None)?;
        Ok(format!(
            "verified sampled quotient and FRI openings, {} bytes",
            bytes.len()
        ))
    }
}
