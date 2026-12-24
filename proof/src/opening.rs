//! Full openings for the late-prime experiment. Only the root is public
//! before opening. Verification reads all integers and the full wire column.
use crate::record::{
    self,
    variable::{Field, CANDIDATE_LIMIT, FREE_BITS, PRIME_LOWER_BITS},
    Graph,
};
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

struct Record {
    graph: Graph,
    words: Vec<Vec<u64>>,
}

impl Record {
    fn read(path: &str, record: &str) -> Result<Self, String> {
        let graph = plan(path)?;
        let input = fs::read_to_string(record).map_err(|e| e.to_string())?;
        let mut lines = input.lines();
        let values = graph.values(lines.next().ok_or("missing record")?)?;
        if lines.next().is_some() {
            return Err("expected exactly one revision".into());
        }
        let words = values
            .iter()
            .map(|s| record::digits(s, graph.bits / 16))
            .collect::<Result<_, _>>()?;
        Ok(Self { graph, words })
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
        for word in &self.words {
            for &limb in word {
                h.update(&(limb as u16).to_le_bytes());
            }
        }
        *h.finalize().as_bytes()
    }
}

fn hex(bytes: [u8; 32]) -> String {
    blake3::Hash::from_bytes(bytes).to_hex().to_string()
}

pub fn commit(path: &str, record: &str, secret: &str) -> Result<String, String> {
    let r = Record::read(path, record)?;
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
    let r = Record::read(path, record)?;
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
    for e in &r.graph.events {
        if !record::exact(e, &r.words) || !record::residue(e, &values, &field) {
            return Err(format!("incorrect {} at {:?}", e.op, e.ids));
        }
    }
    let link = field.link(root, &r.words, &values)?;
    Ok(format!(
        "verified full opening root={digest} q={} attempts={} {link}",
        field.modulus(),
        field.attempts
    ))
}

pub fn prove_fri(
    pin: &str,
    path: &str,
    record: &str,
    secret: &str,
    output: &str,
) -> Result<String, String> {
    let r = Record::read(path, record)?;
    let root = r.open(secret)?;
    if pin != hex(root) {
        return Err("integer commitment mismatch".into());
    }
    let field = Field::select(&root)?;
    let values: Vec<_> = r.words.iter().map(|w| field.project(w)).collect();
    for e in &r.graph.events {
        if !record::exact(e, &r.words) {
            return Err(format!("incorrect {} at {:?}", e.op, e.ids));
        }
    }
    let cert = field.audit(
        r.graph
            .events
            .iter()
            .map(|e| (e.op.as_str(), e.ids.as_slice())),
        &values,
        None,
        root,
    )?;
    File::create_new(output)
        .and_then(|mut f| f.write_all(&cert.proof))
        .map_err(|e| e.to_string())?;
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
    let field = Field::select(&root)?;
    if let Some((plan, values, nonce)) = opening {
        let r = Record::read(plan, values)?;
        if r.open(nonce)? != root {
            return Err("integer commitment mismatch".into());
        }
        for e in &r.graph.events {
            if matches!(e.op.as_str(), "lt" | "le" | "ne") && !record::exact(e, &r.words) {
                return Err(format!("incorrect {} at {:?}", e.op, e.ids));
            }
        }
        let wires: Vec<_> = r.words.iter().map(|w| field.project(w)).collect();
        let mut gates = r
            .graph
            .events
            .iter()
            .map(|e| (e.op.as_str(), e.ids.as_slice()));
        let query = record::variable::Projection {
            wires: &wires,
            gates: &mut gates,
        };
        field.verify_quotient_fri(root, public, &bytes, Some(query))?;
        Ok(format!(
            "verified sampled projection with full integer opening, {} bytes",
            bytes.len()
        ))
    } else {
        field.verify_quotient_fri(root, public, &bytes, None)?;
        Ok(format!(
            "verified sampled quotient and FRI openings, {} bytes",
            bytes.len()
        ))
    }
}
