//! Replay an exact assignment as immutable, independently checkable events.
//! This is a full-data check. Only the separate tile commands produce STARKs.
#[path = "variable.rs"]
pub(super) mod variable;
use variable::{Element, Field};
pub(super) const RADIX: u64 = 1 << 16;
pub(super) fn digits(text: &str, n: usize) -> Result<Vec<u64>, String> {
    if text.is_empty() || !text.bytes().all(|x| x.is_ascii_digit()) || text.len() > 160 {
        return Err("invalid natural literal".into());
    }
    let mut v = vec![0; n];
    for digit in text.bytes() {
        let mut c = u64::from(digit - b'0');
        for x in &mut v {
            let y = *x * 10 + c;
            *x = y % RADIX;
            c = y / RADIX;
        }
        if c != 0 {
            return Err("natural exceeds statement width".into());
        }
    }
    Ok(v)
}

use std::{fs, thread};

pub(super) struct Event {
    pub op: String,
    pub ids: Vec<usize>,
}

pub(super) struct Graph {
    pub bits: usize,
    pub source: String,
    pub wires: Vec<Option<String>>,
    pub events: Vec<Event>,
}

pub(super) fn workers() -> Result<usize, String> {
    if let Ok(s) = std::env::var("NO_JOBS") {
        return s
            .parse()
            .ok()
            .filter(|&n| (1..=64).contains(&n))
            .ok_or("NO_JOBS must be 1 through 64".into());
    }
    Ok(thread::available_parallelism()
        .map_or(1, usize::from)
        .min(8))
}

// All inputs to a job come from the frozen record. Merge answers in
// program order even when the chunks finish in another order.
pub(super) fn parallel<T: Sync, U: Send>(
    xs: &[T],
    jobs: usize,
    run: impl Fn(&T) -> Result<U, String> + Sync,
) -> Result<Vec<U>, String> {
    if jobs == 1 || xs.len() <= 1 {
        return xs.iter().map(run).collect();
    }
    thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in xs.chunks(xs.len().div_ceil(jobs)) {
            let run = &run;
            handles.push(
                scope.spawn(move || chunk.iter().map(run).collect::<Result<Vec<_>, String>>()),
            );
        }
        let mut results = Vec::with_capacity(xs.len());
        for handle in handles {
            results.extend(handle.join().map_err(|_| "worker failed")??);
        }
        Ok(results)
    })
}

impl Graph {
    pub fn parse(source: String) -> Result<Self, String> {
        if source.len() > 262144 {
            return Err("statement exceeds 256 KiB".into());
        }
        let mut lines = source.lines();
        let bits = lines
            .next()
            .and_then(|s| s.strip_prefix("NO-NAT-1 "))
            .and_then(|s| s.parse::<usize>().ok())
            .ok_or("invalid tape header")?;
        if !(16..=512).contains(&bits) || !bits.is_multiple_of(16) {
            return Err("invalid word size".into());
        }
        let mut wires = Vec::new();
        let mut events = Vec::new();
        for line in lines {
            let args: Vec<_> = line.split_whitespace().collect();
            match args.as_slice() {
                ["v"] => wires.push(None),
                ["k", s] => {
                    digits(s, bits / 16)?;
                    wires.push(Some(s.to_string()))
                }
                [op @ ("add" | "mul"), _, _] | [op @ ("eq" | "ne" | "lt" | "le"), _] => {
                    return Err(format!("missing operand for {op}"))
                }
                [op @ ("add" | "mul"), _, _, _] | [op @ ("eq" | "ne" | "lt" | "le"), _, _] => {
                    let ids = args[1..]
                        .iter()
                        .map(|s| {
                            s.parse::<usize>()
                                .ok()
                                .filter(|&i| i < wires.len())
                                .ok_or("invalid checkpoint address")
                        })
                        .collect::<Result<_, _>>()?;
                    events.push(Event {
                        op: op.to_string(),
                        ids,
                    });
                }
                _ => return Err("unknown operation or incorrect arity".into()),
            }
            if wires.len() > 4096 || events.len() > 16384 {
                return Err("tape too large".into());
            }
        }
        if !wires.iter().any(Option::is_none) || events.is_empty() {
            return Err("empty tape".into());
        }
        Ok(Self {
            bits,
            source,
            wires,
            events,
        })
    }
    pub(super) fn cells<T>(
        &self,
        line: &str,
        mut build: impl FnMut(&str, Vec<u64>) -> T,
    ) -> Result<Vec<T>, String> {
        let mut fields = line.split_whitespace();
        if fields.next() != Some("$values") {
            return Err("expected $values".into());
        }
        let mut v = Vec::with_capacity(self.wires.len());
        for wire in &self.wires {
            let text = match wire {
                Some(s) => s.as_str(),
                None => fields.next().ok_or("short record")?,
            };
            let word = digits(text, self.bits / 16)?;
            v.push(build(text, word));
        }
        if fields.next().is_some() {
            return Err("extra recorded values".into());
        }
        Ok(v)
    }
    pub fn words(&self, line: &str) -> Result<Vec<Vec<u64>>, String> {
        self.cells(line, |_, digits| digits)
    }
    pub fn digest(&self) -> [u8; 32] {
        *blake3::hash(self.source.as_bytes()).as_bytes()
    }
    // The parser has already validated the digits and the width. Stream
    // at most 64 bytes per wire and never allocate a second full tape.
    pub fn absorb(&self, h: &mut blake3::Hasher, values: &[Vec<u64>]) {
        debug_assert_eq!(values.len(), self.wires.len());
        let mut bytes = [0u8; 64];
        let active = &mut bytes[..self.bits / 8];
        for word in values {
            debug_assert_eq!(word.len() * 2, active.len());
            for (pair, &x) in active.chunks_exact_mut(2).zip(word) {
                debug_assert!(x < RADIX);
                pair.copy_from_slice(&(x as u16).to_le_bytes());
            }
            h.update(active);
        }
    }
    fn freeze(&self, values: &[Vec<u64>], audit: Option<usize>) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"No/record/1");
        h.update(&self.digest());
        if let Some(n) = audit {
            h.update(b"No/padding-audit/v1");
            h.update(&(n as u64).to_le_bytes());
        }
        self.absorb(&mut h, values);
        *h.finalize().as_bytes()
    }
}

// Both replay and reconstruction use bounded naturals. Carry out of
// the declared width is an error, including at a recomputed wire.
// The maximum convolution coefficient is 32*(65535^2), which fits u64.
pub(super) fn arithmetic(mul: bool, a: &[u64], b: &[u64]) -> Option<[u64; 32]> {
    let n = a.len();
    let mut accum = [0u64; 64];
    for i in 0..n {
        if mul {
            for j in 0..n {
                accum[i + j] += a[i] * b[j];
            }
        } else {
            accum[i] += a[i] + b[i];
        }
    }
    let mut out = [0; 32];
    for i in 0..n {
        out[i] = accum[i] % RADIX;
        accum[i + 1] += accum[i] / RADIX;
    }
    accum[n..2 * n].iter().all(|&v| v == 0).then_some(out)
}

pub(super) fn exact(e: &Event, words: &[Vec<u64>]) -> bool {
    let a = &words[e.ids[0]];
    let b = &words[e.ids[1]];
    match e.op.as_str() {
        "eq" => a == b,
        "ne" => a != b,
        "lt" => a.iter().rev().lt(b.iter().rev()),
        "le" => a.iter().rev().le(b.iter().rev()),
        "mul" | "add" => {
            arithmetic(e.op == "mul", a, b).is_some_and(|out| out[..a.len()] == words[e.ids[2]])
        }
        _ => false,
    }
}

pub(super) fn residue(e: &Event, f: &[Element], q: &Field) -> bool {
    let a = f[e.ids[0]];
    let b = f[e.ids[1]];
    match e.op.as_str() {
        "add" => q.add(a, b) == f[e.ids[2]],
        "mul" => q.mul(a, b) == f[e.ids[2]],
        "eq" => a == b,
        _ => true,
    }
}

pub fn run(plan_path: &str, records_path: &str, audit: Option<usize>) -> Result<(), String> {
    let graph = Graph::parse(fs::read_to_string(plan_path).map_err(|e| e.to_string())?)?;
    let records = fs::read_to_string(records_path).map_err(|e| e.to_string())?;
    if records.is_empty() {
        return Err("missing record".into());
    }
    let jobs = workers()?;
    let mut reports = Vec::new();
    let mut previous: Option<Vec<Vec<u64>>> = None;
    for (i, line) in records.lines().enumerate() {
        let words = graph.words(line)?;
        let root = graph.freeze(&words, audit);
        let field = Field::select(&root)?;
        let f: Vec<_> = words.iter().map(|w| field.project(w)).collect();
        let sample = field.roundtrip(&f)?;
        let link = field.link(root, &words, &f)?;
        let commitment: String = root.iter().map(|b| format!("{b:02x}")).collect();
        // Read sets include the recorded output. Only a fully checked
        // previous revision can justify skipping an exact calculation.
        let reused = parallel(&graph.events, jobs, |e| {
            let hit = previous
                .as_ref()
                .is_some_and(|old| e.ids.iter().all(|&j| old[j] == words[j]));
            if !hit && !exact(e, &words) {
                return Err(format!("incorrect {} at {:?}", e.op, e.ids));
            }
            if !residue(e, &f, &field) {
                return Err("field replay disagrees".into());
            }
            Ok(usize::from(hit))
        })?;
        reports.push(format!(
            "checked revision {} q={} root={commitment} attempts={} coeff1={sample} {link} gates={} exact_reused={} chunks={}",
            i + 1,
            field.modulus(),field.attempts,
            graph.events.len(),
            reused.iter().sum::<usize>(),
            graph
                .events
                .len()
                .div_ceil(graph.events.len().div_ceil(jobs))
        ));
        if let Some(n) = audit {
            reports.push(format!(
                "public padding test {}",
                field
                    .audit(
                        graph
                            .events
                            .iter()
                            .map(|e| (e.op.as_str(), e.ids.as_slice())),
                        &f,
                        Some(n),
                        root
                    )?
                    .report
            ));
        }
        previous = Some(words);
    }
    println!("{}", reports.join("\n"));
    Ok(())
}
