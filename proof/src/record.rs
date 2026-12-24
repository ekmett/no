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
    pub fn values(&self, line: &str) -> Result<Vec<String>, String> {
        let mut fields = line.split_whitespace();
        if fields.next() != Some("$values") {
            return Err("expected $values".into());
        }
        let mut v = Vec::new();
        for wire in &self.wires {
            let text = match wire {
                Some(s) => s,
                None => fields.next().ok_or("short record")?,
            };
            digits(text, self.bits / 16)?;
            let s = text.trim_start_matches('0');
            v.push(if s.is_empty() {
                "0".into()
            } else {
                s.to_string()
            });
        }
        if fields.next().is_some() {
            return Err("extra recorded values".into());
        }
        Ok(v)
    }
    pub fn digest(&self) -> [u8; 32] {
        *blake3::hash(self.source.as_bytes()).as_bytes()
    }
    fn freeze(&self, values: &[Vec<u64>], audit: Option<usize>) -> [u8; 32] {
        let mut payload = b"No/record/1".to_vec();
        payload.extend(self.digest());
        if let Some(n) = audit {
            payload.extend(b"No/padding-audit/v1");
            payload.extend((n as u64).to_le_bytes());
        }
        for word in values {
            for &x in word {
                payload.extend((x as u16).to_le_bytes());
            }
        }
        *blake3::hash(&payload).as_bytes()
    }
}

// The maximum convolution coefficient is 32*(65535^2), which fits u64.
pub(super) fn exact(e: &Event, words: &[Vec<u64>]) -> bool {
    let a = &words[e.ids[0]];
    let b = &words[e.ids[1]];
    match e.op.as_str() {
        "eq" => a == b,
        "ne" => a != b,
        "lt" => a.iter().rev().lt(b.iter().rev()),
        "le" => a.iter().rev().le(b.iter().rev()),
        "mul" | "add" => {
            let n = a.len();
            let mut accum = [0u64; 64];
            for i in 0..n {
                if e.op == "add" {
                    accum[i] += a[i] + b[i];
                } else {
                    for j in 0..n {
                        accum[i + j] += a[i] * b[j];
                    }
                }
            }
            let z = &words[e.ids[2]];
            for i in 0..n {
                if accum[i] % RADIX != z[i] {
                    return false;
                }
                accum[i + 1] += accum[i] / RADIX;
            }
            accum[n..2 * n].iter().all(|&v| v == 0)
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
        let values = graph.values(line)?;
        let words = values
            .iter()
            .map(|s| digits(s, graph.bits / 16))
            .collect::<Result<Vec<_>, _>>()?;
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
