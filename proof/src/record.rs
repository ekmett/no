//! Replay an exact assignment as immutable, independently checkable events.
//! This is a full-data check. Only the separate tile commands produce STARKs.
use super::{digits, Hash, RADIX};
use std::{fs, thread};
use winterfell::crypto::{Digest, Hasher};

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
            .and_then(|s| s.strip_prefix("CLANK-NAT-1 "))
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
        Hash::hash(self.source.as_bytes()).as_bytes()
    }
    fn freeze(&self, values: &[Vec<u64>]) -> [u8; 32] {
        let mut payload = b"No/record/1".to_vec();
        payload.extend(self.digest());
        for word in values {
            for &x in word {
                payload.extend((x as u16).to_le_bytes());
            }
        }
        Hash::hash(&payload).as_bytes()
    }
}

// The maximum convolution coefficient is 32*(65535^2), which fits u64.
fn exact(e: &Event, words: &[Vec<u64>]) -> bool {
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

fn power(mut x: u128, mut n: u64, q: u64) -> u64 {
    let mut y = 1u128;
    while n != 0 {
        if n & 1 != 0 {
            y = y * x % u128::from(q);
        }
        x = x * x % u128::from(q);
        n >>= 1;
    }
    y as u64
}

// Functional test family only. A Proth certificate yields a root of order
// 2^32. The sampled distribution is not a production security parameter.
fn project(root: [u8; 32]) -> Result<u64, String> {
    let mut seed = b"No/replay/proth64/1".to_vec();
    seed.extend(root);
    let pos = seed.len();
    for index in 0u32..100000 {
        seed.truncate(pos);
        seed.extend(index.to_le_bytes());
        let h = Hash::hash(&seed).as_bytes();
        let k = u32::from_le_bytes(h[..4].try_into().unwrap()) | 0x80000001;
        let q = (u64::from(k) << 32) + 1;
        let a = u64::from_le_bytes(h[4..12].try_into().unwrap()) % (q - 3) + 2;
        if power(a.into(), q / 2, q) == q - 1 {
            return Ok(q);
        }
    }
    Err("field selection exhausted".into())
}

fn residue(e: &Event, f: &[u64], q: u64) -> bool {
    let a = u128::from(f[e.ids[0]]);
    let b = u128::from(f[e.ids[1]]);
    match e.op.as_str() {
        "add" | "mul" => {
            let v = if e.op == "add" { a + b } else { a * b };
            v % u128::from(q) == u128::from(f[e.ids[2]])
        }
        "eq" => a == b,
        // Strict order and disequality were checked on exact inputs.
        _ => true,
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    let graph = Graph::parse(fs::read_to_string(&args[2]).map_err(|e| e.to_string())?)?;
    let records = fs::read_to_string(&args[3]).map_err(|e| e.to_string())?;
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
        let root = graph.freeze(&words);
        let q = project(root)?;
        let f: Vec<u64> = words
            .iter()
            .map(|w| {
                w.iter()
                    .rev()
                    .fold(0u128, |x, &n| ((x << 16) + u128::from(n)) % u128::from(q))
                    as u64
            })
            .collect();
        // Read sets include the recorded output. Only a fully checked
        // previous revision can justify skipping an exact calculation.
        let reused = parallel(&graph.events, jobs, |e| {
            let hit = previous
                .as_ref()
                .is_some_and(|old| e.ids.iter().all(|&j| old[j] == words[j]));
            if !hit && !exact(e, &words) {
                return Err(format!("incorrect {} at {:?}", e.op, e.ids));
            }
            if !residue(e, &f, q) {
                return Err("field replay disagrees".into());
            }
            Ok(usize::from(hit))
        })?;
        reports.push(format!(
            "checked revision {} q={} gates={} exact_reused={} chunks={}",
            i + 1,
            q,
            graph.events.len(),
            reused.iter().sum::<usize>(),
            graph
                .events
                .len()
                .div_ceil(graph.events.len().div_ceil(jobs))
        ));
        previous = Some(words);
    }
    println!("{}", reports.join("\n"));
    Ok(())
}
