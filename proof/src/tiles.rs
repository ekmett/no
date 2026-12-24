//! A public cut interface for bounded arithmetic. The verifier derives
//! the partition from the original plan. Every crossing variable has a
//! single exact value, supplied once and fixed in every touching tile.
use super::{
    digits, fs, io, produce,
    record::{parallel, workers, Graph},
    verify, Plan, ProofOptions, Read,
};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::ops::Range;

const MAGIC: &[u8] = b"NO-TILES-1\n";
struct Partition {
    tiles: Vec<Range<usize>>,
    shared: BTreeSet<usize>,
    cap: usize,
}

impl Graph {
    fn split(&self) -> Partition {
        let n = self.bits / 16;
        // A single 512-bit binary gate needs up to 254 columns.
        let cap = 96.max(8 * n - 2);
        let mut tiles = Vec::new();
        let mut shared = BTreeSet::new();
        let mut owner = vec![None; self.wires.len()];
        let mut start = 0;
        while start < self.events.len() {
            let mut inputs = BTreeSet::new();
            let mut scratch = 0;
            let mut end = start;
            for e in &self.events[start..] {
                let extra = match e.op.as_str() {
                    "ne" => 1,
                    "lt" | "le" => 4 * n - 2,
                    "mul" | "add" => 2 * (n - 1),
                    _ => 0,
                };
                let fresh: BTreeSet<_> = e
                    .ids
                    .iter()
                    .copied()
                    .filter(|&i| self.wires[i].is_none() && !inputs.contains(&i))
                    .collect();
                let count = (inputs.len() + fresh.len()).max(1);
                if scratch + extra + 2 * n * count > cap || end - start == 64 {
                    break;
                }
                for id in fresh {
                    if owner[id].replace(start).is_some() {
                        shared.insert(id);
                    }
                    inputs.insert(id);
                }
                scratch += extra;
                end += 1;
            }
            // The maximum cost of any one gate is covered by cap.
            assert!(end > start);
            tiles.push(start..end);
            start = end;
        }
        Partition { tiles, shared, cap }
    }
    fn tile(
        &self,
        range: &Range<usize>,
        public: &HashMap<usize, String>,
        values: Option<&[String]>,
        root: &[u8; 32],
    ) -> Result<(Plan, String), String> {
        let mut ir = format!("NO-NAT-1 {}\n", self.bits);
        let mut witness = "$values".to_string();
        let mut map = HashMap::new();
        let mut variables = 0;
        for e in &self.events[range.clone()] {
            let mut line = e.op.clone();
            for &id in &e.ids {
                let next = map.len();
                let index = map.entry(id).or_insert_with(|| {
                    if let Some(s) = self.wires[id].as_ref().or_else(|| public.get(&id)) {
                        writeln!(ir, "k {s}").unwrap();
                    } else {
                        variables += 1;
                        ir.push_str("v\n");
                        if let Some(v) = values {
                            write!(witness, " {}", v[id]).unwrap();
                        }
                    }
                    next
                });
                write!(line, " {index}").unwrap();
            }
            writeln!(ir, "{line}").unwrap();
        }
        if variables == 0 {
            // The ordinary arithmetic AIR needs a nonempty register set.
            // This fixed zero witness adds no freedom to a public tile.
            let i = map.len();
            writeln!(ir, "v\nk 0\neq {i} {}", i + 1).unwrap();
            witness.push_str(" 0");
        }
        let mut plan = Plan::parse(ir)?;
        // Bind each child transcript to the original verifier-supplied
        // statement and its exact interval of gates, even for equal tiles.
        plan.source.push_str("NO-TILE-1 ");
        for byte in root {
            write!(plan.source, "{byte:02x}").unwrap();
        }
        writeln!(plan.source, " {} {}", range.start, range.end).unwrap();
        Ok((plan, witness))
    }
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Result<&'a [u8], String> {
    let (head, tail) = input.split_at_checked(n).ok_or("truncated tiled proof")?;
    *input = tail;
    Ok(head)
}
fn make(
    g: &Graph,
    parts: &Partition,
    values: &[String],
    jobs: usize,
    opts: &ProofOptions,
) -> Result<Vec<u8>, String> {
    let root = g.digest();
    let mut data = MAGIC.to_vec();
    let mut public = HashMap::new();
    for &i in &parts.shared {
        let s = &values[i];
        data.push(s.len() as u8);
        data.extend(s.as_bytes());
        public.insert(i, s.clone());
    }
    let proofs = parallel(&parts.tiles, jobs, |range| {
        let (plan, local) = g.tile(range, &public, Some(values), &root)?;
        if plan.width > parts.cap {
            return Err("tile width exceeded".into());
        }
        produce(&plan, &local, opts)
    })?;
    for proof in proofs {
        data.extend((proof.len() as u32).to_le_bytes());
        data.extend(proof);
    }
    Ok(data)
}

fn check(
    g: &Graph,
    parts: &Partition,
    mut data: &[u8],
    jobs: usize,
    opts: &ProofOptions,
) -> Result<usize, String> {
    if take(&mut data, MAGIC.len())? != MAGIC {
        return Err("bad tile header".into());
    }
    let root = g.digest();
    let mut public = HashMap::new();
    for &i in &parts.shared {
        let n = take(&mut data, 1)?[0] as usize;
        let s = std::str::from_utf8(take(&mut data, n)?).map_err(|_| "bad link encoding")?;
        if n > 1 && s.starts_with('0') {
            return Err("noncanonical link".into());
        }
        digits(s, g.bits / 16)?;
        public.insert(i, s.to_owned());
    }
    let mut tasks = Vec::new();
    for range in &parts.tiles {
        let len = u32::from_le_bytes(take(&mut data, 4)?.try_into().unwrap()) as usize;
        tasks.push((range, take(&mut data, len)?));
    }
    if !data.is_empty() {
        return Err("trailing tile data".into());
    }
    let widths = parallel(&tasks, jobs, |(range, proof)| {
        let (plan, _) = g.tile(range, &public, None, &root)?;
        let width = plan.width;
        if width > parts.cap {
            return Err("tile width exceeded".into());
        }
        verify(plan, proof, opts.clone())?;
        Ok(width)
    })?;
    Ok(*widths.iter().max().unwrap())
}

pub fn run(args: &[String], opts: ProofOptions) -> Result<(), String> {
    let ioerr = |e: io::Error| e.to_string();
    let g = Graph::parse(fs::read_to_string(&args[2]).map_err(ioerr)?)?;
    let parts = g.split();
    let jobs = workers()?;
    let prove = args[1] == "prove-tiles";
    let proof = if prove {
        let mut line = String::new();
        io::stdin().read_to_string(&mut line).map_err(ioerr)?;
        let values = g.cells(&line, |text, _| {
            let v = text.trim_start_matches('0');
            if v.is_empty() {
                "0".to_string()
            } else {
                v.to_owned()
            }
        })?;
        make(&g, &parts, &values, jobs, &opts)?
    } else {
        fs::read(&args[3]).map_err(ioerr)?
    };
    let width = check(&g, &parts, &proof, jobs, &opts)?;
    if prove {
        fs::write(&args[3], &proof).map_err(ioerr)?;
    }
    println!(
        "verified {} tiles, {} public links, max width {}/{}, {} bytes",
        parts.tiles.len(),
        parts.shared.len(),
        width,
        parts.cap,
        proof.len()
    );
    Ok(())
}
