//! Reindex only fresh destinations, preserving their set, the order of
//! gate occurrences, and all public and externally supplied coordinates.
use super::{integer_witness, Field, Layout, Plan, Tape};
use crate::tape::NONE;
use crate::{verify_fri, Producer};
use std::{fmt::Write, fs, path::Path, time::Instant};

const NONCE: [u8; 32] = [39; 32];
const REPS: usize = 9;

fn reorder(p: &Plan, original: &str) -> (String, Vec<usize>, Vec<usize>) {
    renumber(p, original, |ids| ids.sort_unstable())
}

fn renumber(
    p: &Plan,
    original: &str,
    arrange: impl FnOnce(&mut [usize]),
) -> (String, Vec<usize>, Vec<usize>) {
    let source: Vec<_> = p.definitions().map(|d| d.output).collect();
    let mut target = source.clone();
    arrange(&mut target);
    let mut forward: Vec<_> = (0..p.wires.len()).collect();
    let mut inverse = forward.clone();
    for (from, to) in source.into_iter().zip(target) {
        forward[from] = to;
        inverse[to] = from;
    }
    if forward.iter().copied().eq(0..forward.len()) {
        return (original.to_owned(), forward, inverse);
    }
    let mut text = format!("NO-NAT-1 {}\n", p.bits);
    for wire in &p.wires {
        match wire {
            Some(k) => writeln!(text, "k {k}").unwrap(),
            None => text.push_str("v\n"),
        }
    }
    for g in &p.gates {
        text.push_str(g.name());
        for &i in g.reads() {
            write!(text, " {}", forward[i]).unwrap();
        }
        text.push('\n');
    }
    (text, forward, inverse)
}

// The decoded renaming is total. A popular one-digit ID may become a
// four-digit ID, so file-level use still requires parsing the rewrite.
#[test]
#[ignore = "generated statement size boundary"]
fn encoded_limit() {
    let source = format!(
        "NO-NAT-1 16\nv\n{}v\nadd 1 1 1000\nadd 1 1 0\n{}",
        "k 0\n".repeat(999),
        "add 0 0 0\n".repeat(14_000),
    );
    let plan = Plan::parse(&source).unwrap();
    plan.record("$boundary").unwrap();
    let (candidate, forward, _) = reorder(&plan, &source);
    assert_eq!(forward[0], 1000);
    assert!(candidate.len() > 256 * 1024);
    assert!(Plan::parse(&candidate).is_err());
}

fn line(ids: &[usize]) -> String {
    ids.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

fn schedule(t: &Tape<'_>, map: &mut String) -> usize {
    let (slots, peak) = t.exact_slots();
    let colors: Vec<_> = slots
        .into_iter()
        .map(|i| if i == NONE { peak } else { usize::from(i) })
        .collect();
    writeln!(
        map,
        "{peak} {}\n{}",
        line(&colors),
        integer_witness(t.graph, peak)
    )
    .unwrap();
    peak
}

fn median<T: Ord + Copy>(mut values: [T; REPS]) -> T {
    values.sort_unstable();
    values[REPS / 2]
}

// Log first projections in the verifier's actual order, comparing every
// retained row with the separate prover traversal.
fn observations(
    tape: &Tape<'_>,
    layout: Layout,
    f: &Field,
    boundary: &str,
    input: &[u64],
) -> Result<Vec<usize>, String> {
    let reads = std::cell::RefCell::new(Default::default());
    let mut pending = Tape::compile(tape.graph)?.pending(boundary)?;
    pending.observe(&reads);
    let mut rows = tape.rows(layout, f, input)?;
    let count = pending.checked_rows(f, layout, |_, _| {}, &mut |row| {
        assert_eq!(Some(row), rows.next());
    })?;
    assert_eq!(None, rows.next());
    let log = reads.into_inner().projections;
    assert_eq!(log.len(), count);
    Ok(log)
}

// The square and its consumer trade declaration positions. Both
// products change, and the comparison-only input has no field slot.
#[test]
fn moved_products() -> Result<(), String> {
    let source = "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\nk 7\n\
                  lt 1 4\nadd 1 6 5\nmul 5 5 3\nmul 3 2 0\neq 3 3\nlt 3 0\n";
    let p = Plan::parse(source)?;
    let (encoded, forward, _) = reorder(&p, source);
    let q = Plan::parse(&encoded)?;
    let f = Field::select(&[19; 32])?;
    for layout in [Layout::Expanded, Layout::Residual] {
        let run = |plan: &Plan| -> Result<_, String> {
            let decode = |data| {
                Tape::compile(plan)?
                    .decode_boundary(data)
                    .map(|b| b.into_tape(None))
            };
            let (_, old) = decode("$boundary 2 3 42")?;
            let (tape, new) = decode("$boundary 4 2 42")?;
            let next = Tape::compile(plan)?
                .decode_boundary("$boundary 5 3 42")?
                .materialize();
            let misses = observations(&tape, layout, &f, "$boundary 4 2 42", &new)?;
            let count = tape.committed(layout).count();
            let weights = |n| (1..=n).map(|i| f.project(&[i as u64]));
            let fused = |n| -> Result<_, String> {
                let mut changes = super::Changes::new(old.clone());
                assert!(changes
                    .rows(&tape, layout, &f, &new)?
                    .eq(tape.rows(layout, &f, &new)?));
                assert_eq!(changes.count(), 2);
                // A different accepted edit need not satisfy the old
                // correction. Check the algebra before using any weights.
                assert!(changes.notes().iter().any(|line| {
                    let super::Gate::Mul([x, y, z]) = plan.gates[line.index] else {
                        unreachable!()
                    };
                    let v = |id: usize| f.project(&next[id]);
                    let [a, b] = line.scales;
                    f.add(line.offset, f.add(f.mul(a, v(x)), f.mul(b, v(y)))) != v(z)
                }));
                changes.open(&tape, layout, &f, &new, weights(n))
            };
            assert!(fused(count - 1).is_err());
            assert!(fused(count + 1).is_err());
            let answer = fused(count)?;
            assert_eq!(answer, tape.open(layout, &f, &new, weights(count))?);
            Ok((misses, answer))
        };
        let (before, x) = run(&p)?;
        let (after, y) = run(&q)?;
        assert!(before.into_iter().map(|i| forward[i]).eq(after));
        assert_eq!(x, y);
    }
    Ok(())
}

fn measure(dir: &Path, name: &str) -> Result<(), String> {
    let path = |ext: &str| dir.join(format!("{name}.{ext}"));
    let source = fs::read_to_string(path("air")).unwrap();
    let boundary = fs::read_to_string(path("boundary")).unwrap();
    let p = Plan::parse(&source)?;
    let (candidate, r, s) = reorder(&p, &source);
    let q = Plan::parse(&candidate)?;
    let left = Tape::compile(&p)?.decode_boundary(&boundary)?;
    let right = Tape::compile(&q)?.decode_boundary(&boundary)?;
    let original = left.materialize();
    let moved = right.materialize();
    for (i, &j) in r.iter().enumerate() {
        assert_eq!(s[j], i);
        assert_eq!(original[i], moved[j]);
    }
    let (a, x) = left.into_tape(None);
    let (b, y) = right.into_tape(None);
    assert_eq!(a.live_slots(), b.live_slots());
    for (i, &j) in r.iter().enumerate() {
        assert_eq!(a.wires[i].first, b.wires[j].first);
        assert_eq!(a.wires[i].slot, b.wires[j].slot);
    }
    let plans = [&p, &q];
    let roots = plans.map(|p| p.record(&boundary).unwrap().root(&NONCE));
    assert_eq!(roots[0] == roots[1], source == candidate);
    // Compare only at a common field. The real commitments select their
    // own fields, so each proof gets its own Horner control below.
    let f = Field::select(&roots[0])?;
    let mut logs = String::new();
    for layout in [Layout::Expanded, Layout::Residual] {
        let l = observations(&a, layout, &f, &boundary, &x)?;
        let m = observations(&b, layout, &f, &boundary, &y)?;
        assert!(l.iter().map(|&i| r[i]).eq(m.iter().copied()));
        for log in [l, m] {
            logs.push_str("misses");
            for i in log {
                write!(logs, " {i}").unwrap();
            }
            logs.push('\n');
        }
        assert!(a.rows(layout, &f, &x)?.eq(b.rows(layout, &f, &y)?));
        let n = a.committed(layout).count();
        let seeds = || (1..=n).map(|i| f.project(&[i as u64]));
        assert_eq!(
            a.open(layout, &f, &x, seeds())?,
            b.open(layout, &f, &y, seeds())?
        );
    }
    let mut map = format!("{}\n{}\n", line(&r), line(&s));
    let peaks = [schedule(&a, &mut map), schedule(&b, &mut map)];
    assert!(peaks[1] <= peaks[0]);
    fs::write(path("candidate"), candidate).unwrap();
    map.push_str(&logs);
    fs::write(path("map"), map).unwrap();

    let mut setup = [0; REPS];
    let mut exact = [[0; REPS]; 2];
    let mut complete = exact;
    let mut attempts = [[0u32; REPS]; 2];
    let mut sizes = [[0usize; REPS]; 2];
    // Pair each nonce across declaration orders. Their
    // commitments and hence the costs of selecting a field can differ.
    for k in 0..=REPS {
        let nonce = [NONCE[0] + k as u8; 32];
        let start = Instant::now();
        let (text, _, _) = reorder(&p, &source);
        let rebuilt = Plan::parse(&text)?;
        let elapsed = start.elapsed().as_nanos();
        assert_eq!(rebuilt.digest(), q.digest());
        if k > 0 {
            setup[k - 1] = elapsed;
        }
        for i in [k % 2, 1 - k % 2] {
            let t = Instant::now();
            let record = plans[i].record(&boundary)?;
            let root = record.root(&nonce);
            let checked = t.elapsed().as_nanos();
            let proof = record.prove(root, &nonce, Producer::Tape { stats: false })?;
            let total = t.elapsed().as_nanos();
            let control = plans[i].record(&boundary)?;
            verify_fri(
                root,
                &proof.statement,
                &proof.proof,
                Some((control, &nonce)),
            )?;
            if k == 0 {
                let reference =
                    plans[i]
                        .record(&boundary)?
                        .prove(root, &nonce, Producer::Horner)?;
                assert_eq!(proof.statement, reference.statement);
                assert!(proof.proof == reference.proof);
            } else {
                exact[i][k - 1] = checked;
                complete[i][k - 1] = total;
                attempts[i][k - 1] = Field::select(&root)?.attempts;
                sizes[i][k - 1] = proof.proof.len();
            }
        }
    }
    let mut report = String::from(concat!(
        "plan,wire_bits,slots,gates,products_and_sums,exact_words,",
        "field_attempts,relabel_ns,commit_ns,total_ns,proof_bytes\n"
    ));
    for (i, label) in ["source", "candidate"].into_iter().enumerate() {
        let rebuild = if i == 1 { median(setup) } else { 0 };
        writeln!(
            report,
            "{label},{},{},{},{},{},{},{},{},{},{}",
            p.bits,
            p.wires.len(),
            p.gates.len(),
            p.definitions().count(),
            peaks[i],
            median(attempts[i]),
            rebuild,
            median(exact[i]),
            median(complete[i]),
            median(sizes[i])
        )
        .unwrap();
    }
    fs::write(path("csv"), report).unwrap();
    Ok(())
}

// The public Pythagorean query has two distinct accepted assignments.
// Reverse the generated IDs to move both product cuts and their operands.
fn edited(dir: &Path) -> Result<(), String> {
    let read = |name| fs::read_to_string(dir.join(name)).unwrap();
    let source = read("edit.air");
    let p = Plan::parse(&source)?;
    let (text, _, _) = renumber(&p, &source, |ids| ids.reverse());
    let q = Plan::parse(&text)?;
    let old = read("edit.old");
    let new = read("edit.new");
    let bad = read("edit.mixed");
    let f = Field::select(&[19; 32])?;
    for plan in [&p, &q] {
        assert!(plan.record(&bad).is_err());
    }
    for layout in [Layout::Expanded, Layout::Residual] {
        let changes = |plan| -> Result<_, String> {
            let decode = |data| {
                Tape::compile(plan)?
                    .decode_boundary(data)
                    .map(|b| b.into_tape(None))
            };
            let (_, previous) = decode(&old)?;
            let (tape, current) = decode(&new)?;
            let mut delta = super::Changes::new(previous);
            delta.trace = Some(Default::default());
            assert!(delta
                .rows(&tape, layout, &f, &current)?
                .eq(tape.rows(layout, &f, &current)?));
            Ok((tape, current, delta))
        };
        let (_, _, before) = changes(&p)?;
        let (renamed, current, after) = changes(&q)?;
        assert!(!before.notes().is_empty());
        assert_eq!(before.notes(), after.notes());
        assert_eq!(before.trace, after.trace);
        let weights = || (1..=renamed.committed(layout).count()).map(|i| f.project(&[i as u64]));
        let fresh = renamed.open(layout, &f, &current, weights())?;
        assert_eq!(
            before.open(&renamed, layout, &f, &current, weights())?,
            fresh
        );
        assert_eq!(
            after.open(&renamed, layout, &f, &current, weights())?,
            fresh
        );
    }
    fs::write(dir.join("edit.candidate"), text).unwrap();
    fs::write(dir.join("edit.field"), f.decimal_modulus()).unwrap();
    Ok(())
}

pub(super) fn run(dir: &Path) -> Result<(), String> {
    edited(dir)?;
    let names = fs::read_to_string(dir.join("names.txt")).unwrap();
    for n in names.lines() {
        assert!(n
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_')));
        measure(dir, n)?;
    }
    Ok(())
}
