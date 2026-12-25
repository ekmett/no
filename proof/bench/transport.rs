//! Opt-in cost comparison. Hold the current opening fixed while the
//! checked predecessor varies. Every timed result has an independent check.
use super::{changes::Product, Changes, Element, Field, Gate, Layout, Plan, Step, Tape, ZERO};
use crate::{verify_fri, Producer};
use std::{fmt::Write, time::Instant};

const CASES: [&str; 7] = ["direct", "same", "first", "last", "sum", "product", "dense"];
const REPS: usize = 15;
const NONCE: [u8; 32] = [41; 32];

fn input(case: &str, n: usize) -> String {
    let mut line = String::from("$boundary");
    for i in 0..n {
        line.push_str(match case {
            "sum" => " 8 8",      // same sum, changed product
            "product" => " 0 12", // changed sum, same product and square
            "middle" if i == n / 2 => " 0 12",
            "first" if i == 0 => " 2 3",
            "last" if i + 1 == n => " 2 3",
            "dense" => " 2 3",
            "unchanged_tail" if i != 0 => " 2 3",
            _ => " 7 9",
        });
    }
    line
}

fn fixture(n: usize, swap: bool) -> Result<Plan, String> {
    // s = x + y, p = s*y, r = p*p, t = r+p. Repeat the first
    // product as an obligation, sharing the sum and both factors.
    let mut source = String::from("NO-NAT-1 256\n");
    for j in 0..n {
        let [x, y, s, p, r, t] = std::array::from_fn(|i| 6 * j + i);
        let (a, b) = if swap { (y, s) } else { (s, y) };
        writeln!(
            source,
            "v\nv\nv\nv\nv\nv\nadd {x} {y} {s}\nmul {a} {b} {p}\n\
            mul {p} {p} {r}\nadd {r} {p} {t}\nmul {s} {y} {p}\nle {x} {y}"
        )
        .unwrap();
    }
    Plan::parse(&source)
}

fn checked(plan: &Plan, text: &str) -> Result<Vec<u64>, String> {
    Ok(Tape::compile(plan)?
        .decode_boundary(text)?
        .into_tape(None)
        .1)
}

fn measure(n: usize, full: bool) -> Result<(), String> {
    let plan = fixture(n, false)?;
    let tape = Tape::compile(&plan)?;
    let records = CASES.map(|case| input(case, n));
    let target = &records[0];
    let pin = plan.record(target)?.root(&NONCE);
    let f = Field::select(&pin)?;
    let z = f.project(&[3]);
    let checked = records.each_ref().map(|s| checked(&plan, s).unwrap());
    let current = &checked[0];
    for layout in [Layout::Expanded, Layout::Residual] {
        let table = f.trace_table(tape.rows(layout, &f, current)?, 0)?;
        let seeds = || f.reverse_lagrange(table.0[0].len(), table.1, z);
        let expected = tape.open(layout, &f, current, seeds())?;
        let reference = if full {
            let p =
                plan.record(target)?
                    .prove_with_layout(pin, &NONCE, layout, Producer::Horner)?;
            verify_fri(
                pin,
                &p.statement,
                &p.proof,
                Some((plan.record(target)?, &NONCE)),
            )?;
            Some(p)
        } else {
            None
        };
        let mut times = [[0u128; REPS]; CASES.len()];
        let mut cuts = [(0, 0); CASES.len()];
        for r in 0..=REPS {
            for p in 0..CASES.len() {
                let j = (r + p) % CASES.len();
                let elapsed = if let Some(reference) = &reference {
                    let start = Instant::now();
                    let now = plan.record(target)?;
                    let proof = if j == 0 {
                        now.prove_with_layout(pin, &NONCE, layout, Producer::Tape { stats: true })?
                    } else {
                        now.prove_from(pin, &NONCE, layout, plan.record(&records[j])?)?
                    };
                    let took = start.elapsed();
                    assert_eq!(proof.statement, reference.statement);
                    assert_eq!(proof.proof, reference.proof);
                    took
                } else {
                    let mut changes = Changes::new(checked[j].clone());
                    let start = Instant::now();
                    let (actual, result) = if j == 0 {
                        let actual = f.trace_table(tape.rows(layout, &f, current)?, 0)?;
                        (actual, tape.open(layout, &f, current, seeds())?)
                    } else {
                        let actual = f.trace_table(changes.rows(&tape, layout, &f, current)?, 0)?;
                        cuts[j] = (changes.count(), changes.bytes());
                        (actual, changes.open(&tape, layout, &f, current, seeds())?)
                    };
                    let took = start.elapsed();
                    assert_eq!(actual, table);
                    assert_eq!(result, expected);
                    took
                };
                if r > 0 {
                    times[j][r - 1] = elapsed.as_nanos();
                }
            }
        }
        for (j, case) in CASES.iter().enumerate() {
            times[j].sort_unstable();
            let ns = times[j][REPS / 2];
            let (count, bytes) = cuts[j];
            if full {
                println!("proof,{n},{layout:?},{case},{ns},,");
            } else {
                println!("tape,{n},{layout:?},{case},{ns},{count},{bytes}");
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "measure trace, opening and complete proof costs in release mode"]
fn transport_cost() -> Result<(), String> {
    println!("work,groups,layout,predecessor,median_ns,products,retained_bytes");
    measure(512, false)?;
    measure(16, true)
}

// None means no matching fresh product at this occurrence. A false
// equation can be discarded only after establishing its gate identity.
fn equation(
    tape: &Tape<'_>,
    f: &Field,
    step: &Step<'_>,
    live: &[Element],
    note: &Product,
) -> Option<bool> {
    if step.index != note.index || step.affine || !tape.definition(step.index) {
        return None;
    }
    let Gate::Mul([x, y, z]) = *step.gate else {
        return None;
    };
    let value = |id: usize| live[usize::from(tape.wires[id].slot)];
    let mut predicted = note.offset;
    for (id, slope) in [x, y].into_iter().zip(note.scales) {
        if slope != ZERO {
            predicted = f.add(predicted, f.mul(slope, value(id)));
        }
    }
    Some(predicted == value(z))
}

// Check a potentially partial log against the checked *current* values.
// An omitted product remains a normal tape input. This establishes no
// claim about how the log was produced or which predecessor it used.
fn checked_rows(
    tape: &Tape<'_>,
    layout: Layout,
    f: &Field,
    current: &[u64],
    mut pending: &[Product],
    out: &mut Vec<[Element; 5]>,
) -> Result<(), String> {
    out.clear();
    let rows = tape.forward(layout, f, current, |step, live| {
        let Some((note, tail)) = pending.split_first() else {
            return;
        };
        if equation(tape, f, step, live, note) == Some(true) {
            pending = tail;
        }
    })?;
    out.extend(rows);
    // Every gate index is visited at most once. A mismatch (including a
    // duplicate or an out-of-order key) therefore stays pending forever.
    if let Some(note) = pending.first() {
        out.clear();
        return Err(format!(
            "unverified product correction at gate {}",
            note.index
        ));
    }
    Ok(())
}

fn compare(
    tape: &Tape<'_>,
    layout: Layout,
    f: &Field,
    current: &[u64],
    notes: &[Product],
) -> Result<(), String> {
    let mut rows = Vec::new();
    checked_rows(tape, layout, f, current, notes, &mut rows)?;
    let table = f.trace_table(rows.into_iter(), 0)?;
    assert_eq!(table, f.trace_table(tape.rows(layout, f, current)?, 0)?);
    let seeds = || f.reverse_lagrange(table.0[0].len(), table.1, f.project(&[3]));
    assert_eq!(
        tape.reverse(layout, f, current, seeds(), notes)?,
        tape.open(layout, f, current, seeds())?
    );
    Ok(())
}

#[test]
fn correction_checks() -> Result<(), String> {
    let plan = fixture(2, false)?;
    let swapped = fixture(2, true)?;
    let tape = Tape::compile(&plan)?;
    let reversed = Tape::compile(&swapped)?;
    let target = input("direct", 2);
    let f = Field::select(&plan.record(&target)?.root(&NONCE))?;
    let current = checked(&plan, &target)?;
    let mirrored = checked(&swapped, &target)?;
    let third = checked(&plan, "$boundary 7 9 0 12")?;
    let mut changes = Changes::new(checked(&plan, &input("dense", 2))?);
    let _ = f.trace_table(changes.rows(&tape, Layout::Expanded, &f, &current)?, 0)?;
    let notes = changes.notes();
    assert_eq!(
        notes.iter().map(|x| x.index).collect::<Vec<_>>(),
        [1, 2, 7, 8]
    );
    let at = |index| Product { index, ..notes[0] };
    let literal = Plan::parse("NO-NAT-1 16\nk 2\nv\nv\nmul 0 1 2\n")?;
    let affine = Tape::compile(&literal)?;
    let scaled = checked(&literal, "$boundary 4")?;
    let mut reverse = at(1);
    reverse.scales.swap(0, 1);
    let [a, b] = notes[1].scales;
    let square = Product {
        scales: [f.add(a, b), ZERO],
        ..notes[1]
    };
    for layout in [Layout::Expanded, Layout::Residual] {
        compare(&tape, layout, &f, &current, notes)?;
        compare(&tape, layout, &f, &current, &[])?;
        // The last group has a changed sum but the same product.
        // Its old product equation is stale, its square still holds.
        compare(&tape, layout, &f, &third, &notes[..2])?;
        compare(&tape, layout, &f, &third, &notes[3..])?;
        let reject = |plan: &Tape<'_>, data: &[u64], bad: &[Product]| {
            let mut rows = Vec::new();
            assert!(checked_rows(plan, layout, &f, data, bad, &mut rows).is_err());
            assert!(rows.is_empty());
        };
        reject(&tape, &third, notes);
        compare(&tape, layout, &f, &current, std::slice::from_ref(&square))?;
        compare(
            &reversed,
            layout,
            &f,
            &mirrored,
            std::slice::from_ref(&reverse),
        )?;
        reject(&reversed, &mirrored, &notes[..1]);
        let scaled_note = [Product {
            index: 0,
            scales: [ZERO; 2],
            offset: f.project(&[8]),
        }];
        reject(&affine, &scaled, &scaled_note);
        assert_eq!(
            repair(&affine, layout, &f, &scaled, &scaled_note).unwrap_err(),
            Problem::Foreign(0)
        );
        let reject = |bad: &[Product]| reject(&tape, &current, bad);
        // Gate 4 computes the right value, but is a repeated constraint.
        for key in [0, 4, 5, usize::MAX] {
            reject(&[at(key)]);
        }
        reject(&[at(1), at(1)]);
        reject(&[at(7), at(1)]);
        reject(&[Product {
            offset: f.add(notes[0].offset, f.project(&[1])),
            ..notes[0]
        }]);
    }
    Ok(())
}

fn median(mut samples: [i128; REPS]) -> i128 {
    samples.sort_unstable();
    samples[REPS / 2]
}

// Time forward rows into the same preallocated buffer. Padding and
// opening are outside the timer, as are producing the retained log and
// cloning the previous compact input for regeneration.
#[test]
#[ignore = "compare validating corrections in the current trace with rebuilding them"]
fn correction_cost() -> Result<(), String> {
    let n = 512;
    let plan = fixture(n, false)?;
    let tape = Tape::compile(&plan)?;
    let target = input("direct", n);
    let f = Field::select(&plan.record(&target)?.root(&NONCE))?;
    let current = checked(&plan, &target)?;
    let changed_head = checked(&plan, &input("unchanged_tail", n))?;
    let z = f.project(&[3]);
    println!(concat!(
        "\ngroups,layout,edit,rows,equations,nonzero_slopes,",
        "regenerated,retained_bytes,old_scratch_elements,",
        "direct_ns,checked_ns,rebuild_ns,check_extra_ns,rebuild_extra_ns"
    ));
    for layout in [Layout::Expanded, Layout::Residual] {
        let expected_rows = tape.rows(layout, &f, &current)?.collect::<Vec<_>>();
        let mut rows = Vec::with_capacity(expected_rows.len());
        let table = f.trace_table(expected_rows.iter().copied(), 0)?;
        let seeds = || f.reverse_lagrange(table.0[0].len(), table.1, z);
        let expected = tape.open(layout, &f, &current, seeds())?;
        for edit in CASES[1..].iter().copied().chain(["unrelated"]) {
            // In the last case, keep only the first group's corrections
            // from a prior endpoint. All other groups have since changed.
            let (old, endpoint) = if edit == "unrelated" {
                ("dense", &changed_head)
            } else {
                (edit, &current)
            };
            let previous = checked(&plan, &input(old, n))?;
            let mut cached = Changes::new(previous.clone());
            let _ = f.trace_table(cached.rows(&tape, layout, &f, endpoint)?, 0)?;
            let notes = cached.notes();
            let slopes = notes
                .iter()
                .flat_map(|p| p.scales)
                .filter(|&a| a != ZERO)
                .count();
            compare(&tape, layout, &f, &current, notes)?;

            let mut times = [[0i128; REPS]; 3];
            let mut counts = (0, 0);
            for r in 0..=REPS {
                let mut fresh = Changes::new(previous.clone());
                for j in 0..3 {
                    let method = (j + r) % 3;
                    rows.clear();
                    let start = Instant::now();
                    match method {
                        0 => rows.extend(tape.rows(layout, &f, &current)?),
                        1 => checked_rows(&tape, layout, &f, &current, notes, &mut rows)?,
                        _ => rows.extend(fresh.rows(&tape, layout, &f, &current)?),
                    }
                    let elapsed = start.elapsed();
                    assert_eq!(rows, expected_rows);
                    if r > 0 {
                        times[method][r - 1] = elapsed.as_nanos() as i128;
                    }
                }
                counts = (fresh.count(), fresh.forward_elements());
                assert_eq!(fresh.open(&tape, layout, &f, &current, seeds())?, expected);
            }
            let [direct, verify, build] = times.map(median);
            let extra =
                |method: usize| median(std::array::from_fn(|r| times[method][r] - times[0][r]));
            println!(
                "{n},{layout:?},{edit},{},{},{slopes},{},{},{},{direct},{verify},{build},{},{}",
                table.1,
                notes.len(),
                counts.0,
                cached.bytes(),
                counts.1,
                extra(1),
                extra(2)
            );
        }
    }
    Ok(())
}

#[derive(Debug, PartialEq)]
enum Problem {
    Duplicate(usize),
    Conflict(usize),
    OutOfOrder(usize, usize),
    Foreign(usize),
    Input(String),
}

#[derive(Debug)]
struct Repair {
    rows: Vec<[Element; 5]>,
    kept: Vec<Product>,
    stale: Vec<usize>,
}

// Check the original order before discarding anything. A stale equation
// cannot excuse a duplicate key, a conflict, or an order violation.
fn repair(
    tape: &Tape<'_>,
    layout: Layout,
    f: &Field,
    current: &[u64],
    mut pending: &[Product],
) -> Result<Repair, Problem> {
    for (left, right) in pending.iter().zip(pending.iter().skip(1)) {
        if left.index > right.index {
            return Err(Problem::OutOfOrder(left.index, right.index));
        }
        if left.index == right.index {
            return Err(if left == right {
                Problem::Duplicate(left.index)
            } else {
                Problem::Conflict(left.index)
            });
        }
    }
    let mut kept = Vec::new();
    let mut stale = Vec::new();
    let rows = tape
        .forward(layout, f, current, |step, live| {
            let Some((note, tail)) = pending.split_first() else {
                return;
            };
            match equation(tape, f, step, live, note) {
                None => return,
                Some(true) => kept.push(Product { ..*note }),
                Some(false) => stale.push(note.index),
            }
            pending = tail;
        })
        .map_err(Problem::Input)?
        .collect();
    // An unmatched key poisons even a successfully repaired prefix.
    if let Some(note) = pending.first() {
        return Err(Problem::Foreign(note.index));
    }
    Ok(Repair { rows, kept, stale })
}

// Independent small oracle. Check full integer cells without consulting
// tape slots, a forward callback, or the incremental definition mask.
fn valid_subsequence(plan: &Plan, f: &Field, cells: &[Vec<u64>], notes: &[Product]) -> bool {
    notes.windows(2).all(|p| p[0].index < p[1].index)
        && notes.iter().all(|note| {
            let Some(&Gate::Mul([x, y, z])) = plan.gates.get(note.index) else {
                return false;
            };
            if z == x
                || z == y
                || [x, y, z].iter().any(|&i| plan.wires[i].is_some())
                || plan.gates[..note.index]
                    .iter()
                    .any(|gate| gate.reads().contains(&z))
            {
                return false;
            }
            let [u, v, w] = [x, y, z].map(|i| f.project(&cells[i]));
            let [a, b] = note.scales;
            f.sub(w, f.add(f.mul(a, u), f.mul(b, v))) == note.offset
        })
}

fn subsequence(notes: &[Product], mask: usize) -> Vec<Product> {
    notes
        .iter()
        .enumerate()
        .filter(|(i, _)| mask & (1 << i) != 0)
        .map(|(_, entry)| Product { ..*entry })
        .collect()
}

// Every product and square changes from (2,3) to (7,9). The log is
// independent of the choice between expanded and residual rows.
fn dense_log(tape: &Tape<'_>, n: usize) -> Result<(Field, Changes), String> {
    let target = input("direct", n);
    let f = Field::select(&tape.graph.record(&target)?.root(&NONCE))?;
    let mut changes = Changes::new(checked(tape.graph, &input("dense", n))?);
    let current = checked(tape.graph, &target)?;
    changes
        .rows(tape, Layout::Expanded, &f, &current)?
        .for_each(drop);
    assert_eq!(changes.count(), 2 * n);
    Ok((f, changes))
}

#[test]
fn greatest_repair() -> Result<(), String> {
    let plan = fixture(3, false)?;
    let tape = Tape::compile(&plan)?;
    let (f, changes) = dense_log(&tape, 3)?;
    let notes = changes.notes();
    let mut overlays = 0;
    let mut candidates = 0;
    for endpoint in [
        input("direct", 3),
        "$boundary 3 4 3 4 3 4".into(),
        input("middle", 3),
        "$boundary 0 12 7 9 8 8".into(),
    ] {
        let words = checked(&plan, &endpoint)?;
        let cells = tape.expand(&words[..tape.supplied() * (plan.bits / 16)])?;
        for mask in 0..1 << notes.len() {
            let offered = subsequence(notes, mask);
            // The union of every valid submask must itself be valid,
            // and repair must return exactly that union in source order.
            let mut union = 0;
            for sub in 0..1 << offered.len() {
                if valid_subsequence(&plan, &f, &cells, &subsequence(&offered, sub)) {
                    union |= sub;
                }
                candidates += 1;
            }
            for layout in [Layout::Expanded, Layout::Residual] {
                let got = repair(&tape, layout, &f, &words, &offered).unwrap();
                assert_eq!(got.kept, subsequence(&offered, union));
                assert!(valid_subsequence(&plan, &f, &cells, &got.kept));
                assert!(got
                    .stale
                    .iter()
                    .copied()
                    .eq(subsequence(&offered, !union).iter().map(|p| p.index)));
                assert!(got.rows.into_iter().eq(tape.rows(layout, &f, &words)?));
                compare(&tape, layout, &f, &words, &got.kept)?;
                overlays += 1;
            }
        }
    }
    println!("{overlays} repairs, {candidates} independent subsequences");
    Ok(())
}

#[test]
fn repair_diagnostics() -> Result<(), String> {
    let plan = fixture(2, false)?;
    let tape = Tape::compile(&plan)?;
    let (f, changes) = dense_log(&tape, 2)?;
    let first = &changes.notes()[0];
    let changed = checked(&plan, "$boundary 0 12 7 9")?;
    let at = |index| Product { index, ..*first };
    for layout in [Layout::Expanded, Layout::Residual] {
        let issue = |bad: &[Product]| repair(&tape, layout, &f, &changed, bad).unwrap_err();
        assert_eq!(issue(&[at(1), at(1)]), Problem::Duplicate(1));
        let constant = Product {
            index: 1,
            scales: [ZERO; 2],
            offset: f.project(&[144]),
        };
        // Only the first equation is stale. Dropping it before checking
        // the original order would turn this conflict into a valid log.
        assert_eq!(issue(&[at(1), constant]), Problem::Conflict(1));
        assert_eq!(issue(&[at(7), at(1)]), Problem::OutOfOrder(7, 1));
        assert_eq!(issue(&[at(0), at(7), at(7)]), Problem::Duplicate(7));
        assert_eq!(issue(&[at(1), at(1), at(0)]), Problem::Duplicate(1));
        for key in [0, 3, 4, 5, usize::MAX] {
            assert_eq!(issue(&[at(key)]), Problem::Foreign(key));
        }
        assert_eq!(issue(&[at(1), at(7), at(10)]), Problem::Foreign(10));
        let square = &changes.notes()[1];
        let [a, b] = square.scales;
        let collapsed = Product {
            scales: [f.add(a, b), ZERO],
            ..*square
        };
        // Distinct coefficients conflict even on a square where they
        // describe the same function of the repeated operand.
        assert_eq!(
            issue(&[Product { ..*square }, collapsed]),
            Problem::Conflict(square.index)
        );
    }
    Ok(())
}

#[test]
fn repair_one_middle_product() -> Result<(), String> {
    let n = 512;
    let plan = fixture(n, false)?;
    let tape = Tape::compile(&plan)?;
    let (f, changes) = dense_log(&tape, n)?;
    let changed = checked(&plan, &input("middle", n))?;
    for layout in [Layout::Expanded, Layout::Residual] {
        let got = repair(&tape, layout, &f, &changed, changes.notes()).unwrap();
        assert_eq!(got.stale, [changes.notes()[2 * (n / 2)].index]);
        assert_eq!(got.kept.len(), changes.count() - 1);
        assert!(got.rows.into_iter().eq(tape.rows(layout, &f, &changed)?));
        compare(&tape, layout, &f, &changed, &got.kept)?;
    }
    Ok(())
}
