//! Test-only bridge to the independent physical storage model. No schedule
//! is added to the proof format. Lean recomputes when a slot can be freed.
use super::{Changes, Field, Gate, Layout, Plan, Tape, ZERO};
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

// Each product of private operands remains a committed observation,
// in its original position among other nonlinear products, even if the
// corresponding result is absent from the transmitted opening.
fn products(tape: &Tape<'_>) {
    let p = tape.graph;
    let private = |x: usize, y: usize| p.wires[x].is_none() && p.wires[y].is_none();
    let expected: Vec<_> = p
        .gates
        .iter()
        .filter_map(|gate| match *gate {
            Gate::Mul([x, y, z]) if private(x, y) => Some([x, y, z]),
            _ => None,
        })
        .collect();
    for layout in [Layout::Expanded, Layout::Residual] {
        let observed: Vec<_> = tape
            .committed(layout)
            .filter_map(|row| match row.data {
                [Some(x), Some(y), Some(z)] if row.selector == 1 && private(x, y) => {
                    Some([x, y, z])
                }
                _ => None,
            })
            .collect();
        assert_eq!(observed, expected);
    }
}

// Derive the field intervals from ring rows, counting each wire once
// even if it appears in multiple columns of a row.
fn field_witness(tape: &Tape<'_>) -> String {
    let gates = &tape.graph.gates;
    let mut spans = vec![None; tape.wires.len()];
    for (i, gate) in gates.iter().enumerate() {
        if let Some(row) = gate.row() {
            for id in row.data.into_iter().flatten() {
                spans[id].get_or_insert((i, i)).1 = i;
            }
        }
    }
    witness(tape.live_slots(), gates.len(), spans)
}

// Only reconstructed integers occupy scratch. A value must survive
// both its final use (including comparisons) and its publication. The
// earliest publication gate is the prefix maximum of definition times.
fn integer_witness(plan: &Plan, peak: usize) -> String {
    let mut spans = vec![None; plan.wires.len()];
    for (i, (gate, def)) in plan.instructions().enumerate() {
        if let Some(d) = def {
            spans[d.output] = Some((i, i));
        }
        for &id in gate.reads() {
            if let Some((_, end)) = &mut spans[id] {
                *end = i;
            }
        }
    }
    let mut published = 0;
    for (start, end) in spans.iter_mut().flatten() {
        published = published.max(*start);
        *end = (*end).max(published);
    }
    witness(peak, plan.gates.len(), spans)
}

// At one gate, supply as many overlapping intervals as the actual
// coloring needs. Neither certificate depends on a choice of free slot.
fn witness(peak: usize, gates: usize, spans: Vec<Option<(usize, usize)>>) -> String {
    if peak == 0 {
        assert!(spans.iter().all(Option::is_none));
        return "none".into();
    }
    let mut delta = vec![0isize; gates + 1];
    for &(first, last) in spans.iter().flatten() {
        delta[first] += 1;
        delta[last + 1] -= 1;
    }
    let mut live = 0;
    let gate = delta
        .into_iter()
        .position(|d| {
            live += d;
            live == peak as isize
        })
        .expect("no event needs the allocated peak");
    let mut claim = gate.to_string();
    for (id, span) in spans.into_iter().enumerate() {
        if span.is_some_and(|(a, b)| a <= gate && gate <= b) {
            write!(claim, " {id}").unwrap();
        }
    }
    claim
}

fn cases(out: &mut String, src: &str, conflicts: &[(usize, usize)], invalid: &[&str]) {
    let plan = Plan::parse(src).unwrap();
    let tape = Tape::compile(&plan).unwrap();
    products(&tape);
    let peak = tape.live_slots();
    let claim = field_witness(&tape);
    let mut colors: Vec<_> = tape.wires.iter().map(|w| w.slot).collect();
    let mut emit = |verdict: &str, bound: usize, slots: &[u16], witness: &str| {
        write!(out, "{verdict} {bound}").unwrap();
        for slot in slots {
            write!(out, " {slot}").unwrap();
        }
        write!(out, "|{witness}").unwrap();
        for (i, wire) in tape.wires.iter().enumerate() {
            write!(out, "{}{}", if i == 0 { '\n' } else { ' ' }, wire.first).unwrap();
        }
        writeln!(out, "\n{src}").unwrap();
    };
    emit("accept", peak, &colors, &claim);
    if !invalid.is_empty() {
        // Permuting colors preserves validity. Adding an unused slot
        // keeps the schedule valid but can no longer match the lower bound.
        let mut renamed = colors.clone();
        for slot in renamed.iter_mut().filter(|s| **s != super::NONE) {
            *slot = (peak - 1) as u16 - *slot;
        }
        emit("renamed", peak, &renamed, &claim);
        emit("suboptimal", peak + 1, &colors, &claim);
        for bad in invalid {
            emit("invalid_witness", peak, &colors, bad);
        }
    }
    for &(a, b) in conflicts {
        let old = colors[b];
        assert_ne!(old, colors[a]);
        colors[b] = colors[a];
        emit("reject", peak, &colors, &claim);
        colors[b] = old;
    }
    if let Some(slot) = colors.iter_mut().find(|x| **x != super::NONE) {
        *slot = peak as u16;
        emit("reject", peak, &colors, &claim);
    }
}

// Record the checked gate clock separately from the compressed field
// domain. A cache hit still consumes a column, even for x*x or x=x.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Access {
    Gate(usize),
    Read(usize),
    Write(usize),
    Emit(usize, usize),
    Row(usize),
    Field { id: usize, slot: usize, miss: bool },
}

fn cursors(
    plan: &Plan,
    data: &str,
    full: &[Vec<u64>],
    compact: &[u64],
    slots: &[u16],
    peak: usize,
) -> ([usize; 2], String) {
    let field = Field::select(&[17; 32]).unwrap();
    let trace = std::cell::RefCell::new(super::Reads::default());
    let mut pending = Tape::compile(plan).unwrap().pending(data).unwrap();
    pending.observe(&trace);
    assert_eq!(trace.borrow().peak, peak);
    assert!(slots
        .iter()
        .map(|&s| usize::from(s))
        .eq(trace.borrow().slots.iter().copied()));

    let start = || trace.borrow_mut().cursor = Some(Vec::new());
    let finish = || trace.borrow_mut().cursor.take().unwrap();
    let run = |layout| {
        start();
        let mut next = 0;
        let mut prover = pending.tape().rows(layout, &field, compact).unwrap();
        let mut direct = pending
            .tape()
            .committed(layout)
            .map(|row| field.gather(row, |id| field.project(&full[id])));
        let count = pending
            .checked_rows(
                &field,
                layout,
                |id, word| {
                    assert_eq!(id, next);
                    assert_eq!(word, full[id]);
                    next += 1;
                },
                &mut |row| {
                    assert_eq!(Some(row), prover.next());
                    assert_eq!(Some(row), direct.next());
                },
            )
            .unwrap();
        assert_eq!(next, full.len());
        assert_eq!(prover.next(), None);
        assert_eq!(direct.next(), None);

        // Consume the gate before publication or another exact step can
        // reuse its slots. Only misses may project a fresh integer.
        let mut active = None;
        let mut fields = String::new();
        let mut exact = Vec::new();
        let mut projected = std::mem::take(&mut trace.borrow_mut().projections).into_iter();
        assert_eq!(projected.len(), count);
        for event in finish() {
            match event {
                Access::Field { id, slot, miss } => {
                    if miss {
                        assert_eq!(projected.next(), Some(id));
                    }
                    write!(fields, " {}{id}@{slot}", if miss { 'm' } else { 'f' }).unwrap();
                }
                Access::Row(i) => {
                    assert_eq!(active.take(), Some(i));
                    write!(fields, " g{i}").unwrap();
                }
                _ => {
                    match event {
                        Access::Gate(i) => active = Some(i),
                        Access::Emit(..) => active = None,
                        _ => assert!(active.is_some()),
                    }
                    exact.push(event);
                }
            }
        }
        assert_eq!(projected.next(), None);
        (count, exact, fields)
    };
    let (a, checked, expanded) = run(Layout::Expanded);
    let (b, other, residual) = run(Layout::Residual);
    assert_eq!(checked, other);
    // A discarded output stream still checks every gate. Only a
    // subsequent visit of a validated boundary may omit tests.
    start();
    let boundary = pending.validate(None).unwrap();
    assert!(checked
        .iter()
        .filter(|e| !matches!(e, Access::Emit(..)))
        .copied()
        .eq(finish()));
    start();
    assert_eq!(boundary.materialize(), full);
    let mut logs = String::new();
    for (name, events) in [("checked", checked), ("lazy", finish())] {
        write!(logs, "|{name}").unwrap();
        for event in events {
            match event {
                Access::Gate(i) => write!(logs, " g{i}"),
                Access::Read(id) => write!(logs, " r{id}"),
                Access::Write(id) => write!(logs, " w{id}"),
                Access::Emit(id, pending) => write!(logs, " e{id}@{pending}"),
                _ => panic!("unexpected field access"),
            }
            .unwrap();
        }
    }
    write!(logs, "|expanded{expanded}|residual{residual}").unwrap();
    ([a, b], logs)
}

// Test-only normalization of the durable sentinel to the first address
// outside the scratch array. Compare eager and lazy declaration walks.
fn exact_case(out: &mut String, src: &str, data: &str, valid: bool, conflicts: &[(usize, usize)]) {
    exact_controls(out, src, data, valid, conflicts, &[]);
}

fn exact_controls(
    out: &mut String,
    src: &str,
    data: &str,
    valid: bool,
    conflicts: &[(usize, usize)],
    invalid: &[&str],
) {
    let plan = Plan::parse(src).unwrap();
    let mut retired = String::from("|retired");
    let tape = Tape::compile_with(&plan, |id, i| write!(retired, " q{id}@{i}").unwrap()).unwrap();
    products(&tape);
    let claim = field_witness(&tape);
    // A malformed token fails before either cursor starts. For a later
    // failure, try both layouts independently, even when one has no rows.
    if !valid {
        if let Ok(pending) = Tape::compile(&plan).unwrap().pending(data) {
            let field = Field::select(&[17; 32]).unwrap();
            for layout in [Layout::Expanded, Layout::Residual] {
                assert!(pending
                    .checked_rows(&field, layout, |_, _| {}, &mut |_| {})
                    .is_err());
            }
            assert!(pending.validate(None).is_err());
        }
    }
    let mut released = String::from("|released");
    let (mut slots, peak) = tape.exact_slots_with(|id, i| write!(released, " q{id}@{i}").unwrap());
    let exact = integer_witness(&plan, peak);
    for id in &mut slots {
        if *id == super::NONE {
            *id = peak as u16;
        }
    }
    let mut observed = Vec::new();
    let mut bytes = String::from("|bytes");
    let checked = tape.decode_and_visit(data, |i, word| {
        assert_eq!(i, observed.len());
        observed.push(word.to_vec());
        plan.emit_word(word, |block| {
            for b in block {
                write!(bytes, " {b}").unwrap();
            }
        });
    });
    assert_eq!(checked.is_ok(), valid);
    let mut words = String::from("$values");
    if valid {
        let boundary = Tape::compile(&plan).unwrap().decode_boundary(data).unwrap();
        assert_eq!(observed, boundary.materialize());
        assert_eq!(observed.len(), slots.len());
        let (tape, inputs) = boundary.into_tape(None);
        let limbs = plan.bits / 16;
        assert_eq!(data.split_whitespace().count(), tape.supplied() + 1);
        assert_eq!(inputs.len(), tape.slots() * limbs);
        let decimal = |word: &[u64]| {
            no_numbers::decimal_limbs(
                word.chunks(2)
                    .map(|pair| pair[0] as u32 | (pair.get(1).copied().unwrap_or(0) as u32) << 16)
                    .collect(),
            )
        };
        for word in &observed {
            write!(words, " {}", decimal(word)).unwrap();
        }
        words.push_str("|$values");
        for word in inputs.chunks_exact(limbs) {
            write!(words, " {}", decimal(word)).unwrap();
        }
        let ([expanded, residual], logs) = cursors(&plan, data, &observed, &inputs, &slots, peak);
        write!(words, "|{expanded} {residual} {}", tape.live_slots()).unwrap();
        for wire in &tape.wires {
            write!(words, " {}", wire.slot).unwrap();
        }
        words.push_str(&bytes);
        words.push_str("|offsets");
        let supplied = &inputs[..tape.supplied() * limbs];
        assert_eq!(tape.expand(supplied).unwrap(), observed);
        // Check shape before arithmetic can reject a changed value.
        let rejected = |a| super::Pending::new(Tape::compile(&plan).unwrap(), a).is_err();
        let mut long = supplied.to_vec();
        long.push(0);
        assert!(rejected(long));
        if let Some((_, short)) = supplied.split_last() {
            assert!(rejected(short.to_vec()));
            let mut high = supplied.to_vec();
            high[0] = super::RADIX;
            assert!(rejected(high));
        }
        for (i, word) in observed.iter().enumerate() {
            if tape.wires[i].input == super::NONE {
                words.push_str(" -");
                continue;
            }
            let kind = if plan.wires[i].is_some() {
                'k'
            } else if tape.generated(i) {
                'c'
            } else {
                'v'
            };
            write!(words, " {kind}{}", tape.limbs(i).start).unwrap();
            assert_eq!(tape.input(i, &inputs), word);
            if kind != 'c' {
                assert_eq!(tape.input(i, supplied), word);
            }
        }
        words.push_str(&logs);
        words.push_str(&released);
        words.push_str(&retired);
        assert_eq!(tape.compact(observed).unwrap(), inputs);
    }
    let mut emit = |kind: &str, bound: usize, slots: &[u16], witness: &str| {
        write!(out, "{kind} {bound}").unwrap();
        for id in slots {
            write!(out, " {id}").unwrap();
        }
        writeln!(out, "|{claim}|{witness}\n{data}\n{words}\n{src}").unwrap();
    };
    emit(
        if valid { "exact" } else { "invalid" },
        peak,
        &slots,
        &exact,
    );
    if !invalid.is_empty() {
        let mut larger = slots.clone();
        for slot in &mut larger {
            if *slot == peak as u16 {
                *slot += 1;
            }
        }
        emit("suboptimal_exact", peak + 1, &larger, &exact);
        for bad in invalid {
            emit("invalid_exact_witness", peak, &slots, bad);
        }
    }
    for &(a, b) in conflicts {
        assert_ne!(slots[a], slots[b]);
        let mut bad = slots.clone();
        bad[a] = slots[b];
        emit("reuse", peak, &bad, &exact);
    }
}

fn exact_cases(out: &mut String) {
    // Reconstruct a square, keep both occurrences, and reject overflow
    // and the old redundant spelling of the first destination.
    let square = "NO-NAT-1 16\nv\nv\nv\nmul 1 1 0\nmul 1 1 0\nadd 0 1 2\nlt 1 2\n";
    exact_case(out, square, "$boundary 255", true, &[(0, 2)]);
    exact_case(out, square, "$boundary 256", false, &[]);
    exact_case(out, square, "$boundary 65025 255", false, &[]);
    let prior = "NO-NAT-1 16\nv\nv\nlt 0 1\nmul 0 0 1\n";
    exact_case(out, prior, "$boundary 2 4", true, &[]);
    exact_case(out, prior, "$boundary 2", false, &[]);
    let self_read = "NO-NAT-1 16\nv\nmul 0 0 0\n";
    // Both zero and one satisfy the square, isolating the spelling
    // check from the arithmetic check.
    exact_case(out, self_read, "$boundary 0", true, &[]);
    exact_case(out, self_read, "$boundary 1", true, &[]);
    exact_case(out, self_read, "$boundary", false, &[]);
    for token in ["00", "01", "+1", "０"] {
        exact_case(out, self_read, &format!("$boundary {token}"), false, &[]);
    }

    // Each final block length follows ten complete blocks. A tautology
    // isolates parsing, and the byte stream includes every unused word.
    let plan = format!("NO-NAT-1 512\n{}eq 0 0\n", "v\n".repeat(14));
    let mut input = String::from("$boundary");
    let prefix = "12345678901234".repeat(10);
    for tail in 1..=14 {
        write!(input, " {prefix}{}", &"98765432109876"[..tail]).unwrap();
    }
    exact_case(out, &plan, &input, true, &[]);
    // Test overflow in the first block and after many successful blocks.
    for (bits, token) in [(16, "9".repeat(15)), (512, "9".repeat(155))] {
        let plan = format!("NO-NAT-1 {bits}\nv\neq 0 0\n");
        exact_case(out, &plan, &format!("$boundary {token}"), false, &[]);
    }

    // The high and low digits give opposite orders. Check strictness
    // on a tie without letting one gate mask a failure in another.
    for (op, [less, equal, greater]) in [
        ("lt", [true, false, false]),
        ("le", [true, true, false]),
        ("eq", [false, true, false]),
        ("ne", [true, false, true]),
    ] {
        let source = format!("NO-NAT-1 32\nv\nv\n{op} 0 1\n");
        exact_case(out, &source, "$boundary 65535 65536", less, &[]);
        exact_case(out, &source, "$boundary 65536 65536", equal, &[]);
        exact_case(out, &source, "$boundary 65536 65535", greater, &[]);
    }

    // The cuts are declared in reverse gate order, one before either
    // input. One cut and one supplied word are zero. The literals agree.
    let mixed = "NO-NAT-1 48\nv\nk 7\nv\nv\nv\nv\nk 7\n\
        mul 2 2 3\nmul 3 5 0\nadd 3 5 4\neq 6 1\n";
    exact_case(out, mixed, "$boundary 3 0", true, &[]);
    exact_case(out, mixed, "$boundary 3 0 0 9", false, &[]);

    // Carries in an odd number of limbs. The second add is a check of
    // the recovered result, so both arithmetic paths see the same words.
    let carry = "NO-NAT-1 48\nv\nv\nv\nadd 1 2 0\nadd 1 2 0\n";
    exact_case(out, carry, "$boundary 4294967295 1", true, &[]);

    // Write 2^512-1 as (2^256-1)(2^256+1). Squaring 2^256 leaves
    // every low limb zero but sets the first excluded coefficient.
    let mut high = vec![0; 9];
    high[8] = 1;
    let middle = no_numbers::decimal_limbs(high.clone());
    high[0] = 1;
    let before = no_numbers::decimal_limbs(vec![u32::MAX; 8]);
    let after = no_numbers::decimal_limbs(high);
    let all = no_numbers::decimal_limbs(vec![u32::MAX; 16]);
    let product = "NO-NAT-1 512\nv\nv\nv\nmul 1 2 0\nmul 1 2 0\n";
    exact_case(
        out,
        product,
        &format!("$boundary {before} {after}"),
        true,
        &[],
    );
    for x in [&middle, &all] {
        exact_case(out, product, &format!("$boundary {x} {x}"), false, &[]);
    }
    let sum = "NO-NAT-1 512\nv\nv\nv\nadd 1 2 0\n";
    exact_case(out, sum, &format!("$boundary {all} 0"), true, &[]);
    exact_case(out, sum, &format!("$boundary {all} 1"), false, &[]);

    // At maximum stride, 5 overwrites all 32 nonzero digits of 3
    // while 4 is still needed. Reject aliasing with that live neighbor
    // and a wrong final comparison after every word has been emitted.
    let reuse = "NO-NAT-1 512\nv\nv\nk 0\nv\nv\nv\nk 2\n\
        add 0 2 3\nmul 1 1 4\nlt 4 3\nadd 4 1 5\nlt 4 5\neq 5 6\n";
    exact_case(out, reuse, &format!("$boundary {all} 1"), true, &[(4, 5)]);
    exact_case(out, reuse, &format!("$boundary {all} 2"), false, &[]);

    // Squaring 1 retires it once. The next destination reuses its slot.
    // Then 3 and 2 die in the same row. Their return order determines
    // the next two placements, even though either order fits the peak.
    let endpoints = "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\nv\n\
        add 0 0 1\nmul 1 1 2\nadd 2 0 3\nadd 3 2 4\nmul 4 4 5\nadd 5 4 6\n";
    exact_case(out, endpoints, "$boundary 1", true, &[(1, 2), (3, 4)]);

    // 1 and 2 are never read by a later gate. Both wait for declaration 0.
    let blocked = "NO-NAT-1 16\nv\nv\nv\nv\nk 5\nk 2\nadd 3 4 1\nmul 5 3 2\nadd 3 5 0\n";
    exact_controls(
        out,
        blocked,
        "$boundary 7",
        true,
        &[(1, 2), (1, 0), (0, 3)],
        &["1 0 1 2", "2 0 1 1", "2 0 1 3", "2 0 1 4"],
    );
    // 1 was emitted and consumed by arithmetic, but the last comparison
    // still needs it. Reversing the comparison fails after every emission.
    let late = "NO-NAT-1 16\nv\nv\nv\nv\nadd 0 0 1\nadd 1 0 2\nadd 2 0 3\nlt 1 3\n";
    exact_controls(
        out,
        late,
        "$boundary 4",
        true,
        &[(1, 3), (1, 2)],
        &["3 1 2 3"],
    );
    exact_case(
        out,
        &late.replace("lt 1 3", "lt 3 1"),
        "$boundary 4",
        false,
        &[],
    );
    let scale = "NO-NAT-1 64\nv\nv\nk 2\nmul 0 2 1\n";
    exact_case(out, scale, "$boundary 9223372036854775807", true, &[]);
    exact_case(out, scale, "$boundary 9223372036854775808", false, &[]);
    exact_case(
        out,
        "NO-NAT-1 16\nk 9\nv\nadd 0 0 1\n",
        "$boundary",
        true,
        &[],
    );

    // Same computation and input in both orders. In the reverse order
    // every result waits behind the final definition for publication.
    for reverse in [false, true] {
        let mut chain = String::from("NO-NAT-1 16\nv\nk 1\n");
        chain.push_str(&"v\n".repeat(64));
        let mut order: Vec<_> = (2..66).collect();
        if reverse {
            order.reverse();
        }
        let mut src = 0;
        for i in order {
            writeln!(chain, "add 1 {src} {i}").unwrap();
            src = i;
        }
        exact_case(out, &chain, "$boundary 3", true, &[(34, 35)]);
    }

    // A final failure at the plan limit must discard the emitted prefix.
    let mut max = String::from("NO-NAT-1 16\nv\n");
    max.push_str(&"eq 0 0\n".repeat(16_383));
    max.push_str("lt 0 0\n");
    exact_case(out, &max, "$boundary 7", false, &[]);
}

// Check current reads, prior scratch and product notes of the forward pass.
// Both layouts must report the same sequence at original gate addresses.
fn sparse_case(
    out: &mut String,
    src: &str,
    current: &str,
    previous: impl FnOnce(&Field) -> String,
) {
    let p = Plan::parse(src).unwrap();
    let f = Field::select(&p.record(current).unwrap().root(&[73; 32])).unwrap();
    let previous = previous(&f);
    let checked = |s: &str| {
        Tape::compile(&p)
            .unwrap()
            .decode_boundary(s)
            .unwrap()
            .into_tape(None)
    };
    let (tape, new) = checked(current);
    let (_, old) = checked(&previous);
    let observe = |layout| {
        let mut c = Changes::new(old.clone());
        c.trace = Some(Default::default());
        assert!(c
            .rows(&tape, layout, &f, &new)
            .unwrap()
            .eq(tape.rows(layout, &f, &new).unwrap()));
        c
    };
    let a = observe(Layout::Residual);
    let b = observe(Layout::Expanded);
    assert_eq!(a.trace, b.trace);
    assert_eq!(a.notes(), b.notes());
    write!(out, "sparse {}", tape.live_slots()).unwrap();
    for w in &tape.wires {
        write!(out, " {}", w.slot).unwrap();
    }
    write!(
        out,
        "|{}\n{previous}\n{current}\n{}",
        field_witness(&tape),
        f.decimal_modulus()
    )
    .unwrap();
    let trace = a.trace.as_ref().unwrap();
    for &(gate, slot, value) in &trace.writes {
        write!(out, " {gate} {slot} {}", f.decimal(value)).unwrap();
    }
    out.push_str("\nnotes");
    for product in a.notes() {
        let [x, y] = product.scales;
        write!(
            out,
            " {} {} {} {}",
            product.index,
            f.decimal(x),
            f.decimal(y),
            f.decimal(product.offset)
        )
        .unwrap();
    }
    out.push_str("\nlive");
    for (gate, reads) in &trace.live {
        write!(out, " {gate}").unwrap();
        for &value in reads {
            write!(out, " {}", f.decimal(value)).unwrap();
        }
    }
    writeln!(out, "\n{src}").unwrap();
}

fn sparse_cases(out: &mut String) {
    // Products are evaluated at destinations 7, 3, 0, opposite compact
    // storage order. The leading comparison has no trace row. With
    // x=6 and y=17 the last product (3x+y)x stays at 210 despite a
    // changed square, so scratch writes should end at that square.
    let reversed = "NO-NAT-1 32\nv\nv\nv\nv\nv\nv\nv\nv\nv\nk 2\n\
        le 6 5\nadd 6 5 8\nmul 8 5 7\nmul 7 7 3\nmul 9 6 2\nadd 2 8 4\n\
        mul 4 6 0\nadd 0 3 1\neq 1 1\nmul 4 6 0\n";
    for old in ["9 7", "3 2", "8 8", "12 0", "17 6"] {
        sparse_case(out, reversed, "$boundary 9 7", |_| {
            format!("$boundary {old}")
        });
    }

    // (q-1)^2 and 1 differ exactly but agree in the field. The second
    // product tests the slope of an unchanged computed operand.
    let square = "NO-NAT-1 512\nv\nv\nv\nv\nv\nk 2\n\
        mul 1 1 4\nmul 4 5 3\nmul 3 2 0\n";
    for y in [2, 3] {
        sparse_case(out, square, "$boundary 1 3", |f| {
            let x = f.decimal(f.sub(ZERO, f.project(&[1])));
            format!("$boundary {x} {y}")
        });
    }

    // The third affine output reuses the first one's slot. The
    // final square must read the newer value twice. The current
    // input exceeds q and its square occupies both 256-bit blocks.
    let reuse = "NO-NAT-1 512\nk 1\nv\nv\nv\nv\nv\n\
        add 1 0 2\nadd 2 0 3\nadd 3 0 4\nmul 4 4 5\n";
    let wide = format!("$boundary 1{}", "0".repeat(77));
    exact_case(out, reuse, &wide, true, &[(2, 3), (4, 5)]);
    sparse_case(out, reuse, &wide, |_| "$boundary 3".into());

    // Equality first reads two distinct slots. There are no nonlinear
    // cuts, yet the live trace continues through both omitted additions.
    let affine = "NO-NAT-1 16\nv\nv\nv\nv\neq 0 1\nadd 0 1 2\nadd 2 1 3\neq 3 3\n";
    sparse_case(out, affine, "$boundary 5 5", |_| "$boundary 3 3".into());
}

#[test]
#[ignore = "requires lake build ForwardSweep CorrectionRepair ExactCursor RecordBytes in formal"]
fn check_physical_sweeps() {
    let mut input = String::new();
    // The comparison alone occupies no field slot. In the next graph,
    // 0 and 2 never share a row but their closed live intervals overlap.
    cases(&mut input, "NO-NAT-1 16\nv\nv\nlt 0 1\n", &[], &[]);
    cases(
        &mut input,
        "NO-NAT-1 16\nv\nv\nv\nv\nadd 0 0 1\neq 2 2\nmul 0 3 3\n",
        &[(0, 2), (0, 1), (0, 3)],
        &[],
    );
    // Comparison-only reads bracket the arithmetic uses of 0. The
    // repeated operand opens once. At the third ring row three new
    // wires arrive together while 3 still owns its slot.
    let mixed = "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\nv\n\
        lt 0 1\nadd 0 0 2\nmul 0 2 3\nadd 4 5 6\neq 3 6\nne 3 0\n";
    cases(&mut input, mixed, &[(0, 2), (3, 4), (4, 6)], &[]);
    exact_case(
        &mut input,
        mixed,
        "$boundary 1 2 0 2",
        true,
        &[(2, 3), (3, 6)],
    );
    // Each ring row touches just one distinct wire. At gate 4 all four
    // intervals overlap. Gate 5 is a comparison inside all four intervals.
    cases(
        &mut input,
        "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\neq 0 0\neq 1 1\neq 2 2\nlt 4 5\n\
         mul 3 3 3\nlt 4 5\neq 3 3\neq 2 2\neq 1 1\neq 0 0\neq 4 4\n",
        &[(0, 3), (1, 2)],
        &["4 0 1 2 2", "4 0 1 2 4", "4 0 1 2 9", "5 0 1 2 3"],
    );
    // A long chain consists solely of omitted definitions. Each output
    // is born on its predecessor's last read. They need distinct slots.
    let mut chain = String::from("NO-NAT-1 16\nv\n");
    for i in 1..65 {
        writeln!(chain, "v\nadd {0} {0} {i}", i - 1).unwrap();
    }
    cases(&mut input, &chain, &[(31, 32)], &[]);
    exact_case(&mut input, &chain, "$boundary 0", true, &[(31, 32)]);
    for stride in [1, 3, 5, 7] {
        for offset in 0..8 {
            let [x, k, s, p, t, m, u, z] = std::array::from_fn(|i| (stride * i + offset) % 8);
            let slots: String = (0..8)
                .map(|i| if i == k { "k 5\n" } else { "v\n" })
                .collect();
            let graph = format!(
                "NO-NAT-1 16\n{slots}lt {x} {z}\nadd {x} {x} {s}\nmul {k} {s} {p}\n\
                 mul {x} {p} {t}\nmul {t} {t} {m}\nadd {m} {s} {u}\nmul {u} {m} {z}\neq {z} {z}\n"
            );
            cases(&mut input, &graph, &[(x, t), (s, m), (u, z)], &[]);
            let mut values = [0; 8];
            for (i, n) in [(x, 1), (z, 10200)] {
                values[i] = n;
            }
            let mut data = String::from("$boundary");
            for v in values.into_iter().filter(|v| *v != 0) {
                write!(data, " {v}").unwrap();
            }
            exact_case(&mut input, &graph, &data, true, &[(t, m)]);
        }
    }

    exact_cases(&mut input);
    sparse_cases(&mut input);
    let mut checker = Command::new("lake")
        .current_dir("../formal")
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "SlotCases.lean",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    checker
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    assert!(checker.wait().unwrap().success());
}

#[cfg(feature = "bench")]
#[path = "../../bench/destinations.rs"]
mod destinations;

#[cfg(feature = "bench")]
#[test]
#[ignore = "isolated destination-order experiment with generated signed plans"]
fn destination_cost() -> Result<(), String> {
    let dir = std::env::var_os("NO_DESTINATIONS").expect("set NO_DESTINATIONS");
    destinations::run(std::path::Path::new(&dir))
}
