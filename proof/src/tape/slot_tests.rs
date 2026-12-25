//! Test-only bridge to the independent physical storage model. No schedule
//! is added to the proof format. Lean recomputes when a slot can be freed.
use super::{Plan, Tape};
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

fn cases(out: &mut String, src: &str, conflicts: &[(usize, usize)]) {
    let plan = Plan::parse(src).unwrap();
    let tape = Tape::compile(&plan).unwrap();
    let mut colors: Vec<_> = tape.wires.iter().map(|w| w.slot).collect();
    let mut emit = |verdict: &str, slots: &[u16]| {
        write!(out, "{verdict} {}", tape.live_slots()).unwrap();
        for slot in slots {
            write!(out, " {slot}").unwrap();
        }
        for (i, wire) in tape.wires.iter().enumerate() {
            write!(out, "{}{}", if i == 0 { '\n' } else { ' ' }, wire.first).unwrap();
        }
        writeln!(out, "\n{src}").unwrap();
    };
    emit("accept", &colors);
    for &(a, b) in conflicts {
        let old = colors[a];
        assert_ne!(old, colors[b]);
        colors[a] = colors[b];
        emit("reject", &colors);
        colors[a] = old;
    }
    if let Some(slot) = colors.iter_mut().find(|x| **x != super::NONE) {
        *slot = tape.live_slots() as u16;
        emit("reject", &colors);
    }
}

// Test-only normalization of the durable sentinel to the first address
// outside the scratch array. Compare eager and lazy declaration walks.
fn exact_case(out: &mut String, src: &str, data: &str, valid: bool, conflicts: &[(usize, usize)]) {
    let plan = Plan::parse(src).unwrap();
    let tape = Tape::compile(&plan).unwrap();
    let (mut slots, peak) = tape.exact_slots();
    for id in &mut slots {
        if *id == super::NONE {
            *id = peak as u16;
        }
    }
    let mut observed = Vec::new();
    let checked = tape.decode_and_visit(data, |i, word| {
        assert_eq!(i, observed.len());
        observed.push(word.to_vec());
    });
    assert_eq!(checked.is_ok(), valid);
    let mut words = String::from("$values");
    if valid {
        let boundary = Tape::compile(&plan).unwrap().decode_boundary(data).unwrap();
        assert_eq!(observed, boundary.materialize());
        assert_eq!(observed.len(), slots.len());
        for word in &observed {
            assert!(word.len() <= 4);
            let x = word.iter().rev().fold(0u64, |x, limb| (x << 16) + limb);
            write!(words, " {x}").unwrap();
        }
    }
    let mut emit = |kind: &str, slots: &[u16]| {
        write!(out, "{kind} {peak}").unwrap();
        for id in slots {
            write!(out, " {id}").unwrap();
        }
        writeln!(out, "\n{data}\n{words}\n{src}").unwrap();
    };
    emit(if valid { "exact" } else { "invalid" }, &slots);
    for &(a, b) in conflicts {
        assert_ne!(slots[a], slots[b]);
        let mut bad = slots.clone();
        bad[a] = slots[b];
        emit("reuse", &bad);
    }
}

fn exact_cases(out: &mut String) {
    // 1 and 2 are never read by a later gate. Both wait for declaration 0.
    let blocked = "NO-NAT-1 16\nv\nv\nv\nv\nk 5\nk 2\nadd 3 4 1\nmul 5 3 2\nadd 3 5 0\n";
    exact_case(out, blocked, "$boundary 7", true, &[(1, 2), (1, 0), (0, 3)]);
    // 1 was emitted and consumed by arithmetic, but the last comparison
    // still needs it. Reversing the comparison fails after every emission.
    let late = "NO-NAT-1 16\nv\nv\nv\nv\nadd 0 0 1\nadd 1 0 2\nadd 2 0 3\nlt 1 3\n";
    exact_case(out, late, "$boundary 4", true, &[(1, 3), (1, 2)]);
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

    // Each adjacent pair of definitions overlaps but the chain can
    // overwrite the same two slots repeatedly without losing any word.
    let mut chain = String::from("NO-NAT-1 16\nv\nk 1\n");
    let mut src = 0;
    for i in 2..66 {
        writeln!(chain, "v\nadd 1 {src} {i}").unwrap();
        src = i;
    }
    exact_case(out, &chain, "$boundary 3", true, &[(34, 35)]);

    // A final failure at the plan limit must discard the emitted prefix.
    let mut max = String::from("NO-NAT-1 16\nv\n");
    max.push_str(&"eq 0 0\n".repeat(16_383));
    max.push_str("lt 0 0\n");
    exact_case(out, &max, "$boundary 7", false, &[]);
}

#[test]
#[ignore = "requires lake build ExactSweep in formal"]
fn check_physical_sweeps() {
    let mut input = String::new();
    // The comparison alone occupies no field slot. In the next graph,
    // 0 and 2 never share a row but their closed live intervals overlap.
    cases(&mut input, "NO-NAT-1 16\nv\nv\nlt 0 1\n", &[]);
    cases(
        &mut input,
        "NO-NAT-1 16\nv\nv\nv\nv\nadd 0 0 1\neq 2 2\nmul 0 3 3\n",
        &[(0, 2), (0, 1), (0, 3)],
    );
    // A long chain consists solely of omitted definitions. Each output
    // is born on its predecessor's last read. They need distinct slots.
    let mut chain = String::from("NO-NAT-1 16\nv\n");
    for i in 1..65 {
        writeln!(chain, "v\nadd {0} {0} {i}", i - 1).unwrap();
    }
    cases(&mut input, &chain, &[(31, 32)]);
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
            cases(&mut input, &graph, &[(x, t), (s, m), (u, z)]);
            let mut values = [0; 8];
            for (i, n) in [(x, 1), (t, 10), (m, 100), (z, 10200)] {
                values[i] = n;
            }
            let mut data = String::from("$boundary");
            for v in values.into_iter().filter(|v| *v != 0) {
                write!(data, " {v}").unwrap();
            }
            exact_case(&mut input, &graph, &data, true, &[]);
        }
    }

    exact_cases(&mut input);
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
