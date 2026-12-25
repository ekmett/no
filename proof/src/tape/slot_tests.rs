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

#[test]
#[ignore = "requires lake build SlotSweep in formal"]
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
        }
    }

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
