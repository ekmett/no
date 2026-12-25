//! Recover a product mask by testing each output bit through the
//! actual signed forest, candidate grouping and root meet.
use super::*;
use crate::scalar::Sort;
use std::process::Command;

#[test]
#[ignore = "compare directed product masks with Lean on original signed ports"]
fn directed_masks() {
    let output = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            "DirectedMaskCases.lean",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let cases = String::from_utf8(output.stdout).unwrap();
    assert!(!cases.is_empty());
    for line in cases.lines() {
        let [k, f, c, g, d, mask]: [&str; 6] = line
            .split_whitespace()
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let mut p = Pool::new();
        let mut s = State::default();
        let [x, a, b, y, z, t] = std::array::from_fn(|_| s.push(Term::Free));
        let [k, c, d] = [k, c, d].map(|n| s.push(Term::Num(p.integer(n))));
        let op = |flag: &str| {
            if flag.parse().unwrap() {
                Op::Sub
            } else {
                Op::Add
            }
        };
        let eq = |op, ports| Equation {
            op,
            ports,
            sort: Sort::Int,
        };
        // A = C ± X, B = k*A, Y = D ± B, Z = X*Y. The last relation
        // registers Z so it can be compared at its output root.
        for scale in [[k, a, b], [a, k, b]] {
            for product in [[x, y, z], [y, x, z]] {
                let equations = [
                    eq(op(f), [c, x, a]),
                    eq(Op::Mul, scale),
                    eq(op(g), [d, b, y]),
                    eq(Op::Mul, product),
                    eq(Op::Sub, [c, z, t]),
                ];
                let bounds = Default::default();
                let q = Projection::collect(&s, &mut p, &bounds, &equations).unwrap();
                let view = q.residue_view(&p, z).unwrap();
                let mut shape = Shape::default();
                for e in &equations {
                    if e.op == Op::Mul {
                        shape.note(&s, e.ports);
                    }
                }
                let mut found = 0;
                for i in 0..u64::BITS {
                    let mut table = Products::start(Some(&shape));
                    table.meet(view, 1 << i).unwrap();
                    match q.forced_product(&s, &mut p, &bounds, &equations, Some(table)) {
                        Err(()) => (),
                        Ok(None) => found |= 1u64 << i,
                        Ok(Some(_)) => panic!("unbounded factors forced a value"),
                    }
                }
                assert_eq!(
                    found,
                    mask.parse::<u64>().unwrap(),
                    "{line}, {scale:?} {product:?}"
                );
            }
        }
    }
}
