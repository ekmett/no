//! Exercise sparse signed axes at the zero-screening boundary. The
//! physical order differs from request order. Keep successful axes
//! only on publication, since partial edits are private on failure.
use super::*;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

// D=X²-1, D*Z=X+H, T*W=V, T ≠ pin. At a zero of D the right side
// decides whether the product conflicts or leaves Z undetermined.
fn observe(batch: &mut String, spans: &[[i32; 2]], h: i32, pin: i32) {
    let mut p = Pool::new();
    let mut s = State {
        heap: vec![Term::Free; 11],
        ..State::default()
    };
    for (i, value) in [(5, 1), (6, h), (8, pin)] {
        s.heap[i] = Term::Num(p.integer(&value.to_string()));
    }
    let equations = [
        (Op::Mul, [0, 0, 1]),
        (Op::Sub, [1, 5, 2]),
        (Op::Mul, [2, 3, 4]),
        (Op::Add, [0, 6, 4]),
        (Op::Mul, [7, 9, 10]),
    ]
    .map(|(op, ports)| {
        let symbol = match op {
            Op::Mul => "int_mul",
            Op::Sub => "sub",
            Op::Add => "int_add",
        };
        let rhs = s.push(Term::Call(symbol.into(), ports[..2].to_vec()));
        let goal = s.push(Term::Define(ports[2], rhs));
        s.delayed.push(Goal::Run(goal));
        Equation {
            op,
            ports,
            sort: Sort::Int,
        }
    });
    let guard = s.push(Term::Call("int_ne".into(), vec![7, 8]));
    s.delayed.push(Goal::Run(guard));
    let projection = affine::Projection::default();
    let limit = Domain::limb_limit(
        &p,
        s.heap.iter().filter_map(|t| match *t {
            Term::Num(x) => Some(x),
            _ => None,
        }),
        std::iter::empty(),
    );
    let input = Original {
        s: &s,
        projection: &projection,
        equations: &equations,
        limit,
    };
    let mut src = Sources {
        pivots: vec![0, 7],
        cells: vec![None; s.heap.len()],
    };
    src.cells[2] = Some(origins::Binding::Local(
        Owner::Axis(0),
        Form::direct(Coeff([p.integer("-1"), zero(), one()])),
    ));

    let mut trial = |credit: usize| {
        let mut axis = |root, spans: &[[i32; 2]]| {
            let values = spans
                .iter()
                .map(|[a, b]| (p.integer(&a.to_string()), p.integer(&b.to_string())))
                .collect();
            Axis {
                root,
                runs: RankedRuns::union(&mut p, values, false).unwrap(),
            }
        };
        let mut axes = [axis(7, &[[0, 2]]), axis(0, spans)];
        let mut req = Requests::default();
        req.zero(7, 0);
        let minus = p.integer("-1");
        req.zero(0, axes[1].runs.rank(&mut p, minus).unwrap());
        // The waiting quadratic repeats the first pole and can
        // nominate a second one before any original rank is removed.
        req.dormant.insert(2);
        let mut left = credit;
        let decision = req.screen(input, &mut p, &mut axes, &src, &mut left);
        let status = match decision {
            None if left == 0 => "exhausted",
            None => "unknown",
            Some(Support::Empty) => "empty",
            Some(Support::Finite(())) => "changed",
        };
        let mut report = vec![];
        if status == "changed" {
            for a in &axes {
                let mut row = vec![a.root.to_string()];
                for j in 0..a.runs.len() {
                    let x = a.runs.select(&mut p, j);
                    row.push(p.show(x));
                }
                report.push(format!("[{}]", row.join(",")));
            }
        }
        (
            left,
            format!(
                r#"{{"credit":{credit},"left":{left},"status":"{status}","axes":[{}]}}"#,
                report.join(",")
            ),
        )
    };
    let spent = crate::DEFAULT_STEPS - trial(crate::DEFAULT_STEPS).0;
    let observations = [0, spent - 1, spent, spent + 1, spent + 7].map(|n| trial(n).1);
    let size = s.heap.len();
    let delayed = s.delayed.len();
    writeln!(batch, r#"{{"size":{size},"limit":{limit},"delayed":{delayed},"spans":{spans:?},"h":{h},"pin":{pin},"trials":[{}]}}"#, observations.join(",")).unwrap();
}

#[test]
#[ignore = "compare original zero-rank decisions, charges and surviving order with Lean"]
fn retry_ranks() {
    let mut batch = String::new();
    for spans in [
        &[[-1, -1]][..],
        &[[-1, -1], [1, 1]],
        &[[-4, -1], [1, 3]],
        &[[-4, 2]],
    ] {
        for h in [-1, 0, 1] {
            for pin in [0, 3] {
                observe(&mut batch, spans, h, pin);
            }
        }
    }
    let mut lean = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            "RetryReplayCases.lean",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    lean.stdin
        .take()
        .unwrap()
        .write_all(batch.as_bytes())
        .unwrap();
    assert!(lean.wait().unwrap().success());
}
