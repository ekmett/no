//! Compare actual matrix incidence, selected wire IDs and search
//! failures with the permutation semantics on small overlapping groups.
use super::*;
use crate::solver::Permutation;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

fn observe(batch: &mut String, groups: &[[Vec<usize>; 2]]) {
    for mixed in [false, true] {
        let mut c = Constraints::default();
        if mixed {
            // Neither unrelated bound owns a wire column.
            c.bounds.entry(0).or_default();
            c.bounds.entry(11).or_default();
        }
        for (goal, [free, used]) in groups.iter().enumerate() {
            for &i in free {
                c.bounds.entry(i).or_default();
            }
            c.groups.push(Permutation {
                goal,
                size: free.len() + used.len(),
                free: free.clone(),
                used: used.clone(),
            });
        }
        let mut work = Work(crate::DEFAULT_STEPS);
        let mut m = Matrix::build(&c, mixed, &mut work).unwrap();
        let width = m.columns.len() - 1;
        let rows: Vec<_> = m
            .rows
            .iter()
            .map(|r| {
                let mut cols = vec![r.choice.0, r.choice.1];
                cols.extend(m.nodes[r.nodes.clone()].iter().map(|n| n.column));
                cols
            })
            .collect();
        let answer = match m.search(&mut work).unwrap() {
            Some(pairs) => format!(
                "{:?}",
                pairs.into_iter().map(|(i, x)| [i, x]).collect::<Vec<_>>()
            ),
            None => "null".to_owned(),
        };
        writeln!(
            batch,
            r#"{{"groups":{groups:?},"width":{width},"rows":{rows:?},"answer":{answer}}}"#
        )
        .unwrap();
    }
}

#[test]
#[ignore = "compare permutation columns and assignments with Lean"]
fn layouts() {
    let mut batch = String::new();
    for x in 1..=3 {
        for y in 1..=3 {
            for z in 1..=3 {
                observe(
                    &mut batch,
                    &[
                        [vec![8, 2], vec![x]],
                        [vec![2, 15], vec![y]],
                        [vec![15, 8], vec![z]],
                    ],
                );
            }
        }
    }
    // Repeated groups, a high bit after 62 holes, and a shared wire
    // with an empty intersection between groups of different sizes.
    let high = [vec![8, 2], (2..64).collect()];
    observe(&mut batch, &[high.clone(), high]);
    observe(
        &mut batch,
        &[[vec![8, 2], vec![1, 2]], [vec![2, 15], vec![]]],
    );
    let mut lean = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            "PermutationCoverCases.lean",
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
