//! Compare actual matrix incidence, selected wire IDs and search
//! failures with the permutation semantics on small overlapping groups.
use super::*;
use crate::solver::Permutation;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

// Save link fields and sizes at column and row boundaries. In a completed
// backtrack even the inactive links must match the saved parent state.
type Events = Vec<[usize; 3]>;

#[derive(Default)]
pub(super) struct Trace {
    events: Events,
    saved: Vec<Vec<[usize; 3]>>,
}

pub(super) enum Event {
    Column(usize),
    Pick(usize),
    Close(usize),
    Restored(usize),
}

impl Matrix {
    pub(super) fn observe(&mut self, event: Event) {
        let Some(trace) = self.trace.as_mut() else {
            return;
        };
        let snapshot = self
            .columns
            .iter()
            .map(|c| [c.prev, c.next, c.size])
            .chain(self.nodes.iter().map(|n| [n.up, n.down, n.column]))
            .collect::<Vec<_>>();
        let row = |kind, i: usize| {
            let (wire, value) = self.rows[self.nodes[i].row].choice;
            [kind, wire, value]
        };
        match event {
            Event::Column(_) | Event::Pick(_) => trace.saved.push(snapshot),
            Event::Close(_) | Event::Restored(_) => {
                assert_eq!(trace.saved.pop().unwrap(), snapshot)
            }
        }
        trace.events.push(match event {
            Event::Column(c) => [0, c, 0],
            Event::Pick(i) => row(1, i),
            Event::Close(c) => [2, c, 0],
            Event::Restored(i) => row(3, i),
        });
    }
}

fn interruptions(c: &Constraints, cost: usize) -> Vec<Events> {
    let mut stops = Vec::new();
    for credit in 0..cost {
        let mut probe = Matrix::build(c, false, &mut Work(crate::DEFAULT_STEPS)).unwrap();
        probe.trace = Some(Trace::default());
        assert!(probe.search(&mut Work(credit)).is_none());
        let path = probe.trace.unwrap().events;
        if stops.last() != Some(&path) {
            stops.push(path);
        }
    }
    stops
}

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
        m.trace = Some(Trace::default());
        let before = work.0;
        let found = m.search(&mut work).unwrap();
        let trace = m.trace.unwrap();
        let events = trace.events;
        if found.is_none() {
            assert!(trace.saved.is_empty());
        }
        // Once built, projected and pure stores have the same columns.
        // Exercise every shorter search budget on one of the two.
        let stops = if mixed {
            Vec::new()
        } else {
            interruptions(&c, before - work.0)
        };
        let answer = match found {
            Some(pairs) => format!(
                "{:?}",
                pairs.into_iter().map(|(i, x)| [i, x]).collect::<Vec<_>>()
            ),
            None => "null".to_owned(),
        };
        writeln!(
            batch,
            r#"{{"groups":{groups:?},"width":{width},"rows":{rows:?},"answer":{answer},"events":{events:?},"stops":{stops:?}}}"#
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
    // Choosing 1 for the first wire forces the second and third
    // equal, failing only when their common group is considered.
    // A sibling can still succeed by assigning 2 to the first wire.
    observe(
        &mut batch,
        &[
            [vec![2, 4], vec![1]],
            [vec![1, 3, 4], vec![]],
            [vec![1, 5], vec![3]],
            [vec![2, 3, 6], vec![]],
        ],
    );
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
