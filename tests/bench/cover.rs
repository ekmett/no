//! Compare actual matrix incidence, selected wire IDs and search
//! failures with the permutation semantics on small overlapping groups.
use super::*;
use crate::solver::{Permutation, Pool, Word};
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

fn interruptions(build: impl Fn(&mut Work) -> Matrix, cost: usize) -> Vec<Events> {
    let mut stops = Vec::new();
    for credit in 0..cost {
        let mut probe = build(&mut Work(crate::DEFAULT_STEPS));
        probe.trace = Some(Trace::default());
        assert!(probe.search(&mut Work(credit)).is_none());
        let path = probe.trace.unwrap().events;
        if stops.last() != Some(&path) {
            stops.push(path);
        }
    }
    stops
}

type Group = [Vec<usize>; 2];

fn observe(batch: &mut String, groups: &[Group]) {
    compare(batch, groups, &[], &[]);
}

fn compare(batch: &mut String, groups: &[Group], sides: &[Group], holes: &[[usize; 2]]) {
    for unrelated in [false, true] {
        let mixed = unrelated || !sides.is_empty();
        let mut c = Constraints::default();
        if unrelated {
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
        let pool = Pool::new();
        for domain in c.bounds.values_mut() {
            domain.lower(&pool, Word::small(1));
            domain.upper(&pool, Word::small(64));
        }
        for &[wire, date] in holes {
            c.bounds
                .get_mut(&wire)
                .unwrap()
                .exclude(&[Word::small(date)]);
        }
        let build = |work: &mut Work| {
            if sides.is_empty() {
                return Matrix::build(&c, mixed, work).unwrap();
            }
            let resources = sides
                .iter()
                .map(|[free, pins]| Resource {
                    free: free.clone(),
                    occupied: pins
                        .iter()
                        .filter(|d| (1..=64).contains(*d))
                        .fold(0, |bits, &d| bits | (1 << (d - 1))),
                })
                .collect();
            Matrix::with_resources(&c, mixed, resources, work).unwrap()
        };
        let mut work = Work(crate::DEFAULT_STEPS);
        let mut m = build(&mut work);
        // Only primary headers occur on the pivot ring, in any tie order.
        let mut primary = 0;
        let mut prev = 0;
        loop {
            let i = m.columns[prev].next;
            assert_eq!(m.columns[i].prev, prev);
            if i == 0 {
                break;
            }
            primary += 1;
            assert!(primary < m.columns.len());
            prev = i;
        }
        for (j, c) in m.columns.iter().enumerate().skip(primary + 1) {
            assert_eq!((c.prev, c.next), (j, j));
        }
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
        // The unrelated bounds cannot change any column. Exercise
        // every shorter budget once for each distinct matrix.
        let stops = if unrelated {
            Vec::new()
        } else {
            interruptions(build, before - work.0)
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
            r#"{{"groups":{groups:?},"sides":{sides:?},"holes":{holes:?},"primary":{primary},"width":{width},"rows":{rows:?},"answer":{answer},"events":{events:?},"stops":{stops:?}}}"#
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
    // 8 and 15 must agree through wire 2. Only the resource makes
    // the two permutations incompatible, including at the high bit.
    for pins in [vec![], (2..64).collect()] {
        compare(
            &mut batch,
            &[[vec![8, 2], pins.clone()], [vec![2, 15], pins]],
            &[[vec![8, 15], vec![]]],
            &[],
        );
    }
    // Two users, three possible dates. One optional column stays unused.
    // The later resource can remove a date from an earlier one. Exercise
    // repeated resources, exterior pins and non-contiguous unary masks.
    let games = [[vec![8, 2, 15], vec![]], [vec![15, 4, 6], vec![]]];
    let side = [vec![8, 4], vec![]];
    compare(&mut batch, &games, std::slice::from_ref(&side), &[]);
    compare(
        &mut batch,
        &games,
        &[
            side.clone(),
            side,
            [vec![2, 6], vec![0, 3, 65]],
            [vec![8], vec![1]],
        ],
        &[[2, 2]],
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
