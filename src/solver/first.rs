//! Compare the existing checked answer draw with membership probes.
//! This control changes the permutation's input, hence seed identities
//! need not agree between methods. Every probe uses the original goals.
use super::*;
use std::{cell::Cell, time::Instant};

#[derive(Clone, Copy, Default)]
struct Validation {
    proofs: usize,
    ns: u128,
}

thread_local! {
    static METER: Cell<Option<Validation>> = const { Cell::new(None) };
}

pub(crate) struct Clock(Instant);

pub(crate) fn validation() -> Option<Clock> {
    METER.get().map(|_| Clock(Instant::now()))
}

impl Drop for Clock {
    fn drop(&mut self) {
        let ns = self.0.elapsed().as_nanos();
        let mut v = METER.get().unwrap();
        v.ns += ns;
        v.proofs += 1;
        METER.set(Some(v));
    }
}

const LATE: &str = "p : nat -> type\n\
    a : pi (0 x : nat) (0 h : nat). lt x 3 -> lt h 8 -> lt 48 (mul h h) -> p x\n\
    %query p _";

const HOLES: &str = "p : nat -> type\n\
    c : pi (0 x : nat) (0 h : nat). lt x 24 -> lt h 48 ->
      lt (mul x x) 1 -> p x\n\
    %query p _";

const OVERLAPPING: &str = "p : nat -> type\n\
    a : pi (0 x : nat) (0 h : nat). lt x 8 -> lt h 16 -> p x\n\
    b : pi (0 x : nat) (0 h : nat). lt x 12 -> lt h 24 -> p x\n\
    %query p _";

const SPARSE: &str = "p : int -> int -> type = x y =>
      not (ne y (sub 1000003 x)) & lt -2000007 (int_mul x y) &
      lt (int_mul y x) 2000007 & ne y 0 & ne x 1 & ne x 1\n\
    %query p _ _";

const NO_HIT: &str = "p : nat -> type = x => lt x 512 & ne x x\n%query p _";

fn aliases(n: usize) -> String {
    let mut binders = String::from("(0 x : int) (0 y : int) (0 h0 : int)");
    let mut goals = String::from(
        "lt -1 x -> lt x 12 -> lt -1 h0 -> lt h0 16 ->
        not (ne (int_add x y) 3) -> ",
    );
    for i in 1..=n {
        binders += &format!(" (0 h{i} : int)");
        let f = if i % 2 == 0 {
            format!("int_add h{} 3", i - 1)
        } else {
            format!("sub 5 h{}", i - 1)
        };
        goals += &format!("not (ne ({f}) h{i}) -> ");
    }
    format!("p : int -> type\nc : pi {binders}. {goals} lt 195 (int_mul h0 h0) -> p x\n%query p _")
}

#[test]
fn pauses_before_first_success() {
    let (mut k, program) = parse(LATE);
    let mut plan = Plan::new(&program, &mut k, Cover::Factored).unwrap();
    let mut draws = Draws::new(plan.public.size);
    let mut pick = |_| 0;
    for i in 1..=7 {
        assert!(matches!(
            draws.next(&mut plan, &mut k, &mut pick, 1),
            Ok(Progress::Yield)
        ));
        let held = draws.pending.unwrap();
        assert_eq!(
            (draws.stats.ranks, held.rank, held.branch, held.row),
            (1, 0, 0, i)
        );
    }
    assert!(matches!(draws.next(&mut plan,&mut k,&mut pick,1),Ok(Progress::Found(s)) if s=="p 0"));
    assert_eq!((draws.stats.ranks, draws.stats.rows), (1, 8));
}

#[test]
fn private_coordinates() {
    for (text, keys) in [
        (MANY, 32),
        (LATE, 3),
        (HOLES, 1),
        (OVERLAPPING, 12),
        (SPARSE, 6),
        (NO_HIT, 0),
        (aliases(12).as_str(), 12),
    ] {
        let (mut k, mut prog) = parse(text);
        prog.queries[0].all = true;
        let mut expected = census(&prog, &mut k, 19);
        expected.sort();
        assert_eq!(expected.len(), keys, "{text}");
        let plan =
            Plan::new(&prog, &mut k, Cover::Factored).unwrap_or_else(|e| panic!("{e} {text}"));
        if text == SPARSE {
            assert_eq!(plan.public.size, 6);
        }
        if text == aliases(12) {
            assert_eq!(plan.branches[0].copies.len(), 13);
            assert_eq!(plan.branches[0].hidden.size, 16);
        }
        let mut stream = None;
        for fuel in [1, 3, usize::MAX] {
            let (mut answer, _) = run(&prog, &mut k, decoder::indices(19), fuel, Cover::Factored);
            assert_eq!(stream.get_or_insert_with(|| answer.clone()), &answer);
            answer.sort();
            assert_eq!(answer, expected);
        }
    }
}

const APART: &str = "p : int -> type\n\
    a : pi (0 h : nat). lt h 16 -> p (-5)\n\
    b : pi (0 h : nat). lt h 24 -> p 100000000000000000000000000000000000000000000000000000\n\
    %query p _";

#[derive(Default)]
struct Trial {
    total: u128,
    checks: Validation,
    attempts: Stats,
}

// Time the same parsed source, kernel setup and typed answer path as the
// command. Keep the individual LF timers out of the elapsed comparison.
fn trial(text: &str, seed: u64, lazy: bool, profile: bool) -> (Vec<String>, Trial) {
    if profile {
        METER.set(Some(Validation::default()));
    }
    let start = Instant::now();
    let (mut k, program) = parse(text);
    assert!(!program.queries[0].all);
    let (answers, attempts) = if lazy {
        run(&program, &mut k, decoder::indices(seed), 1, Cover::Factored)
    } else {
        (census(&program, &mut k, seed), Stats::default())
    };
    drop((program, k));
    let total = start.elapsed().as_nanos();
    let checks = METER.take().unwrap_or_default();
    (
        answers,
        Trial {
            total,
            checks,
            attempts,
        },
    )
}

#[test]
#[ignore = "first checked answer comparison"]
fn first_answer_cost() {
    let deep = aliases(12);
    println!("case,keys,cover,census_ns,probe_ns,probe_p90_ns,probes,rows,rows_p90,checked_census,checked_probe,census_lf_ns,probe_lf_ns,same_seed");
    for (name, text) in [
        ("many", MANY),
        ("late", LATE),
        ("overlap", OVERLAPPING),
        ("aliases", deep.as_str()),
        ("rectangle", PAIR),
        ("separated", APART),
        ("sparse", SPARSE),
        ("mixed", MIXED),
        ("rejection", HOLES),
        ("absent", NO_HIT),
    ] {
        let (mut k, mut program) = parse(text);
        program.queries[0].all = true;
        let mut reference = census(&program, &mut k, 0);
        reference.sort();
        let size = Plan::new(&program, &mut k, Cover::Factored)
            .unwrap()
            .public
            .size;
        let (mut all, _) = run(&program, &mut k, decoder::indices(0), 1, Cover::Factored);
        all.sort();
        assert_eq!(all, reference);
        let mut stats: [Vec<Trial>; 2] = Default::default();
        let mut same = 0;
        for seed in 0..31 {
            let mut result: [Vec<String>; 2] = Default::default();
            for lazy in [seed % 2 == 0, seed % 2 != 0] {
                let (ans, t) = trial(text, seed, lazy, false);
                assert_eq!(ans.len(), usize::from(!reference.is_empty()));
                assert!(ans.iter().all(|x| reference.contains(x)));
                let (check, profile) = trial(text, seed, lazy, true);
                assert_eq!(ans, check);
                if lazy {
                    assert_eq!(ans.len(), profile.checks.proofs);
                }
                let index = usize::from(lazy);
                result[index] = ans;
                stats[index].push(Trial {
                    checks: profile.checks,
                    ..t
                });
            }
            same += usize::from(result[0] == result[1]);
        }
        let at = |i: usize, k: usize, f: fn(&Trial) -> u128| {
            let mut a: Vec<_> = stats[i].iter().map(f).collect();
            a.sort_unstable();
            a[k]
        };
        println!(
            "{name},{},{size},{},{},{},{},{},{},{},{},{},{},{same}",
            reference.len(),
            at(0, 15, |s| s.total),
            at(1, 15, |s| s.total),
            at(1, 27, |s| s.total),
            at(1, 15, |s| s.attempts.ranks as u128),
            at(1, 15, |s| s.attempts.rows as u128),
            at(1, 27, |s| s.attempts.rows as u128),
            at(0, 15, |s| s.checks.proofs as u128),
            at(1, 15, |s| s.checks.proofs as u128),
            at(0, 15, |s| s.checks.ns),
            at(1, 15, |s| s.checks.ns)
        );
    }
}

const MIXED: &str = "p : nat -> type\n\
    a : p 0\n\
    b : p 0\n\
    c : pi (0 x : nat) (0 h : nat). lt x 4 -> lt h 4 -> ne (mul x x) 4 -> lt h x -> p x\n\
    %query p _";
const PAIR: &str = "p : int -> nat -> type = x y =>
      lt -3 x & lt x 2 & lt y 4 & ne y 1\n\
    %query p _ _";

// A single rectangle needs no rejections. Each goal contributes its
// complete restriction on just one free field. The private product
// is nonempty for every public rank. Check the chosen LF row as usual.
fn rectangle(plan: &Plan<'_>) -> bool {
    let [b] = &plan.branches[..] else {
        return false;
    };
    let s = &b.template;
    let Term::Call(_, args) = &s.heap[plan.query.root] else {
        return false;
    };
    if !b.copies.is_empty() || args.len() != plan.public.axes.len() {
        return false;
    };
    let mut vars = BTreeSet::new();
    for axis in plan.public.axes.iter().chain(&b.hidden.axes) {
        let [lane] = axis.lanes.as_slice() else {
            return false;
        };
        let id = s.get(axis.slot);
        if !lane.members.is_empty() || axis.width == 0 || !s.free(id) || !vars.insert(id) {
            return false;
        }
    }
    let input = |x| vars.contains(&s.get(x));
    let literal = |x| matches!(s.heap[s.get(x)], Term::Num(_));
    s.goals.iter().all(|&g| {
        let Goal::Run(i) = g else { return false };
        let Term::Call(op, xs) = &s.heap[s.get(i)] else {
            return false;
        };
        match (scalar_op(op), xs.as_slice()) {
            ("$integer", [x]) => input(*x) || literal(*x),
            (builtin::NATURAL, [x]) => {
                input(*x) || matches!(s.heap[s.get(*x)],Term::Num(n) if !plan.pool.negative(n))
            }
            ("<" | "<=" | "!=", [x, y]) => input(*x) && literal(*y) || literal(*x) && input(*y),
            (builtin::BETWEEN, [lo, hi, x]) => literal(*lo) && literal(*hi) && input(*x),
            _ => false,
        }
    })
}

#[test]
fn numerical_ranks_and_rejections() {
    // Every one of the 24 slot transcripts is checked, at four budgets.
    // The visible multiplicities are 2,1,0,3. Each live first key occurs 8 times.
    prefixes(
        &MIXED.replace("%query ", "%query all "),
        Cover::Factored,
        ["p 0", "p 1", "p 3"],
    );
    let mut changed = 0;
    let (mut k, p) = parse(MIXED);
    for seed in 0..31 {
        let census_rank = decoder::indices(seed)(3);
        let canonical = census(&p, &mut k, seed);
        assert_eq!(canonical, [format!("p {}", [0, 1, 3][census_rank])]);
        let mut pick = decoder::indices(seed);
        let mut candidates = vec![0, 1, 2, 3];
        let first = loop {
            let x = candidates.swap_remove(pick(candidates.len()));
            if x != 2 {
                break x;
            }
        };
        let (lazy, _) = run(&p, &mut k, decoder::indices(seed), 1, Cover::Factored);
        assert_eq!(lazy, [format!("p {first}")]);
        changed += usize::from(lazy != canonical);
    }
    assert!(changed > 0);
    // Recover every first rank of the rectangle, sparse product and
    // disjoint intervals through both implementations.
    for text in [PAIR, MANY, SPARSE, APART] {
        let (mut k, prog) = parse(text);
        let mut plan = Plan::new(&prog, &mut k, Cover::Factored).unwrap();
        assert_eq!(rectangle(&plan), text == MANY || text == PAIR);
        let n = plan.public.size;
        let mut seen = BTreeSet::new();
        for seed in 0..1024 {
            let slot = decoder::indices(seed)(n);
            if seen.insert(slot) {
                METER.set(Some(Validation::default()));
                let expected = census(&prog, &mut k, seed);
                let checks = METER.take().unwrap().proofs;
                let (answer, work) = run(&prog, &mut k, decoder::indices(seed), 1, Cover::Factored);
                assert_eq!(work.ranks, 1);
                assert_eq!(answer, expected);
                if rectangle(&plan) {
                    // PAIR's first half has a negative first coordinate.
                    // Only those keys need a second full LF replay.
                    let extra = text == PAIR && slot < n / 2;
                    assert_eq!(checks, 1 + usize::from(extra));
                    let mut cursor = Pending {
                        rank: slot,
                        branch: 0,
                        row: 0,
                    };
                    let mark = plan.pool.mark();
                    let one = plan.row(&mut k, &mut cursor).unwrap().unwrap();
                    plan.pool.rewind(mark);
                    assert_eq!(expected, [one]);
                    assert_eq!(work.rows, 1);
                }
            }
            if seen.len() == n {
                break;
            }
        }
        assert_eq!(seen.len(), n);
    }
}
