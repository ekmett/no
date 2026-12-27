//! Trace actual LF ticks inside the isolated answer trial. Compare call
//! sites in order without assigning a cost to any syntax constructor.
use super::{Kernel, Node};
use crate::frontend::Query;
use crate::lf_parse::{measured_answer, read_answer_with_budget, Parser};
use std::panic::Location;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    Parse,
    ClaimElab,
    ClaimCheck,
    Inputs,
    Match,
    ProofElab,
    ProofCheck,
    Trailing,
    Key,
}
use Phase::*;

type Site = &'static Location<'static>;
#[derive(Clone, Default)]
pub(super) struct Trace {
    phases: Vec<(Phase, Vec<Site>)>,
    allowance: usize,
    input: Option<usize>,
    visits: Vec<usize>,
    key: Vec<String>,
}

impl Kernel {
    pub(crate) fn answer_input(&mut self, slot: usize) {
        if let Some(trace) = &mut self.answer_trace {
            assert_eq!(trace.phases.last().unwrap().0, Inputs);
            trace.input = Some(slot);
        }
    }

    pub(crate) fn answer_phase(&mut self, phase: Phase) {
        if let Some(trace) = &mut self.answer_trace {
            if phase == Parse {
                trace.allowance = self.fuel;
            }
            assert_eq!(trace.left(), self.fuel);
            trace.phases.push((phase, Vec::new()));
        }
    }
}

impl Trace {
    pub(super) fn tick(&mut self, site: Site) {
        let (phase, sites) = self.phases.last_mut().unwrap();
        if *phase == Inputs {
            self.visits.push(self.input.unwrap());
        }
        sites.push(site);
    }

    fn left(&self) -> usize {
        self.allowance
            - self
                .phases
                .iter()
                .map(|(_, sites)| sites.len())
                .sum::<usize>()
    }

    fn embeds(&self, other: &Self) {
        assert_eq!(self.phases.len(), other.phases.len());
        for ((p, small), (q, large)) in self.phases.iter().zip(&other.phases) {
            assert_eq!(p, q);
            // expr charges each expression, independent of its numeral.
            if *p == Parse {
                assert!(!small.is_empty() && small == large);
            }
            let mut available = large.iter();
            for site in small {
                assert!(available.any(|x| x == site), "lost {site} in {p:?}");
            }
        }
    }
}

fn query(text: &str) -> (Kernel, Query) {
    let mut k = Kernel::new(1_000_000);
    let mut p = Parser::new(text).unwrap();
    p.run(&mut k, false).unwrap();
    let mut program = p.into_program().0;
    let q = program.queries.pop().unwrap();
    (k, q)
}

fn prepare(text: &str) -> (Kernel, Query) {
    let (k, q) = query(text);
    assert!(q.setup.is_empty() && q.inputs().is_empty());
    (k, q)
}

fn replay(state: &mut (Kernel, Query), cert: &str) -> (Trace, Result<(), String>) {
    trial(state, cert, None)
}

fn trial(
    (k, q): &mut (Kernel, Query),
    cert: &str,
    limit: Option<usize>,
) -> (Trace, Result<(), String>) {
    let start = k.fuel;
    k.answer_trace = Some(Box::default());
    let mut fields = Vec::new();
    let key = |k: &mut Kernel, goal| {
        k.visit_arguments(goal, |pool, value| {
            let (Node::Num(n) | Node::Integer(n)) = value else {
                panic!("expected scalar")
            };
            fields.push(pool.show(n));
            Ok(())
        })?;
        Ok(())
    };
    let result = match limit {
        None => measured_answer(k, q, cert, key),
        Some(fuel) => read_answer_with_budget(k, q, cert, fuel, key),
    };
    assert_eq!(k.fuel, start);
    let mut trace = *k.answer_trace.take().unwrap();
    fields.reverse();
    trace.key = fields;
    for (phase, sites) in &trace.phases {
        if *phase == Inputs {
            assert_eq!(trace.visits.len(), sites.len());
        }
        if *phase == Trailing || (*phase == Inputs && q.inputs().is_empty()) {
            assert!(sites.is_empty(), "unexpected LF work in {phase:?}");
        }
    }
    let accepted = result.map(|((), spent)| assert_eq!(spent, trace.allowance - trace.left()));
    (trace, accepted)
}

fn accepted(state: &mut (Kernel, Query), cert: &str) -> Trace {
    let (t, result) = replay(state, cert);
    result.unwrap();
    assert!(t.left() > 0);
    assert!(t
        .phases
        .iter()
        .map(|x| x.0)
        .eq([Parse, ClaimElab, ClaimCheck, Inputs, Match, ProofElab, ProofCheck, Trailing, Key]));
    t
}

#[test]
fn decision_and_wide_fields() {
    let low = "9".repeat(90);
    let high = format!("1{}", "0".repeat(90));
    let mut state = prepare(&format!(
        "p : nat -> int -> type = a x => not (lt a {low}) & not (lt {high} a) & lt -4 x & lt x 4\n\
        %query p _ _"
    ));
    let mut trial = |a: &str, x| accepted(&mut state, &format!("%check decide : (p {a} {x})"));
    let negative = trial(&low, -1);
    let widened = trial(&high, 0);
    negative.embeds(&widened);
    for (x, expected) in [(-3, negative), (3, widened)] {
        let other = trial(&high, x);
        expected.embeds(&other);
        other.embeds(&expected);
    }
}

#[test]
fn private_and_repeated() {
    // The first implicit is omitted by the query. The constructor
    // repeats a, X joins a to b, and h occurs solely in the proof.
    let mut state = prepare(
        "p : {0 i : int} -> int -> int -> int -> type\n\
        c : {0 a h : int} -> (0 b f : int) ->
          (lt -4 a & lt a 4) -> (lt -4 h & ne h 1 & lt h 4) ->
          (lt -4 b & lt b 4) -> p {a} f a b\n\
        %query p (-0) X X",
    );
    let mut trial = |x, h| {
        accepted(
            &mut state,
            &format!(
                "%check (c {{{x}}} {{{h}}} {x} 0 decide decide decide) : (p {{{x}}} 0 {x} {x})"
            ),
        )
    };
    let both = trial(0, 0);
    let neither = trial(-1, -1);
    for mid in [trial(-1, 0), trial(0, -1)] {
        neither.embeds(&mid);
        mid.embeds(&both);
    }
    for (x, expected) in [(-2, neither), (3, both)] {
        let other = trial(x, x);
        expected.embeds(&other);
        other.embeds(&expected);
    }
    let (failed, error) = replay(
        &mut state,
        "%check (c {0} {1} 0 0 decide decide decide) : (p {0} 0 0 0)",
    );
    assert!(error.is_err());
    assert_eq!(failed.phases.last().unwrap().0, ProofCheck);
    let (failed, error) = replay(
        &mut state,
        "%check (c {0} {0} 0 0 decide decide decide) : (p {0} 0 0 1)",
    );
    assert!(error.is_err());
    assert_eq!(failed.phases.last().unwrap().0, Match);
}

// Keep the public scalar fixed. Conversion inside q alone must
// preserve the embedding when the private argument widens.
#[test]
fn nested_signed_argument() {
    let mut state = prepare(
        "f : nat -> nat\nq : int -> nat -> type\np : nat -> type\n\
        mk : (0 y : int) -> q y (f 0)\n\
        use : (0 x : int) -> q x (f 0) -> p 0\n\
        %query p _",
    );
    let mut trial = |x| accepted(&mut state, &format!("%check (use {x} (mk {x})) : (p 0)"));
    trial(-1).embeds(&trial(0));
}

// Measure the actual cost of a complete replay, including the key.
// Keep the statement fixed while varying only the trial allowance.
#[test]
fn key_read_boundary() {
    let declarations = "p : int -> int -> type\nc : (0 y : int) -> lt -2 y -> lt y 1 -> p y y";
    let mut repeated = prepare(&format!("{declarations}\n%query p X X"));
    let mut distinct = prepare(&format!("{declarations}\n%query p _ _"));
    let zero = "%check (c 0 decide decide) : (p 0 0)";
    let minus = "%check (c -1 decide decide) : (p -1 -1)";
    let full = accepted(&mut repeated, zero);
    let limit = full.allowance - full.left();
    let (spare, result) = trial(&mut repeated, zero, Some(limit + 1));
    result.unwrap();
    assert_eq!(spare.left(), 1);
    let (exact, result) = trial(&mut repeated, zero, Some(limit));
    assert_eq!(result.unwrap_err(), "LF answer budget exhausted");
    assert_eq!(exact.left(), 0);
    assert_eq!(exact.phases.last().unwrap().0, Key);
    assert!(!exact.phases.last().unwrap().1.is_empty());
    assert!(exact.phases == full.phases);
    // Negative literals and distinct names both avoid conversion work.
    for (state, cert) in [(&mut repeated, minus), (&mut distinct, zero)] {
        let (smaller, result) = trial(state, cert, Some(limit));
        result.unwrap();
        smaller.embeds(&full);
    }
}

// The two legal endpoints each widen only one binder. At the interior
// root zero the public and private fields both widen. Keep the query
// unchanged, since pinning its argument would change the matching work.
#[test]
fn opposing_private_signs() {
    let mut state = prepare(
        "p : int -> type\n\
        c : (0 x y : int) ->
          lt -2 x -> lt x 2 -> lt -2 y -> lt y 2 -> not (ne (int_add x y) 0) -> p x\n\
        %query p _",
    );
    let cert = |x: i32| {
        format!(
            "%check (c {x} {} decide decide decide decide decide) : (p {x})",
            -x
        )
    };
    let center = accepted(&mut state, &cert(0));
    let limit = center.allowance - center.left();
    for x in [-1, 1] {
        let (endpoint, result) = trial(&mut state, &cert(x), Some(limit));
        result.unwrap();
        endpoint.embeds(&center);
    }
    let (_, result) = trial(&mut state, &cert(0), Some(limit));
    assert_eq!(result.unwrap_err(), "LF answer budget exhausted");
}

// For each public rank the greatest legal private tuple must cover
// every hidden sign profile through the final repeated key read.
#[test]
fn private_corner_for_every_public_sign() {
    let mut state = prepare(
        "p : {0 i : int} -> int -> int -> int -> type\n\
        c : {0 a h : int} -> (0 b f k : int) ->
          (lt -4 a & lt a 4) -> (lt -3 h & ne h 2 & lt h 3) ->
          (lt -4 b & lt b 4) -> (lt -3 k & ne k 1 & lt k 2) -> p {a} f a b\n\
        %query all p (-0) X X",
    );
    for x in [-1, 0, 3] {
        let claim = |h: i32, k: i32| {
            format!(
            "%check (c {{{x}}} {{{h}}} {x} 0 {k} decide decide decide decide) : (p {{{x}}} 0 {x} {x})"
        )
        };
        let maximum = claim(1, 0);
        let full = accepted(&mut state, &maximum);
        for h in -2..=1 {
            for k in -2..=0 {
                accepted(&mut state, &claim(h, k)).embeds(&full);
            }
        }
        let cost = full.allowance - full.left();
        let (boundary, failed) = trial(&mut state, &maximum, Some(cost));
        assert_eq!(failed.unwrap_err(), "LF answer budget exhausted");
        assert_eq!(boundary.phases.last().unwrap().0, Key);
        trial(&mut state, &maximum, Some(cost + 1)).1.unwrap();
    }
}

// Separability is a property of the original terms, including
// typed comparisons and the input trailer. Count each visited site
// in each phase, without assigning costs to LF syntax.
fn sites<'a>(traces: impl IntoIterator<Item = &'a Trace>) -> Vec<(usize, Site)> {
    let mut out = Vec::new();
    for t in traces {
        for (phase, (_, ticks)) in t.phases.iter().enumerate() {
            out.extend(ticks.iter().map(|site| (phase, *site)));
        }
    }
    out.sort_unstable();
    out
}

fn check_profiles(xs: &[i32], ys: &[i32], mut visit: impl FnMut(i32, i32) -> Trace) {
    let base = visit(xs[0], ys[0]);
    let columns = ys.iter().map(|&y| visit(xs[0], y)).collect::<Vec<_>>();
    for &x in xs {
        let row = visit(x, ys[0]);
        for (&y, col) in ys.iter().zip(&columns) {
            assert_eq!(sites([&base, &visit(x, y)]), sites([&row, col]));
        }
    }
}

#[test]
fn independent_affine_profiles() {
    let mut state = query(
        "p : int -> int -> int -> int -> type = a b c d =>
          lt -3 a & lt a 13 & lt -5 b & lt b 12 &
          not (ne (int_add a c) 9) & not (ne (sub b d) 4)\n\
        %query p (sub 1 X) (int_add Y 2) (int_add U 3) (sub 2 V)",
    );
    let visit = |a: i32, b: i32| {
        accepted(
            &mut state,
            &format!(
                "%check decide : (p {a} {b} {} {})\n%inputs {} {} {} {}",
                9 - a,
                b - 4,
                1 - a,
                b - 2,
                6 - a,
                6 - b
            ),
        )
    };
    check_profiles(&[-2, 0, 1, 9, 11, 12], &[-4, 0, 2, 4, 10, 11], visit);
}

#[test]
fn fixed_separator_profiles() {
    // Both products use the same pinned z. Their signed inputs
    // change independently, including the two nonlinear results.
    let mut state = query(
        "p : int -> int -> int -> int -> int -> type = a b x y z =>
          not (ne x (int_mul a (sub a z))) & not (ne y (int_mul b (sub b z))) &
          lt x 8 & lt y 15\n\
        %query p (sub 1 A) (int_add B 1) (sub 2 X) (int_add Y 4) 2",
    );
    check_profiles(&[-1, 0, 1, 2, 3], &[-2, -1, 0, 1, 2, 3, 4], |a, b| {
        let x = a * (a - 2);
        let y = b * (b - 2);
        accepted(
            &mut state,
            &format!(
                "%check decide : (p {a} {b} {x} {y} 2)\n%inputs {} {} {} {}",
                1 - a,
                b - 1,
                2 - x,
                y - 4
            ),
        )
    });
}

// The registered inputs are X and Y, in that order. The query shifts
// each by one, so X + Y = 201. Only the two interior assignments at
// the hundreds boundary charge three magnitude digits for each input.
#[test]
fn input_digit_budget() {
    let mut state = query(
        "p : int -> int -> type = a b => lt -99 a & lt a 253 & not (ne (int_add a b) 203)\n\
        %query p (int_add X 1) (int_add Y 1)",
    );
    let cert = |x: i32| {
        let y = 201 - x;
        format!("%check decide : (p {} {})\n%inputs {x} {y}", x + 1, y + 1)
    };
    let mut six = Vec::new();
    let mut maximum = 0;
    let mut peaks = Vec::new();
    for x in -99..=251 {
        let text = cert(x);
        let trace = accepted(&mut state, &text);
        let digits: Vec<_> = [x, 201 - x]
            .iter()
            .enumerate()
            .flat_map(|(i, v)| std::iter::repeat_n(i, v.unsigned_abs().to_string().len()))
            .collect();
        assert_eq!(trace.visits, digits);
        if digits.len() == 6 {
            six.push(x);
        }
        let total = trace.allowance - trace.left();
        if total > maximum {
            maximum = total;
            peaks.clear();
        }
        if total == maximum {
            peaks.push(x);
        }
    }
    assert_eq!(six, [100, 101]);
    assert_eq!(peaks, six);
    for x in peaks {
        let text = cert(x);
        let full = accepted(&mut state, &text);
        let before: usize = full
            .phases
            .iter()
            .take_while(|(phase, _)| *phase != Inputs)
            .map(|(_, sites)| sites.len())
            .sum();
        for paid in 0..full.visits.len() {
            let (partial, result) = trial(&mut state, &text, Some(before + paid));
            assert_eq!(result.unwrap_err(), "LF answer budget exhausted");
            assert_eq!(partial.left(), 0);
            assert_eq!(partial.phases.last().unwrap().0, Inputs);
            assert_eq!(partial.visits, full.visits[..paid]);
            assert_eq!(partial.input, Some(full.visits[paid]));
        }
        let (exact, result) = trial(&mut state, &text, Some(maximum));
        assert_eq!(result.unwrap_err(), "LF answer budget exhausted");
        assert_eq!(exact.phases.last().unwrap().0, Key);
        assert_eq!(exact.left(), 0);
        let (spare, result) = trial(&mut state, &text, Some(maximum + 1));
        result.unwrap();
        assert_eq!(spare.left(), 1);
    }
}

// A singleton component can contribute signed proof arguments without
// providing a public digit. Follow the implicit and original input order.
#[test]
fn fixed_private_spine() {
    let mut state = query(include_str!("../../src/solver/private_spine.no"));
    let cert = |x: i32| {
        let y = 202 - x;
        format!(
            "%check (c {{3}} {x} -2 {y} decide decide decide decide decide decide) : (p {x} {y})\n\
            %inputs {} {}",
            x - 1,
            y - 1
        )
    };
    let peak = accepted(&mut state, &cert(101));
    let limit = peak.allowance - peak.left();
    for x in 95..110 {
        let t = accepted(&mut state, &cert(x));
        t.embeds(&peak);
        let (partial, result) = trial(&mut state, &cert(x), Some(limit));
        if x == 101 {
            assert_eq!(result.unwrap_err(), "LF answer budget exhausted");
            assert_eq!(partial.phases.last().unwrap().0, Key);
        } else {
            result.unwrap();
        }
    }
    for wrong in [
        cert(100).replace("{3}", "{-3}"),
        cert(100).replace("-2", "-1"),
        cert(100).replace("99 101", "101 99"),
    ] {
        assert!(replay(&mut state, &wrong).1.is_err());
    }
}

// The first computation consumes Y and Z. X still comes first in
// the input row, while U has no arithmetic use and is never charged.
#[test]
fn original_operands() {
    use crate::frontend::Term;

    let mut state = query(
        "p : nat -> nat -> int -> int -> int -> nat -> type =
          a b c d e f => lt a 10 & lt b 20 & ne c 0\n\
        %query p X U (int_add Y Z) (int_add (of_nat X) Y) (int_add Y Z) X",
    );
    let q = &state.1;
    let Term::Call(_, fields) = &q.nodes[q.root] else {
        panic!("expected a scalar query");
    };
    let rhs = q
        .setup
        .iter()
        .find_map(|&step| match q.nodes[step] {
            Term::Define(out, rhs) if out == fields[2] => Some(rhs),
            _ => None,
        })
        .expect("expected a computed field");
    let Term::Call(_, args) = &q.nodes[rhs] else {
        panic!("expected a binary expression");
    };
    assert_eq!(fields[0], fields[5]);
    assert_eq!(fields[2], fields[4]);
    assert_eq!(q.inputs(), &[fields[0], args[0], args[1]]);

    let cert =
        |a, last, words| format!("%check decide : (p 4 1 {a} 16 {a} {last})\n%inputs {words}");
    accepted(&mut state, &cert(9, 4, "4 12 -3"));
    // Y and Z now have the same value, but both input positions remain.
    let same = accepted(&mut state, &cert(24, 4, "4 12 12"));
    assert_eq!(same.visits, [0, 1, 1, 2, 2]);
    for bad in [
        cert(9, 4, "4 -3 12"),
        cert(9, 4, "12 -3 4"),
        cert(24, 4, "4 12"),
        cert(24, 5, "4 12 12"),
    ] {
        assert!(replay(&mut state, &bad).1.is_err());
    }
}

// The application spine visits the rightmost argument first. A visit
// appears in the key only after its entire weak-head read succeeds.
#[test]
fn partial_key_visits() {
    let mut state = query(
        "p : nat -> int -> int -> nat -> int -> type = a b c d e =>
          not (ne (of_nat a) b) & lt c b & not (ne (of_nat d) e)\n\
        %query p _ _ _ _ _",
    );
    let wide = "9".repeat(90);
    let values = ["0", "0", "-3", &wide, &wide];
    let natural = [true, false, false, true, false];
    let claim = format!("%check decide : (p {})", values.join(" "));
    let full = accepted(&mut state, &claim);
    assert_eq!(full.key, values);
    let mut seen = Vec::new();
    let (k, q) = &mut state;
    measured_answer(k, q, &claim, |k, goal| {
        let head = k.visit_arguments(goal, |pool, node| {
            let (Node::Num(n) | Node::Integer(n)) = node else {
                panic!("expected a scalar")
            };
            seen.push((matches!(node, Node::Num(_)), pool.show(n)));
            Ok(())
        })?;
        assert_eq!(k.spelling(head), Some("p"));
        Ok(())
    })
    .unwrap();
    let mut ends = Vec::new();
    let mut cost = 0;
    for (&(is_nat, ref token), (sort, value)) in
        seen.iter().zip(natural.into_iter().zip(values).rev())
    {
        assert_eq!((is_nat, token.as_str()), (sort, value));
        cost += if is_nat || token.starts_with('-') {
            1
        } else {
            3
        };
        ends.push(cost);
    }
    assert_eq!(seen.len(), values.len());
    assert_eq!(full.phases.last().unwrap().1.len(), cost);
    let start = full.allowance - full.left() - cost;
    for paid in 0..=cost {
        let (partial, status) = trial(&mut state, &claim, Some(start + paid));
        assert_eq!(status.unwrap_err(), "LF answer budget exhausted");
        assert_eq!(partial.phases.last().unwrap().1.len(), paid);
        let completed = ends.partition_point(|&end| end <= paid);
        assert_eq!(partial.key, values[values.len() - completed..]);
    }
    trial(&mut state, &claim, Some(start + cost + 1)).1.unwrap();
}

// The argument fits inline but X+1 has three all-one high limbs.
// Subtracting one recovers X. The caller's pool must survive both a
// stale second use and a subsequent successful replay of the same row.
#[test]
fn pooled_calculation() {
    use crate::number::{one, Word};

    let mut state = query(
        "p : int -> int -> type = x y => ne x 0\n\
        %query p (sub (int_add X 1) 1) (sub (int_add X 1) 1)",
    );
    let x = Word::from_limbs([u64::MAX, u64::MAX - 1, u64::MAX, u64::MAX]).unwrap();
    let old = state.0.pool.integer("-7");
    let mark = state.0.pool.mark();
    let digits = state.0.pool.show(x);
    for (second, valid) in [(one(), false), (x, true)] {
        let (k, q) = &mut state;
        let result = k.isolated(&mut 1_000_000, |k| {
            let p = k.lookup("p").unwrap();
            let a = k.push(Node::Integer(x));
            let b = k.push(Node::Integer(second));
            let applied = k.push(Node::App(p, a));
            let goal = k.push(Node::App(applied, b));
            let matched = q.matches_claim(k, goal, &[x]);
            assert!(k.pool.mark() > mark);
            matched
        });
        assert_eq!(result.is_ok(), valid);
        assert_eq!(k.pool.mark(), mark);

        let other = k.pool.show(second);
        let cert = format!("%check decide : (p {digits} {other})\n%inputs {digits}");
        let (trace, checked) = replay(&mut state, &cert);
        assert_eq!(checked.is_ok(), valid);
        assert_eq!(
            trace.phases.last().unwrap().0,
            if valid { Key } else { Match }
        );
        assert_eq!(state.0.pool.mark(), mark);
        assert_eq!(state.0.pool.show(old), "-7");
    }
}

// Measure the real reader on Lean's certificates. The independently
// chosen maximum may use a different rank on a tie.
#[test]
#[ignore = "compare measured LF trials with the checked product schedule"]
fn product_phases() -> std::io::Result<()> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let sources = [
        "p : int -> int -> int -> int -> int -> type = x u y v z =>
          lt -2 x & lt x 2 & lt -2 y & lt y 2 &
          not (ne u (sub z (int_mul x x))) & not (ne v (sub z (int_mul y y)))\n\
        %query p X (int_add U 0) Y (int_add V 0) 100",
        "p : int -> int -> int -> int -> int -> type = a x b y z =>
          lt -3 a & lt a 3 & ne a 0 & lt -2 b & lt b 3 &
          not (ne x (int_mul a a)) & not (ne y (int_mul b b))\n\
        %query p (sub 1 A) (int_add X 1) (int_add B 3) (sub 11 Y) (int_add X 1)",
        "p : nat -> int -> int -> int -> type = n x a y =>
          lt n 3 & lt -2 x & lt x 2 & lt -2 y & lt y 3 & ne y 0 &
          not (ne a (int_mul x x))\n\
        %query p _ _ _ _",
        // A repeated signed literal may force two widenings.
        // Matching the explicit cast on Y first removes that wrapper.
        "p : int -> int -> nat -> int -> type = x a y b =>
          lt -2 x & lt x 2 & lt y 3\n\
        %query p X X Y (of_nat Y)",
        // A single comparison or its negation exposes the predicate
        // head while checking decide, before evaluating the operands.
        "p : int -> type = x => lt (int_mul x x) 3\n%query p _",
        "p : int -> type = x => not (ne (int_mul x x) 1)\n%query p _",
        // The same natural telescope with and without signed elaboration.
        "p : nat -> nat -> type = x y => lt x 2 & lt y 2\n%query p _ _",
        "p : nat -> nat -> type = x y => lt (of_nat x) 2 & lt y 2\n%query p _ _",
    ];
    // Lake resolves imports even from the artifact cache. Its file
    // selects the module setup, and Lean's --run takes the program.
    let oracle = "ProductPhaseCases.lean";
    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "--wfail",
            "--quiet",
            "lean",
            oracle,
            "--",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            oracle,
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let trials = sources.map(query);
    let mut input = child.stdin.take().unwrap();
    for ((k, _), source) in trials.iter().zip(sources) {
        let active = k.has_implicits || k.signed;
        // Preserve the declaration boundary in the one-line test protocol.
        let (decl, goal) = source.rsplit_once('\n').unwrap();
        let decl = decl.split_whitespace().collect::<Vec<_>>().join(" ");
        writeln!(input, "{active}\t{decl}\t{goal}")?;
    }
    drop(input);
    let reply = child.wait_with_output()?;
    assert!(reply.status.success());
    let text = String::from_utf8(reply.stdout).unwrap();
    let mut lines = text.lines();
    for state in trials {
        verify_product(state, &mut lines);
    }
    assert!(lines.next().is_none());
    Ok(())
}

fn verify_product(mut state: (Kernel, Query), lines: &mut std::str::Lines<'_>) {
    fn indices(lines: &mut std::str::Lines<'_>) -> Vec<usize> {
        lines
            .next()
            .unwrap()
            .split_ascii_whitespace()
            .map(|s| s.parse().unwrap())
            .collect()
    }
    // Compare equality of visits by first occurrence. Neither checker
    // assigns meaning to source line numbers or the other's labels.
    fn classes<T: Eq>(word: &[T]) -> Vec<usize> {
        word.iter()
            .map(|x| word.iter().position(|y| y == x).unwrap())
            .collect()
    }
    struct Row {
        trace: Trace,
        single: Vec<usize>,
        claim: String,
    }
    let [count, axes, predicted_rank, predicted_cost]: [usize; 4] =
        indices(lines).try_into().unwrap();
    assert!(count > 0 && axes > 0 && predicted_rank < count);
    let mut rows: Vec<Row> = Vec::new();
    for i in 0..count {
        let [rank, previous, parse, key]: [usize; 4] = indices(lines).try_into().unwrap();
        assert_eq!(rank, i);
        let shown = lines.next().unwrap();
        let visits = indices(lines);
        let phases = [ClaimElab, ClaimCheck, Match, ProofElab, ProofCheck]
            .map(|phase| (phase, indices(lines)));
        let single = indices(lines);
        assert_eq!(single.len(), axes);
        assert_eq!(single.iter().sum::<usize>(), rank);
        let mut claim = lines.next().unwrap().to_owned();
        if !visits.is_empty() {
            claim.push('\n');
            claim.push_str(lines.next().unwrap());
        }
        let trace = accepted(&mut state, &claim);
        assert_eq!(trace.key.join(" "), shown);
        assert_eq!(trace.visits, visits);
        for (phase, expected) in phases {
            let (_, paid) = trace.phases.iter().find(|(p, _)| *p == phase).unwrap();
            assert_eq!(
                classes(paid),
                classes(&expected),
                "{phase:?} at rank {rank}"
            );
            let start: usize = trace
                .phases
                .iter()
                .take_while(|(p, _)| *p != phase)
                .map(|(_, xs)| xs.len())
                .sum();
            for n in 0..=paid.len() {
                let (short, status) = trial(&mut state, &claim, Some(start + n));
                assert_eq!(status.unwrap_err(), "LF answer budget exhausted");
                let (_, prefix) = short.phases.iter().find(|(p, _)| *p == phase).unwrap();
                assert_eq!(prefix, &paid[..n]);
            }
        }
        for (phase, expected) in [(Parse, parse), (Key, key), (Trailing, 0)] {
            let (_, sites) = trace.phases.iter().find(|(p, _)| *p == phase).unwrap();
            assert_eq!(sites.len(), expected, "{phase:?} at rank {rank}");
        }
        if previous != rank {
            let same = &rows[previous].trace;
            assert_eq!(trace.phases, same.phases);
            assert_eq!(trace.visits, same.visits);
        }
        rows.push(Row {
            trace,
            single,
            claim,
        });
    }

    let base = &rows[0].trace;
    for row in &rows {
        let combined = std::iter::once(&row.trace).chain(std::iter::repeat_n(base, axes - 1));
        let separate = row.single.iter().map(|&rank| &rows[rank].trace);
        assert_eq!(sites(combined), sites(separate));
    }
    // Combine the most expensive measured local offsets and check the
    // actual row at their sum, including all ties at the fuel boundary.
    let cost = |i: usize| rows[i].trace.allowance - rows[i].trace.left();
    let mut peak = cost(0);
    let mut chosen = Vec::new();
    for axis in 0..axes {
        let mut best = 0;
        for i in indices(lines) {
            assert_eq!(rows[i].single[axis], i);
            if cost(i) > cost(best) {
                best = i;
            }
        }
        assert!(rows.iter().all(|r| cost(r.single[axis]) <= cost(best)));
        chosen.push(best);
        peak += cost(best) - cost(0);
    }
    let winner = chosen.iter().sum::<usize>();
    assert_eq!(rows[winner].single, chosen);
    assert_eq!(cost(winner), peak);
    assert_eq!(predicted_cost, peak);
    assert_eq!(cost(predicted_rank), peak);
    assert_eq!((0..count).map(cost).max(), Some(peak));
    for (i, row) in rows.iter().enumerate() {
        let (exact, res) = trial(&mut state, &row.claim, Some(peak));
        if cost(i) == peak {
            assert_eq!(res.unwrap_err(), "LF answer budget exhausted");
            assert_eq!(exact.left(), 0);
        } else {
            res.unwrap();
        }
        assert_eq!(exact.phases, row.trace.phases);
        let (spare, res) = trial(&mut state, &row.claim, Some(peak + 1));
        res.unwrap();
        assert_eq!(spare.left(), peak + 1 - cost(i));
        assert_eq!(spare.key, row.trace.key);
    }
}

#[test]
fn rigid_application_visits_one_comparison_site() {
    let mut k = Kernel::new(1000);
    let arg = k.push(Node::Num(crate::number::zero()));
    let left = k.push(Node::App(k.lt, arg));
    let right = k.push(Node::App(k.lt, arg));
    k.answer_trace = Some(Box::default());
    k.answer_phase(Parse);
    k.answer_phase(ProofCheck);
    assert!(k.equal(left, right).unwrap());
    let trace = k.answer_trace.take().unwrap();
    assert_eq!(trace.phases.last().unwrap().1.len(), 1);
    assert_eq!(trace.left(), k.fuel);
}
