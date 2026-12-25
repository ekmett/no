//! Trace actual LF ticks inside the isolated answer trial. Compare call
//! sites in order without assigning a cost to any syntax constructor.
use super::{Kernel, Node};
use crate::frontend::Query;
use crate::lf_parse::{read_answer, Parser};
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
}

impl Kernel {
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
        self.phases.last_mut().unwrap().1.push(site);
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

fn prepare(text: &str) -> (Kernel, Query) {
    let mut k = Kernel::new(1_000_000);
    let mut p = Parser::new(text).unwrap();
    p.run(&mut k, false).unwrap();
    let mut program = p.into_program().0;
    let q = program.queries.pop().unwrap();
    assert!(q.setup.is_empty() && q.inputs().is_empty());
    (k, q)
}

fn replay((k, q): &mut (Kernel, Query), cert: &str) -> (Trace, Result<(), String>) {
    let start = k.fuel;
    k.answer_trace = Some(Box::default());
    let result = read_answer(k, q, cert, |k, goal| {
        k.visit_arguments(goal, |_, value| {
            assert!(matches!(value, Node::Num(_) | Node::Integer(_)));
            Ok(())
        })?;
        Ok(())
    });
    assert_eq!(k.fuel, start);
    let trace = *k.answer_trace.take().unwrap();
    for (phase, sites) in &trace.phases {
        if matches!(phase, Inputs | Trailing) {
            assert!(sites.is_empty(), "unexpected LF work in {phase:?}");
        }
    }
    (trace, result)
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
        "p : nat -> int -> type = a x => not (lt a {low}) & not (lt {high} a) & lt -4 x & lt x 4. %query p _ _."
    ));
    let mut trial = |a: &str, x| accepted(&mut state, &format!("%check decide : (p {a} {x})."));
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
        "p : {0 i : int} -> int -> int -> int -> type.
         c : {0 a h : int} -> pi (0 b f : int).
             (lt -4 a & lt a 4) -> (lt -4 h & ne h 1 & lt h 4) ->
             (lt -4 b & lt b 4) -> p {a} f a b.
         %query p (-0) X X.",
    );
    let mut trial =
        |x, h| {
            accepted(&mut state,
        &format!("%check (c {{{x}}} {{{h}}} {x} 0 decide decide decide) : (p {{{x}}} 0 {x} {x})."))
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
        "%check (c {0} {1} 0 0 decide decide decide) : (p {0} 0 0 0).",
    );
    assert!(error.is_err());
    assert_eq!(failed.phases.last().unwrap().0, ProofCheck);
    let (failed, error) = replay(
        &mut state,
        "%check (c {0} {0} 0 0 decide decide decide) : (p {0} 0 0 1).",
    );
    assert!(error.is_err());
    assert_eq!(failed.phases.last().unwrap().0, Match);
}

// Exercise the real million-tick trial. Each natural field has one
// possible value. Repeated guards bring an ordinary source close to
// the limit without spending artificial ticks or changing the reader.
// The counts calibrate only this boundary regression. Production checks
// the actual maximum-cost witness and never relies on those counts.
#[test]
fn key_read_boundary() {
    // The last two use identical declarations. Requiring both claim
    // positions to match X spends the last available fuel in the key.
    for (extra, complements, query, exclude_two) in [
        (46, 1, "X X", false),
        (45, 3, "_ _", true),
        (45, 3, "X X", true),
    ] {
        let n = 699;
        let fields = (0..n).map(|i| format!("h{i} ")).collect::<String>();
        let checks = (0..n).map(|i| format!("lt h{i} 1 -> ")).collect::<String>();
        let mut state = prepare(&format!(
            "p : int -> int -> type. c : pi (0 {fields}: nat) (0 y : int). {checks}
             {}{}{}lt y 1 -> p y y. %query p {query}.",
            "not (lt y -1) -> ".repeat(complements),
            if exclude_two { "ne y 2 -> " } else { "" },
            "lt -2 y -> ".repeat(extra + 1 - complements - usize::from(exclude_two)),
        ));
        let cert = |y| {
            format!(
                "%check (c {}{y} {}) : (p {y} {y}).",
                "0 ".repeat(n),
                "decide ".repeat(n + extra + 2)
            )
        };
        let negative = accepted(&mut state, &cert(-1));
        let (wide, result) = replay(&mut state, &cert(0));
        negative.embeds(&wide);
        assert_eq!(wide.phases.last().unwrap().0, Key);
        match (query, exclude_two) {
            ("_ _", _) => result.unwrap(),
            (_, false) => {
                result.unwrap();
                assert_eq!(wide.left(), 1);
            }
            _ => {
                assert_eq!(result.unwrap_err(), "LF answer budget exhausted");
                assert_eq!(wide.left(), 0);
            }
        }
    }
}

// The two legal endpoints each widen only one binder. At the interior
// root zero the public and private fields both widen. Keep the query
// unchanged, since pinning its argument would change the matching work.
#[test]
fn opposing_private_signs() {
    let mut state = prepare(
        "p : int -> type. c : pi (0 x y : int).
         lt -2 x -> lt x 2 -> lt -2 y -> lt y 2 -> not (ne (int_add x y) 0) -> p x.
         %query p _.",
    );
    let mut trial = |x: i32| {
        accepted(
            &mut state,
            &format!(
                "%check (c {x} {} decide decide decide decide decide) : (p {x}).",
                -x
            ),
        )
    };
    let center = trial(0);
    // Use the measured interior cost as a strict trial limit. Both
    // endpoints would pass that limit while the center would exhaust.
    let limit = center.allowance - center.left();
    for endpoint in [trial(-1), trial(1)] {
        endpoint.embeds(&center);
        assert!(endpoint.allowance - endpoint.left() < limit);
    }
}
