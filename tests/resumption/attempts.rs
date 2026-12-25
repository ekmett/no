//! Drive the checked absolute-limit transition with the observed session.
//! A rejected call is followed by an unchanged advance to inspect the
//! actual retained cursor, stack and unread offset.
use super::{
    budget, callbacks::Reference, code, coherence::staged, compiler::quote, depth, modules, visits,
    Example, Limits, Pool, Probe, Session, Word, SESSION,
};
use no_runtime::Expr::{Bin, Var};
use no_runtime::Op::{Add, Load};
use std::fmt::Write;

#[derive(Clone)]
struct Attempt {
    requested: Limits,
    accepted: bool,
    current: Limits,
    point: String,
    offset: usize,
    calls: Vec<Probe>,
}

fn replay(pool: &Pool, start: &str, steps: &[Attempt]) -> (String, String) {
    let mut source = start.to_owned();
    let mut proof = String::new();
    let mut old = Limits::default();
    for (i, step) in steps.iter().enumerate() {
        let j = i + 1;
        let next = step.requested;
        let now = step.current;
        let verdict = if step.accepted {
            "accepted"
        } else {
            "rejected"
        };
        writeln!(
            source,
            "
         point{j} : cursor depth = {}.
         index{j} = {}.
         log{j} : visits depth = {}.
         reported{j} : outcome depth =
           {verdict} {} {} {} (logged index{j} point{j} log{j}).
         actual{j} = advanceSession depth wire send rho {} {} {} {} {} {} index{i} point{i}.
         compared{j} : type = eq (outcome depth) actual{j} reported{j}.",
            step.point,
            depth(step.offset),
            visits(pool, &step.calls),
            depth(now.replies),
            depth(now.reads),
            depth(now.commands),
            depth(old.replies),
            depth(next.replies),
            depth(old.reads),
            depth(next.reads),
            depth(old.commands),
            depth(next.commands)
        )
        .unwrap();
        // Instantiate the rejection theorem with the lowered component.
        // The first read-free observation starts from the checked origin.
        let evidence = if i == 0 && old == next {
            "unchanged depth wire send rho origin0 zero zero zero point0 noVisits zero base".into()
        } else if step.accepted {
            format!("refl (outcome depth) reported{j}")
        } else {
            let lower = if next.replies < old.replies {
                format!("(inl {})", budget(next.replies + 1, old.replies))
            } else if next.reads < old.reads {
                format!("(inr (inl {}))", budget(next.reads + 1, old.reads))
            } else {
                assert!(next.commands < old.commands);
                format!("(inr (inr {}))", budget(next.commands + 1, old.commands))
            };
            format!(
                "rejects depth wire send rho {} {} {} {} {} {} index{i} point{i} {lower}",
                depth(old.replies),
                depth(next.replies),
                depth(old.reads),
                depth(next.reads),
                depth(old.commands),
                depth(next.commands)
            )
        };
        writeln!(proof, "%check {evidence} : compared{j}.").unwrap();
        old = now;
    }
    for j in 1..=steps.len() {
        writeln!(source, "%query compared{j}.").unwrap();
    }
    (source, proof)
}

#[test]
fn rejected_updates_leave_the_next_window_intact() {
    let w = Word::small;
    let mut pool = Pool::new();
    let x = Var(w(3));
    let tree = Bin(&x, &x);
    let tail = [Load(w(1)), Add];
    let client = Reference::fixed(Example::new(w(20)));
    let program = tree.prepare(&pool, &tail, usize::MAX).unwrap();
    let start = format!(
        "%import ProbeTrace. %open ProbeTrace.
         %import CursorCode. %open CursorCode.
         %import CursorWindow. %open CursorWindow.
         %import CursorSchedule. %open CursorSchedule.
         %import SessionStep. %open SessionStep.
         %import SessionLaw. %open SessionLaw.
         {SESSION}
         rho : env = i => add i 20.
         tree = {}.
         suffix = {}.
         initial = ready empty start.
         point0 = beginExpr depth rho zero two tree suffix initial.
         index0 = zero.
         origin0 = origin depth wire send rho two tree suffix initial.
         base : current depth wire send rho origin0 zero zero zero point0 noVisits zero =
            startCurrent depth wire send rho two tree suffix initial.",
        quote(&pool, &tree),
        code(&pool, &tail)
    );
    let mut session = Session::from_prepared(&mut pool, &client, program, 2, vec![], vec![]);
    let mut steps = Vec::new();
    for (replies, reads, commands) in [
        (0, 0, 0),
        (1, 1, 1),
        (1, 1, 1), // the second visit to address 3 waits
        (0, 2, 3),
        (2, 0, 3),
        (2, 3, 0), // one decrease in each component
        (1, 2, 2),
        (1, 2, 2), // the next command is still outstanding
        (2, 2, 1),
        (2, 2, 3),
        (2, 2, 3),
        (0, 0, 0),
        (3, 3, 4),
    ] {
        let old = session.limits();
        let requested = Limits {
            replies,
            reads,
            commands,
        };
        let mut calls = Vec::new();
        let (accepted, held) = match session
            .advance_observed(requested, |e| calls.push(Probe::literal(e)))
        {
            Ok(p) => (true, p),
            Err(error) => {
                assert_eq!((error.previous, error.requested), (old, requested));
                assert!(calls.is_empty() && client.take().is_empty());
                assert_eq!(session.limits(), old);
                (
                    false,
                    session
                        .advance_observed(old, |_| panic!("callback while inspecting rejection"))
                        .unwrap(),
                )
            }
        };
        assert!(calls == client.take());
        let point = staged(&held, |e| quote(held.pool, e));
        let offset = held.next_pulse();
        steps.push(Attempt {
            requested,
            accepted,
            current: session.limits(),
            point,
            offset,
            calls,
        });
    }
    let (source, claim) = replay(&pool, &start, &steps);
    let imports = modules(&source).unwrap();
    let checked = imports.checked(6_500_000).unwrap();
    let graph = checked.clone().compile_proof(&source, &claim).unwrap();

    // Keep the same provider, requested horizons and later recovery.
    let mut granted = steps.clone();
    granted.iter_mut().find(|x| !x.accepted).unwrap().accepted = true;
    let mut restarted = steps.clone();
    restarted
        .iter_mut()
        .find(|x| !x.accepted && x.offset > 0)
        .unwrap()
        .offset = 0;
    let mut duplicate = steps.clone();
    let repeated = duplicate
        .windows(2)
        .position(|pair| pair[0].requested == pair[1].requested && !pair[0].calls.is_empty())
        .unwrap();
    let event = duplicate[repeated].calls.last().unwrap().clone();
    duplicate[repeated + 1].calls.push(event);
    for proof in [claim, graph] {
        assert_eq!(
            checked.clone().replay(&source, &proof).unwrap(),
            steps.len()
        );
        for altered in [&granted, &restarted, &duplicate] {
            let err = checked
                .clone()
                .replay(&replay(&pool, &start, altered).0, &proof)
                .unwrap_err();
            assert!(err.contains("type mismatch"), "{err}");
        }
    }
}
