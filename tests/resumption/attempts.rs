//! Drive each transition after the origin from the previous native pause.
//! The execution-order cursor and next pulse are independent observations.
use super::{
    budget, callbacks::Reference, code, coherence::staged, compiler::quote, depth, history_term,
    modules, stack_term, visits, Example, Limits, Pause, Pool, Probe, Reason, Session, Word,
    SESSION,
};
use no_runtime::Expr::{Bin, Num, Var};
use no_runtime::Instructions;
use no_runtime::Op::{Add, Load, Push};
use std::fmt::Write;

const BOUNDARY: &str = "\n%import probe_trace\n\
    %open probe_trace\n\
    %import cursor_code\n\
    %open cursor_code\n\
    %import cursor_window\n\
    %open cursor_window\n\
    %import cursor_schedule\n\
    %open cursor_schedule\n\
    %import session_step\n\
    %open session_step\n\
    %import session_law\n\
    %open session_law\n\
    %import cursor_frames\n\
    %open cursor_frames\n\
    %import session_boundary\n\
    %open session_boundary\n";

// The visitor starts with the outermost obligation. Folding onto the
// actual tail quotes this order without consulting visit_blocks or next.
fn frames(pool: &Pool, ops: &Instructions<'_>) -> String {
    let mut parents = Vec::new();
    let tail = ops
        .visit_parents(|right| parents.push(right))
        .expect("an emitted instruction has no current expression");
    let mut frames = format!("(tailOps {})", code(pool, tail));
    for right in parents {
        frames = match right {
            Some(e) => format!("(leftParent {frames} {})", quote(pool, e)),
            None => format!("(rightParent {frames})"),
        };
    }
    frames
}

fn boundary(p: &Pause<'_>) -> String {
    let s = stack_term(p.pool, p.stack);
    let h = history_term(p.pool, p.history);
    match p.reason {
        Reason::Budget { cursor } => format!("dry {} {s} {h}", depth(cursor)),
        Reason::Caller {
            cursor, remaining, ..
        } => {
            assert!(remaining > 0);
            format!("asking {} {} {s} {h}", depth(remaining - 1), depth(cursor))
        }
        Reason::Load {
            cursor,
            remaining,
            address,
            suffix,
            ..
        } => {
            let frames = frames(p.pool, suffix);
            format!(
                "holding {} {} {} {frames} {s} {h}",
                depth(remaining),
                depth(cursor),
                p.pool.show(address)
            )
        }
        Reason::Stopped => format!("stopped {s} {h}"),
        Reason::Underflow => {
            assert!(p.stack.is_empty());
            format!("faulted {h}")
        }
    }
}

#[derive(Clone)]
struct Attempt {
    requested: Limits,
    accepted: bool,
    current: Limits,
    raw: String,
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
        let limits = format!(
            "{} {} {} {} {} {}",
            depth(old.replies),
            depth(next.replies),
            depth(old.reads),
            depth(next.reads),
            depth(old.commands),
            depth(next.commands)
        );
        let advance = if i == 0 {
            format!("advanceSession depth wire send rho {limits} zero point0")
        } else {
            format!("advanceBoundary depth wire send rho {limits} raw{i}")
        };
        let verdict = if step.accepted {
            "accepted"
        } else {
            "rejected"
        };
        writeln!(
            source,
            "\npoint{j} : cursor depth = {}\n\
            index{j} = {}\n\
            log{j} : visits depth = {}\n\
            observed{j} : receipt depth = logged index{j} point{j} log{j}\n\
            reported{j} : outcome depth = {verdict} {} {} {} observed{j}\n\
            actual{j} = {advance}\n\
            raw{j} : boundary depth = {}\n\
            offset{j} = firstPulse depth raw{j} {} {}\n\
            restored{j} = recover depth raw{j}\n\
            compared{j} : type = eq (outcome depth) actual{j} reported{j} &
              eq (receipt depth) (logged offset{j} restored{j} log{j}) observed{j}",
            step.point,
            depth(step.offset),
            visits(pool, &step.calls),
            depth(now.replies),
            depth(now.reads),
            depth(now.commands),
            step.raw,
            depth(now.replies),
            depth(now.reads)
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
            format!("rejects depth wire send rho {limits} offset{i} restored{i} {lower}")
        };
        writeln!(
            proof,
            "%check <{evidence},refl (receipt depth) observed{j}> : compared{j}"
        )
        .unwrap();
        old = now;
    }
    for j in 1..=steps.len() {
        writeln!(source, "%query compared{j}").unwrap();
    }
    // The first two pauses are at the same address. Recover the fresh
    // invariant for the second using only the first and its local log.
    source.push_str(
        "\nsecond : type = observedAt depth wire send rho origin0 zero one one raw2 log2\n\
        %query second",
    );
    proof.push_str(
        "\n%check nextObserved depth wire send rho origin0 zero zero zero one zero one
          raw1 raw2 noVisits log2 (fromZero zero) (fromZero one) (fromZero one)
          base (refl (receipt depth) observed2) : second",
    );
    (source, proof)
}

#[test]
fn rejected_updates_leave_the_next_window_intact() {
    let w = Word::small;
    let mut pool = Pool::new();
    let x = Var(w(3));
    let pair = Bin(&x, &x);
    let seven = Num(w(7));
    let tree = Bin(&pair, &seven);
    let tail = [Load(w(1)), Add];
    let client = Reference::fixed(Example::new(w(20)));
    let program = tree.prepare(&pool, &tail, usize::MAX).unwrap();
    let start = format!(
        "{BOUNDARY}\n\
        {SESSION}\n\
        rho : env = i => add i 20\n\
        tree = {}\n\
        suffix = {}\n\
        initial = ready empty start\n\
        point0 = beginExpr depth rho zero two tree suffix initial\n\
        origin0 = origin depth wire send rho two tree suffix initial\n\
        base : current depth wire send rho origin0 zero zero zero point0 noVisits zero =
          startCurrent depth wire send rho two tree suffix initial",
        quote(&pool, &tree),
        code(&pool, &tail)
    );
    let mut session = Session::from_prepared(&mut pool, &client, program, 2, vec![], vec![]);
    let mut steps = Vec::new();
    for (replies, reads, commands) in [
        (0, 0, 0),
        (0, 1, 1), // a held load uses the read horizon
        (0, 1, 1),
        (1, 1, 1), // the second visit to address 3 waits
        (0, 2, 3),
        (2, 0, 3),
        (2, 3, 0), // one decrease in each component
        (1, 2, 1), // no command remains, so the next poll starts at zero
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
        let (accepted, held) =
            match session.advance_observed(requested, |e| calls.push(Probe::literal(e))) {
                Ok(p) => (true, p),
                Err(error) => {
                    assert_eq!((error.previous, error.requested), (old, requested));
                    assert!(calls.is_empty() && client.take().is_empty());
                    assert_eq!(session.limits(), old);
                    (false, session.paused().unwrap())
                }
            };
        assert!(calls == client.take());
        let raw = boundary(&held);
        let point = staged(&held, |e| quote(held.pool, e));
        let offset = held.next_pulse();
        steps.push(Attempt {
            requested,
            accepted,
            current: session.limits(),
            raw,
            point,
            offset,
            calls,
        });
    }
    let (source, claim) = replay(&pool, &start, &steps);
    let imports = modules(&source).unwrap();
    let checked = imports.checked(7_500_000).unwrap();
    let mut entry = checked.clone().statement(&source).unwrap();
    let graph = entry.compile_proof(&claim).unwrap();
    for proof in [&claim, &graph] {
        assert_eq!(entry.replay(proof).unwrap(), steps.len() + 1);
    }
    drop(entry);

    // Keep the same provider, requested horizons and later recovery.
    let reject = |altered: &[Attempt]| {
        let source = replay(&pool, &start, altered).0;
        let mut entry = checked.clone().statement(&source).unwrap();
        for proof in [&claim, &graph] {
            let err = entry.replay(proof).unwrap_err();
            assert!(err.contains("type mismatch"), "{err}");
        }
    };
    let mut granted = steps.clone();
    granted.iter_mut().find(|x| !x.accepted).unwrap().accepted = true;
    reject(&granted);
    let mut restarted = steps.clone();
    restarted
        .iter_mut()
        .find(|x| !x.accepted && x.offset > 0)
        .unwrap()
        .offset = 0;
    reject(&restarted);
    let mut duplicate = steps.clone();
    let repeated = duplicate
        .windows(2)
        .position(|pair| pair[0].requested == pair[1].requested && !pair[0].calls.is_empty())
        .unwrap();
    let event = duplicate[repeated].calls.last().unwrap().clone();
    duplicate[repeated + 1].calls.push(event);
    reject(&duplicate);

    // At the second load of 3, swap the two parents, hide them in an
    // equivalent flat slice, skip the load, or reuse the first history.
    let mut altered = steps.clone();
    for raw in [
        "holding one two 3 (leftParent (rightParent (tailOps suffix)) (num 7))
            (push 23 empty) (snoc start 3)",
        "holding one two 3 (tailOps (add_op (push_op 7 (add_op suffix))))
            (push 23 empty) (snoc start 3)",
        "asking zero two (push 23 empty) (snoc start 3)",
        "holding one two 3 (rightParent (leftParent (tailOps suffix) (num 7)))
            (push 23 empty) start",
    ] {
        altered[1].raw = raw.into();
        reject(&altered);
    }
}

// Observe the mutable iterator on both sides of each next(), including a
// descent into a shared right subtree and the switch to the borrowed slice.
#[test]
fn emitted_operations_preserve_the_exact_parent_chain() {
    let w = Word::small;
    let pool = Pool::new();
    let x = Var(w(3));
    let y = Num(w(7));
    let pair = Bin(&x, &y);
    let tree = Bin(&pair, &pair);
    let tail = [Load(w(3)), Push(w(5)), Add];
    let prepared = tree.prepare(&pool, &tail, usize::MAX).unwrap();
    let mut ops = prepared.instructions();
    assert!(ops.visit_parents(|_| panic!("unstarted walk")).is_none());
    let mut source = format!(
        "%import caller\n\
        %open caller\n\
        %import cursor_frames\n\
        %open cursor_frames\n\
        %use foundation\n\
        initialTree = {}\n\
        callerTail = {}\n",
        quote(&pool, &tree),
        code(&pool, &tail)
    );
    let mut queries = String::new();
    let mut proof = String::new();
    let mut i = 0;
    loop {
        let n = depth(ops.len());
        let op = ops.next();
        let rest = frames(&pool, &ops);
        let event = match op {
            Some(Load(x)) => format!("loaded {} after{i}", pool.show(x)),
            Some(Push(x)) => format!("pushed {} after{i}", pool.show(x)),
            Some(Add) => format!("added after{i}"),
            None => "exhausted".into(),
        };
        writeln!(source, "after{i} = {rest}\nevent{i} = {event}").unwrap();
        if i == 0 {
            source.push_str("startStep = snd (firstOp initialTree) (tailOps callerTail)\n");
            writeln!(
                source,
                "step0 : type = eq emission startStep event0 & counted event0 {n}"
            )
            .unwrap();
            proof.push_str("%check <refl emission event0, emissionSize startStep> : step0\n");
        } else {
            let prev = i - 1;
            writeln!(
                source,
                "step{i} : type = eq emission (stepFrames after{prev}) event{i}
                  & counted event{i} {n}"
            )
            .unwrap();
            writeln!(
                proof,
                "%check <refl emission event{i}, stepSize after{prev}> : step{i}"
            )
            .unwrap();
        }
        writeln!(queries, "%query step{i}").unwrap();
        if op.is_none() {
            break;
        }
        i += 1;
    }
    source.push_str(&queries);
    let imports = modules(&source).unwrap();
    let checked = imports.checked(2_000_000).unwrap();
    let mut entry = checked.statement(&source).unwrap();
    let graph = entry.compile_proof(&proof).unwrap();
    for claim in [proof, graph] {
        assert_eq!(entry.replay(&claim).unwrap(), i + 1);
    }
}

// Issuing the segment spends the last command. The push before the
// blocked load stays paid, and completing that load needs no new command.
#[test]
fn issued_segment_keeps_its_stack_and_spent_command() {
    let w = Word::small;
    let mut pool = Pool::new();
    let client = Example::new(w(20));
    let mut session = Session::new(&mut pool, &client, &[], 1, vec![w(8), w(9)], vec![w(3)]);
    let start = boundary(&session.advance_to(Limits::default()).unwrap());
    let mut source = format!(
        "{BOUNDARY}\n\
        {SESSION}\n\
        rho : env = i => add i 20\n\
        b0 : boundary depth = {start}\n"
    );
    for reads in 1..=2 {
        let mut calls = Vec::new();
        let limits = Limits {
            replies: 2,
            reads,
            commands: 1,
        };
        let p = session
            .advance_observed(limits, |e| calls.push(Probe::literal(e)))
            .unwrap();
        assert!(matches!(
            (reads, p.reason),
            (1, Reason::Load { remaining: 0, .. }) | (2, Reason::Budget { .. })
        ));
        writeln!(
            source,
            "b{reads} : boundary depth = {}\n\
            xs{reads} : visits depth = {}\n\
            seen{reads} : receipt depth = logged {} ({}) xs{reads}",
            boundary(&p),
            visits(p.pool, &calls),
            depth(p.next_pulse()),
            staged(&p, |e| quote(p.pool, e))
        )
        .unwrap();
    }
    source.push_str(
        "\ncheckIssue : type = observedWindow depth wire send rho zero two zero one one b0 xs1 b1\n\
        checkRetry : type = observedWindow depth wire send rho two two one two zero b1 xs2 b2\n\
        %query checkIssue\n\
        %query checkRetry",
    );
    let proof = "%check refl (receipt depth) seen1 : checkIssue\n\
        %check refl (receipt depth) seen2 : checkRetry";
    let imports = modules(&source).unwrap();
    let checked = imports.checked(7_000_000).unwrap();
    let mut entry = checked.statement(&source).unwrap();
    let graph = entry.compile_proof(proof).unwrap();
    for claim in [proof, &graph] {
        assert_eq!(entry.replay(claim).unwrap(), 2);
    }
}
