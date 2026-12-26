//! Compare complete reports from independent cursor and slice runs.
//! The cursor witness comes from the retained syntax at each load.
use super::{
    budget, capture, code, compiler::quote, depth, histories, history_term, modules, replay,
    stack_term, visits, Probe, Recording, Window,
};
use no_runtime::Expr::{Bin, Var};
use no_runtime::Op::{Add, Load, Push};
use no_runtime::{
    Block, Client, Expr, Instructions, Limits, Op, Pause, Pool, Reason, Reply, Session, Word,
};
use std::fmt::Write;

pub(super) fn path(
    pool: &Pool,
    suffix: &Instructions<'_>,
    mut label: impl FnMut(&Expr<'_>) -> String,
) -> String {
    let mut text = String::new();
    let mut open = 0;
    suffix.visit_blocks(|block| match block {
        Block::Expression(e) => {
            write!(text, "(pendingExpr {} ", label(e)).unwrap();
            open += 1;
        }
        Block::Add => {
            text.push_str("(addLater ");
            open += 1;
        }
        Block::Slice(ops) => write!(text, "(stored {})", code(pool, ops)).unwrap(),
    });
    text.push_str(&")".repeat(open));
    text
}

pub(super) fn staged(p: &Pause<'_>, label: impl Fn(&Expr<'_>) -> String) -> String {
    let s = stack_term(p.pool, p.stack);
    let h = history_term(p.pool, p.history);
    match p.reason {
        Reason::Budget { cursor } => format!("cursorCall zero {} {s} {h}", depth(cursor)),
        Reason::Caller {
            cursor, remaining, ..
        } => format!("cursorCall {} {} {s} {h}", depth(remaining), depth(cursor)),
        Reason::Stopped => format!("cursorDone (ready {s} {h})"),
        Reason::Underflow => format!("cursorDone (underflow {h})"),
        Reason::Load {
            cursor,
            remaining,
            address,
            suffix,
            ..
        } => format!(
            "cursorLoad {} {} {} {} {s} {h}",
            depth(remaining),
            depth(cursor),
            p.pool.show(address),
            path(p.pool, suffix, label)
        ),
    }
}

fn agreement(text: &mut String, pool: &Pool, windows: &[Window], paths: &[String]) -> String {
    assert_eq!(windows.len(), paths.len());
    text.push_str(
        "\npath0 = beginExpr depth rho zero one tree suffix initial\n\
        left0 : reports depth = initially\n\
        right0 : reports depth = initially",
    );
    let mut witness = String::from("base");
    for (k, (window, point)) in windows.iter().zip(paths).enumerate() {
        let j = k + 1;
        let (r, s) = (depth(window.old.replies), depth(window.end.replies));
        let (t, v) = (depth(window.old.reads), depth(window.end.reads));
        let a = budget(window.old.replies, window.end.replies);
        let b = budget(window.old.reads, window.end.reads);
        let delta = depth(window.end.commands - window.old.commands);
        writeln!(
            text,
            "\npath{j} : cursor depth = {point}\n\
            events{j} : visits depth = {}\n\
            offset{j} = {}\n\
            receipt{j} : receipt depth = logged offset{j} path{j} events{j}\n\
            checked{j} : cursorTrace depth wire send rho {r} {s} {t} {v} {a} {b}
              {delta} path{k} events{j} offset{j} path{j} =
              <refl (receipt depth) receipt{j}, <refl (receipt depth) receipt{j},
              refl (receipt depth) (logged offset{j} path{j} noVisits)>>\n\
            left{j} = report left{k} (recorded offset{j} (materialize depth path{j}) events{j})\n\
            right{j} = report right{k} sample{j}",
            visits(pool, &window.probes),
            depth(window.scanned)
        )
        .unwrap();
        witness = format!(
            "(step {r} {s} {t} {v} {a} {b} {delta} path{k} saved{k} left{k} right{k}
            events{j} offset{j} path{j} log{j} index{j} saved{j} {witness} checked{j} trace{j})"
        );
    }
    let n = windows.len();
    let last = windows.last().unwrap().end;
    let (s, v) = (depth(last.replies), depth(last.reads));
    writeln!(
        text,
        "\nscheduleProof : windows depth wire send rho zero zero path0 saved0
          {s} {v} path{n} saved{n} left{n} right{n} = test base step => {witness}\n\
        comparison : reports depth -> type = rs => sameReports depth path{n} saved{n} left{n} rs"
    )
    .unwrap();
    format!(
        "%check compileAgreement depth wire send rho one tree suffix initial
          {s} {v} path{n} saved{n} left{n} right{n} scheduleProof : comparison expected"
    )
}

fn candidate(pool: &Pool, windows: &[Window]) -> String {
    let mut text = "(report ".repeat(windows.len());
    text.push_str("initially");
    for w in windows {
        write!(
            text,
            " (recorded {} ({}) {}))",
            depth(w.scanned),
            w.point,
            visits(pool, &w.probes)
        )
        .unwrap();
    }
    text
}

// Every successful load advances the history. Its new length is the
// first available pulse for the next load.
pub(super) struct Successive {
    pub(super) segment: [Op; 7],
}

impl Client for Successive {
    fn reply(&self, _: usize, _: usize) -> Option<Reply<'_>> {
        Some(Reply::Segment(&self.segment, 0))
    }
    fn supplied(&self, t: usize, h: &[Word], _: Word) -> bool {
        t == h.len()
    }
    fn read(&self, _: &mut Pool, i: Word) -> Word {
        i
    }
}

#[test]
fn blocked_cursor_keeps_both_borrowed_tails() {
    let w = Word::small;
    let left = Var(w(3));
    let right = Var(w(1));
    let source = Bin(&left, &right);
    let tail = [Load(w(5)), Add];
    let client = Successive {
        segment: [
            Load(w(9)),
            Push(w(4)),
            Add,
            Push(w(2)),
            Add,
            Push(w(1)),
            Add,
        ],
    };
    let mut lhs = Pool::new();
    let mut rhs = Pool::new();
    let mut program = Vec::new();
    source.compile_into(&lhs, &mut program).unwrap();
    program.extend_from_slice(&tail);
    let plan = source.prepare(&rhs, &tail, program.len()).unwrap();
    // The initial limit is smaller than the segment the client will issue.
    assert!(client.segment.len() > plan.instruction_count());
    let mut eager = Session::new(&mut lhs, &client, &program, 1, vec![], vec![]);
    let mut lazy = Session::from_prepared(&mut rhs, &client, plan, 1, vec![], vec![]);
    let mut original = Vec::new();
    let mut emitted = Vec::new();
    let mut paths = Vec::new();
    let mut missing_tail = None;
    for reads in [0, 0, 1, 1, 2, 2, 3, 3, 4] {
        let horizon = Limits {
            replies: 1,
            reads,
            commands: 1,
        };
        let a = capture(&mut eager, horizon, &mut original);
        let b = capture(&mut lazy, horizon, &mut emitted);
        paths.push(staged(&b, |e| quote(b.pool, e)));
        assert!(a.reason == b.reason && a.history == b.history && a.stack == b.stack);
        assert!(original.last() == emitted.last());
        match b.reason {
            Reason::Load {
                cursor,
                remaining,
                address,
                suffix,
                ..
            } => match reads {
                0 | 1 => {
                    assert!(suffix.as_slice().is_none());
                    assert_eq!(suffix.len(), 4 - reads);
                    assert!(suffix.clone().eq(program[reads + 1..].iter().copied()));
                }
                2 => {
                    assert!(std::ptr::eq(suffix.as_slice().unwrap(), &tail[1..]));
                    let state = format!(
                        "atLoad {} {} {} halt {} {}",
                        depth(remaining),
                        depth(cursor),
                        a.pool.show(address),
                        stack_term(a.pool, a.stack),
                        history_term(a.pool, a.history)
                    );
                    missing_tail = Some((original.len() - 1, state));
                }
                3 => assert!(std::ptr::eq(
                    suffix.as_slice().unwrap(),
                    &client.segment[1..]
                )),
                _ => panic!("all four reads should be ready"),
            },
            Reason::Budget { cursor: 0 } => {
                assert_eq!(reads, 4);
                assert!(b.history == [w(3), w(1), w(5), w(9)]);
                assert!(b.stack == [w(9), w(16)]);
            }
            _ => panic!("unexpected suspension"),
        }
    }
    let (_, addresses) = eager.into_parts();
    let (_, delayed) = lazy.into_parts();
    assert!(addresses == delayed);
    let direct = Recording {
        addresses,
        windows: original,
    };
    let mut text = format!(
        "%import caller\n\
        %open caller\n\
        %import resumption\n\
        %open resumption\n\
        %import probe_trace\n\
        %open probe_trace\n\
        %import cursor_code\n\
        %open cursor_code\n\
        %import cursor_window\n\
        %open cursor_window\n\
        %use foundation\n\
        one = tick zero\n\
        past : history -o depth = h => history_ind (v => depth -> depth) h
          <n => n, t i ih n => ih (tick n)> zero\n\
        matches : depth -o depth -> gate = n => depth_ind (t => depth -> gate) n
          <m => case m of
            zero => supplied
            tick _ => waiting,
          d ih m => case m of
            zero => waiting
            tick t => ih t>\n\
        send : pulses = t h i => matches t (past h)\n\
        wire : generator depth = t q => segment {} zero\n\
        rho : env = i => i\n\
        tree = {}\n\
        suffix = {}\n\
        tape = {}\n\
        exact : eq code (compile tree suffix) tape = refl code tape\n\
        initial = ready empty start\n\
        {}",
        code(&lhs, &client.segment),
        quote(&lhs, &source),
        code(&lhs, &tail),
        code(&lhs, &program),
        replay(&lhs, 1, &direct, false)
    );
    let claim = agreement(&mut text, &rhs, &emitted, &paths);
    let statement = |windows: &[Window]| {
        format!(
            "{text}\n\
            expected : reports depth = {}\n\
            %query comparison expected",
            candidate(&lhs, windows)
        )
    };
    let good = statement(&direct.windows);
    let mut altered = direct.windows.clone();
    let (k, short) = missing_tail.unwrap();
    altered[k].point = short;
    let missing = statement(&altered);
    let mut doubled = direct.windows.clone();
    let retry = doubled
        .windows(2)
        .position(|pair| pair[1].probes.is_empty() && !pair[0].probes.is_empty())
        .unwrap();
    let duplicate = doubled[retry].probes.last().unwrap().clone();
    assert!(matches!(duplicate, Probe::Read(_, _, _, false)));
    doubled[retry + 1].probes.push(duplicate);
    let spurious = statement(&doubled);
    let imports = modules(&good).unwrap();
    let checked = imports.checked(2_000_000).unwrap();
    let graph = checked.clone().compile_proof(&good, &claim).unwrap();
    for proof in [claim.as_str(), graph.as_str()] {
        assert_eq!(checked.clone().replay(&good, proof).unwrap(), 1);
        for bad in [&missing, &spurious] {
            assert!(checked
                .clone()
                .replay(bad, proof)
                .unwrap_err()
                .contains("type mismatch"));
        }
    }
}

// This witness supplies only the requested limits. In particular it
// has no field for a native event, checkpoint or deferred continuation.
fn itinerary(clocks: &[Limits]) -> String {
    let mut text = String::from(
        "\nplan0 = noWindows\n\
        legal0 : monotone plan0 zero zero zero = test base step => base",
    );
    let mut old = Limits::default();
    for (k, end) in clocks.iter().enumerate() {
        let j = k + 1;
        let (r, s) = (depth(old.replies), depth(end.replies));
        let (t, v) = (depth(old.reads), depth(end.reads));
        let (d, e) = (depth(old.commands), depth(end.commands));
        let extra = depth(end.commands - old.commands);
        writeln!(
            text,
            "\nplan{j} = advanceTo plan{k} {s} {v} {extra}\n\
            legal{j} : monotone plan{j} {s} {v} {e} = test base step =>
              step plan{k} {r} {s} {t} {v} {d} {extra} {} {} (legal{k} test base step)",
            budget(old.replies, end.replies),
            budget(old.reads, end.reads)
        )
        .unwrap();
        old = *end;
    }
    let n = clocks.len();
    let (r, t, d) = (depth(old.replies), depth(old.reads), depth(old.commands));
    writeln!(
        text,
        "\ncompleted = produce plan{n} {r} {t} {d} legal{n}\n\
        allowanceAtEnd = allowance depth wire initialPoint {r} {t} {d}"
    )
    .unwrap();
    text
}

#[test]
fn construct_reports_from_expression_provider_and_schedule() {
    let w = Word::small;
    let x = Var(w(3));
    let y = Var(w(1));
    let tree = Bin(&x, &y);
    let tail = [Load(w(5)), Add];
    let client = super::Example::new(w(20));
    let mut pool = Pool::new();
    let plan = tree.prepare(&pool, &tail, 5).unwrap();
    let mut emitted = Vec::new();
    tree.compile_into(&pool, &mut emitted).unwrap();
    emitted.extend_from_slice(&tail);
    let blocked = Limits {
        replies: 0,
        reads: 1,
        commands: 0,
    };
    let end = Limits {
        replies: 1,
        reads: 2,
        commands: 2,
    };
    let clocks = [blocked, blocked, end];
    let mut lazy = Session::from_prepared(&mut pool, &client, plan, 2, vec![], vec![]);
    let mut windows = Vec::new();
    for &end in &clocks {
        capture(&mut lazy, end, &mut windows);
    }
    let (_, addresses) = lazy.into_parts();
    let native = Recording { addresses, windows };
    let mut eager = Session::new(&mut pool, &client, &emitted, 2, vec![], vec![]);
    let mut direct = Vec::new();
    capture(&mut eager, end, &mut direct);
    let (_, tape) = eager.into_parts();
    assert!(native.addresses == tape);
    let whole = direct.pop().unwrap();
    let events = &whole.probes;

    // First construct the reports, endpoint and charged log in No.
    // The Rust observations are introduced only after construction.
    let event_count = depth(events.len());
    let source = |claimed: &str, outputs: &[Window]| {
        format!("\n%import probe_trace\n\
            %open probe_trace\n\
            %import probe_cost\n\
            %open probe_cost\n\
            %import cursor_code\n\
            %open cursor_code\n\
            %import cursor_window\n\
            %open cursor_window\n\
            %import cursor_schedule\n\
            %open cursor_schedule\n\
            {}\n\
            rho : env = i => add i 20\n\
            tree = {}\n\
            suffix = {}\n\
            initial = ready empty start\n\
            initialPoint = origin depth wire send rho two tree suffix initial\n\
            produce = compileSchedule depth wire send rho two tree suffix initial\n\
            {}\n\
            blank = produce plan0 zero zero zero legal0\n\
            unpaid : boundedLog depth zero = blank (boundedLog depth zero)
              (l e ps xs j run same base all pulses full => withBound depth zero xs full)\n\
            noReports = blank (reports depth) (l e ps xs j run same base all pulses full => ps)\n\
            unstarted = blank (sample depth)
              (l e ps xs j run same base all pulses full => recorded j (materialize depth l) xs)\n\
            zeroLog : eq (visits depth) (transcript depth zero unpaid) noVisits =
              refl (visits depth) noVisits\n\
            zeroReports : eq (reports depth) noReports initially = refl (reports depth) initially\n\
            noChange : eq (sample depth) unstarted (recorded zero initialPoint noVisits) =
              refl (sample depth) (recorded zero initialPoint noVisits)\n\
            generated = completed (reports depth) (l e ps xs j run same base all pulses full => ps)\n\
            cap = plusDepth allowanceAtEnd allowanceAtEnd\n\
            charged = completed (boundedLog depth cap)
              (l e ps xs j run same base all pulses full => withBound depth cap xs full)\n\
            ordered = transcript depth cap charged\n\
            endCursor = completed (cursor depth) (l e ps xs j run same base all pulses full => l)\n\
            {}\n\
            expected : reports depth = {}\n\
            log : visits depth = {}\n\
            terminalPoint : checkpoint depth = {}\n\
            matchesLog : eq (visits depth) ordered log = refl (visits depth) log\n\
            matchesEnd : eq (checkpoint depth) (materialize depth endCursor) terminalPoint =
              refl (checkpoint depth) terminalPoint\n\
            matchesCount : eq depth (callbackCount depth ordered) {event_count} = refl depth {event_count}\n\
            claimed = {claimed}\n\
            accepts : depth -> reports depth -> type = n records =>
              budget (callbackCount depth ordered) n & eq (reports depth) generated records\n\
            %query accepts claimed expected",
            super::SESSION,
            quote(&pool,&tree),
            code(&pool,&tail),
            itinerary(&clocks),
            histories(&pool, &native.addresses),
            candidate(&pool,outputs),
            visits(&pool,events),
            whole.point,
        )
    };
    let good = source("cap", &native.windows);
    let short = source(&depth(events.len() - 1), &native.windows);
    // Removing a zero-growth observation changes neither the flattened
    // event stream nor the endpoint. It changes the report sequence.
    assert!(native.windows[1].probes.is_empty());
    assert_eq!(native.windows[0].point, native.windows[1].point);
    let mut omitted = native.windows.clone();
    omitted.remove(1);
    let skipped = source("cap", &omitted);
    let claim = "%check <transcriptBound depth cap charged,refl (reports depth) generated> :
          accepts claimed expected";
    let imports = modules(&good).unwrap();
    let checked = imports.checked(6_000_000).unwrap();
    let graph = checked.clone().compile_proof(&good, claim).unwrap();
    for proof in [claim, graph.as_str()] {
        assert_eq!(checked.clone().replay(&good, proof).unwrap(), 1);
        for bad in [&short, &skipped] {
            assert!(checked
                .clone()
                .replay(bad, proof)
                .unwrap_err()
                .contains("type mismatch"));
        }
    }
}
