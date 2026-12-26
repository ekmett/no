//! Observe production sessions at the provider boundary and replay their
//! exact ordered callbacks, unread offset and checkpoint in No.
use no_core::{
    lf::Kernel,
    lf_parse::{Modules, Parser},
};
use no_runtime::Op::*;
use no_runtime::{Client, Event, Limits, Op, Pause, Pool, Reason, Reply, Session, Word};
use std::fmt::Write;

fn modules(source: &str) -> Result<Modules, String> {
    Modules::load(
        concat!(env!("CARGO_MANIFEST_DIR"), "/examples/native.no"),
        source,
    )
}

fn check(source: &str) -> Result<(), String> {
    let modules = modules(source)?;
    let mut parser = Parser::new(source)?;
    let mut kernel = Kernel::new(1_000_000);
    modules.prepare(&mut parser, &mut kernel)?;
    parser.run(&mut kernel, false)
}

// Two disjoint read pulses, a delayed command, and a later attempt
// to replace an already issued segment.
const SESSION: &str = r#"
%import caller
%import resumption
%open caller
%open resumption
%use foundation
one = tick zero
two = tick one
send : pulses = t h i => case h of
  start => case t of
    zero => supplied
    tick n => waiting
  snoc prev j => discardHistory prev gate
      (case t of
        zero => waiting
        tick n => supplied
      )
wire : generator depth = t p => case p of
  zero => stop
  tick q => case q of
    zero => case t of
      zero => await
      tick n => segment (push_op 5 (load_op 5 halt)) zero
    tick r => case t of
      zero => segment (load_op 1 halt) one
      tick n => stop
"#;

struct Example {
    offset: Word,
    first: [Op; 1],
    second: [Op; 2],
}

impl Example {
    fn new(offset: Word) -> Self {
        let w = Word::small;
        Self {
            offset,
            first: [Load(w(1))],
            second: [Push(w(5)), Load(w(5))],
        }
    }
}

impl Client for Example {
    fn reply(&self, pulse: usize, cursor: usize) -> Option<Reply<'_>> {
        let command = match (pulse, cursor) {
            (_, 0) => Reply::Stop,
            (0, 1) => return None,
            (_, 1) => Reply::Segment(&self.second, 0),
            (0, _) => Reply::Segment(&self.first, 1),
            _ => Reply::Stop,
        };
        Some(command)
    }

    fn supplied(&self, pulse: usize, history: &[Word], _: Word) -> bool {
        (pulse == 0) == history.is_empty()
    }

    fn read(&self, pool: &mut Pool, mut address: Word) -> Word {
        pool.add(&mut address, self.offset);
        address
    }
}

fn depth(d: usize) -> String {
    format!("{}zero{}", "(tick ".repeat(d), ")".repeat(d))
}

fn code(pool: &Pool, ops: &[Op]) -> String {
    quoted_ops(pool, ops.iter().copied())
}

fn quoted_ops(pool: &Pool, ops: impl ExactSizeIterator<Item = Op>) -> String {
    let n = ops.len();
    let mut text = String::new();
    for op in ops {
        match op {
            Push(x) => write!(text, "(push_op {} ", pool.show(x)).unwrap(),
            Load(i) => write!(text, "(load_op {} ", pool.show(i)).unwrap(),
            Add => text.push_str("(add_op "),
        }
    }
    text.push_str("halt");
    text.push_str(&")".repeat(n));
    text
}

fn stack_term(pool: &Pool, words: &[Word]) -> String {
    words.iter().fold("empty".into(), |s, &x| {
        format!("(push {} {s})", pool.show(x))
    })
}

fn checkpoint(pause: &Pause<'_>) -> String {
    let h = history_term(pause.pool, pause.history);
    let s = stack_term(pause.pool, pause.stack);
    match pause.reason {
        Reason::Stopped => format!("finished (ready {s} {h})"),
        Reason::Underflow => format!("finished (underflow {h})"),
        Reason::Budget { cursor } => format!("atCaller zero {} {s} {h}", depth(cursor)),
        Reason::Caller {
            cursor, remaining, ..
        } => format!("atCaller {} {} {s} {h}", depth(remaining), depth(cursor)),
        Reason::Load {
            cursor,
            remaining,
            address,
            suffix,
            ..
        } => format!(
            "atLoad {} {} {} {} {s} {h}",
            depth(remaining),
            depth(cursor),
            pause.pool.show(address),
            quoted_ops(pause.pool, suffix.clone())
        ),
    }
}

// Observe at the provider boundary. A repeated read of one address can
// consult a different history. Preserve the actual reply, including a
// segment's instructions and successor, until the pool is available.
#[derive(Clone, PartialEq, Eq)]
enum Answer {
    Await,
    Stop,
    Segment(Vec<Op>, usize),
}

// The independent reference observer stores literal slices. The
// tracked adapter needs only a length into its own append-only tape.
#[derive(Clone, PartialEq, Eq)]
enum ObservedHistory {
    Prefix(usize),
    Literal(Box<[Word]>),
}

#[derive(Clone, PartialEq, Eq)]
enum Probe {
    Call(usize, usize, Answer),
    Read(usize, ObservedHistory, Word, bool),
    Fetch(Word, Word),
}

#[derive(Clone, PartialEq, Eq)]
struct Window {
    old: Limits,
    end: Limits,
    probes: Vec<Probe>,
    scanned: usize,
    point: String,
}

#[derive(PartialEq, Eq)]
struct Recording {
    addresses: Vec<Word>,
    windows: Vec<Window>,
}

#[path = "resumption/callbacks.rs"]
mod callbacks;

#[path = "resumption/fresh.rs"]
mod fresh;

#[path = "resumption/attempts.rs"]
mod attempts;

impl Probe {
    fn literal(event: Event<'_>) -> Self {
        match event {
            Event::Test {
                pulse,
                history,
                address,
                supplied,
            } => Self::Read(
                pulse,
                ObservedHistory::Literal(history.into()),
                address,
                supplied,
            ),
            other => other.into(),
        }
    }
}

impl From<Event<'_>> for Probe {
    fn from(event: Event<'_>) -> Self {
        match event {
            Event::Call {
                pulse,
                cursor,
                reply,
            } => Self::Call(
                pulse,
                cursor,
                match reply {
                    None => Answer::Await,
                    Some(Reply::Stop) => Answer::Stop,
                    Some(Reply::Segment(body, next)) => Answer::Segment(body.to_vec(), next),
                },
            ),
            Event::Test {
                pulse,
                history,
                address,
                supplied,
            } => Self::Read(
                pulse,
                ObservedHistory::Prefix(history.len()),
                address,
                supplied,
            ),
            Event::Fetch { address, value } => Self::Fetch(address, value),
        }
    }
}

fn capture<'s>(
    session: &'s mut Session<'_, impl Client>,
    end: Limits,
    windows: &mut Vec<Window>,
) -> Pause<'s> {
    let old = session.limits();
    let mut probes = Vec::new();
    let pause = session
        .advance_observed(end, |event| probes.push(Probe::from(event)))
        .unwrap();
    windows.push(Window {
        old,
        end,
        probes,
        scanned: pause.next_pulse(),
        point: checkpoint(&pause),
    });
    pause
}

fn record(mut session: Session<'_, impl Client>, clocks: &[(usize, usize, usize)]) -> Recording {
    let mut windows = Vec::new();
    for &(replies, reads, commands) in clocks {
        capture(
            &mut session,
            Limits {
                replies,
                reads,
                commands,
            },
            &mut windows,
        );
    }
    let (_, addresses) = session.into_parts();
    Recording { addresses, windows }
}

fn history_term(pool: &Pool, entries: &[Word]) -> String {
    extend_history(pool, "start", entries)
}

fn extend_history(pool: &Pool, start: &str, entries: &[Word]) -> String {
    let mut h = "(snoc ".repeat(entries.len());
    h.push_str(start);
    for &i in entries {
        write!(h, " {})", pool.show(i)).unwrap();
    }
    h
}

// Give each history a shared name in the No source too. Pulse keys
// and returned values are retained even when a caller repeats.
fn histories(pool: &Pool, addresses: &[Word]) -> String {
    let mut text = String::from("history0 = start\n");
    for (n, &i) in addresses.iter().enumerate() {
        writeln!(text, "history{} = snoc history{n} {}", n + 1, pool.show(i)).unwrap();
    }
    text
}

fn visits(pool: &Pool, probes: &[Probe]) -> String {
    let mut text = String::new();
    for event in probes.iter().rev() {
        text.push_str(match event {
            Probe::Call(..) => "(asked ",
            Probe::Read(..) => "(tested ",
            Probe::Fetch(..) => "(fetched ",
        });
    }
    text.push_str("noVisits");
    for probe in probes {
        match probe {
            Probe::Call(t, p, reply) => {
                let cmd = match reply {
                    Answer::Await => "await".into(),
                    Answer::Stop => "stop".into(),
                    Answer::Segment(body, next) => {
                        format!("(segment {} {})", code(pool, body), depth(*next))
                    }
                };
                write!(text, " {} {} {cmd})", depth(*t), depth(*p))
            }
            Probe::Read(t, h, i, yes) => {
                let prior = match h {
                    ObservedHistory::Prefix(n) => format!("history{n}"),
                    ObservedHistory::Literal(entries) => history_term(pool, entries),
                };
                write!(
                    text,
                    " {} {prior} {} {})",
                    depth(*t),
                    pool.show(*i),
                    if *yes { "supplied" } else { "waiting" }
                )
            }
            Probe::Fetch(i, value) => write!(text, " {} {})", pool.show(*i), pool.show(*value)),
        }
        .unwrap();
    }
    text
}

fn budget(from: usize, to: usize) -> String {
    let extra = to - from;
    (0..from).fold(format!("(fromZero {})", depth(extra)), |proof, n| {
        format!("(more {} {} {proof})", depth(n), depth(n + extra))
    })
}

// At zero horizons the uninstrumented machine reaches the first request.
// Check the observed pulses and the fresh execution independently.
fn replay(pool: &Pool, cursor: usize, recording: &Recording, source_view: bool) -> String {
    let cursor = depth(cursor);
    let mut text = histories(pool, &recording.addresses);
    writeln!(
        text,
        "saved0 = beginAt depth wire send rho zero zero zero {cursor} tape initial"
    )
    .unwrap();
    for (prev, w) in recording.windows.iter().enumerate() {
        let j = prev + 1;
        let (r, s) = (depth(w.old.replies), depth(w.end.replies));
        let (t, v) = (depth(w.old.reads), depth(w.end.reads));
        let (d, e) = (depth(w.old.commands), depth(w.end.commands));
        let replies = budget(w.old.replies, w.end.replies);
        let loads = budget(w.old.reads, w.end.reads);
        let commands = budget(w.old.commands, w.end.commands);
        writeln!(
            text,
            "\nsaved{j} : checkpoint depth = {}\n\
            log{j} : visits depth = {}\n\
            index{j} = {}\n\
            sample{j} : sample depth = recorded index{j} saved{j} log{j}\n\
            trace{j} : traceAt depth wire send rho {r} {s} {t} {v}
              {replies} {loads} (leftover {d} {e} {commands}) saved{prev} log{j} index{j} saved{j} =
              <refl (sample depth) sample{j},
              <refl (sample depth) sample{j},refl (sample depth) (recorded index{j} saved{j} noVisits)>>\n\
            law{j} : eq (checkpoint depth)
              (beginAt depth wire send rho {s} {v} {e} {cursor} tape initial) saved{j} =
              refl (checkpoint depth) saved{j}",
            w.point,
            visits(pool, &w.probes),
            depth(w.scanned)
        )
        .unwrap();
        if source_view {
            writeln!(
                text,
                "\n%check refl view (checkpointView depth saved{j}) : eq view
                  (sourceStream depth (poll depth wire {s}) send rho {v} {e} {cursor} tree suffix initial)
                  (checkpointView depth saved{j})"
            )
            .unwrap();
        }
    }
    text
}

#[path = "resumption/coherence.rs"]
mod coherence;

#[path = "resumption/compiler.rs"]
mod compiler;

#[path = "resumption/shared.rs"]
mod shared;

// Pulse one commits a self-loop. Pulse two's stop must never replace it.
// The very same instruction and address are visited on the second lap,
// but the first successful read has changed the request history.
const REVISIT: &str = r#"
%import caller
%import resumption
%import probe_trace
%import pulse
%open caller
%open resumption
%open probe_trace
%open pulse
%use foundation
one = tick zero
two = tick one
three = tick two
rho : env = i => i
again : generator depth = t p => case t of
  zero => await
  tick u => case u of
    zero => segment (load_op 3 halt) p
    tick v => stop
feed : pulses = t h i => case h of
  start => case t of
    zero => waiting
    tick _ => supplied
  snoc past j => discardHistory past gate
      (case t of
        zero => supplied
        tick _ => waiting
      )
"#;

struct Repeat {
    body: [Op; 1],
}

impl Client for Repeat {
    fn reply(&self, t: usize, p: usize) -> Option<Reply<'_>> {
        match t {
            0 => None,
            1 => Some(Reply::Segment(&self.body, p)),
            _ => Some(Reply::Stop),
        }
    }
    fn supplied(&self, t: usize, h: &[Word], _: Word) -> bool {
        (t == 0) != h.is_empty()
    }
    fn read(&self, _: &mut Pool, i: Word) -> Word {
        i
    }
}

fn laps(pool: &mut Pool, clocks: &[(usize, usize, usize)]) -> Recording {
    let client = Repeat {
        body: [Load(Word::small(3))],
    };
    record(Session::new(pool, &client, &[], 3, vec![], vec![]), clocks)
}

#[test]
fn unread_pulses_are_local_to_one_request() {
    let mut pool = Pool::new();
    let recording = laps(
        &mut pool,
        &[
            (1, 1, 2),
            (1, 1, 2),
            (3, 1, 2),
            (3, 1, 2),
            (3, 2, 2),
            (3, 2, 3),
        ],
    );
    let source = format!(
        "%import counter_machine\n\
        %open counter_machine\n\
        %import pulse_resume\n\
        %open pulse_resume\n\
        {REVISIT}\n\
        wire = again\n\
        send = feed\n\
        initial = ready empty start\n\
        tape = halt\n\
        {}\n\
        %check sameHorizon (command depth) await (commit depth) (d => again d three) one (sameBudget one) :
          eq (command depth) (newReplies depth again three (leftover one one (sameBudget one)) one) await\n\
        rom = cells (load_op 3 halt)\n\
        %check scanPC rom feed rho one two (nextBudget one) one zero initial :
          eq pause (retryPC rom feed rho one two (nextBudget one) (pausedAt zero zero empty start))
          (reached (ready (push 3 empty) (snoc start 3)))",
        replay(&pool, 3, &recording, false)
    );
    check(&source).unwrap_or_else(|e| panic!("{e}\n{source}"));
}

// Import the general proofs once. The ordinary log checks above keep
// their usual budget. Extract the constructive witness for a resumed
// load followed by a second visit to the same caller.
#[test]
fn totality_reconstructs_the_native_log_and_bounds_its_length() {
    let mut pool = Pool::new();
    let recording = laps(&mut pool, &[(1, 1, 2), (3, 1, 2), (3, 2, 2)]);
    let calls = &recording.windows[2].probes;
    let entries = depth(calls.len());
    let pulses = depth(
        calls
            .iter()
            .filter(|p| !matches!(p, Probe::Fetch(..)))
            .count(),
    );
    let source = |cap: &str| {
        format!(
            "%import probe_window\n\
            %open probe_window\n\
            %import probe_cost\n\
            %open probe_cost\n\
            %import probe_total\n\
            %open probe_total\n\
            {REVISIT}\n\
            wire = again\n\
            send = feed\n\
            initial = ready empty start\n\
            tape = halt\n\
            {}\n\
            result : eq (checkpoint depth)
              (beginAt depth wire send rho three two two three tape initial) saved3 =
              traceBounds depth wire send rho three three one two two two
              (sameBudget three) (nextBudget one) (sameBudget two) three tape initial
              saved2 log3 index3 saved3 law2 trace3\n\
            witness = traceTotal depth wire send rho three three one two
              (sameBudget three) (nextBudget one) zero saved2\n\
            rebuilt = witness (sample depth) (j x xs valid paid => recorded j x xs)\n\
            same : eq (sample depth) rebuilt sample3 = refl (sample depth) sample3\n\
            pulseLength : eq depth (visitCount depth log3) {pulses} = refl depth {pulses}\n\
            fullLength : eq depth (callbackCount depth log3) {entries} = refl depth {entries}\n\
            # One unread pulse, then a fresh caller and a fresh load.\n\
            allowance = plusDepth one (plusDepth three two)\n\
            allCalls : budget (callbackCount depth log3) (plusDepth allowance allowance) =
              callbackBound depth wire send rho three three one two (sameBudget three)
              (nextBudget one) zero saved2 log3 index3 saved3 trace3\n\
            # Even a checkpoint supplied independently of this provider\n\
            # must consult only its unread interval. Pulse two says stop.\n\
            late = atCaller one three empty start\n\
            lateLog = traceTotal depth wire send rho two three one one
              (nextBudget two) (sameBudget one) zero late (sample depth)
              (j x xs valid paid => recorded j x xs)\n\
            expected : sample depth = recorded zero (finished initial) (asked noVisits two three stop)\n\
            agrees : eq (sample depth) lateLog expected = refl (sample depth) expected\n\
            cap = {cap}\n\
            %query budget (visitCount depth log1) cap",
            replay(&pool, 3, &recording, false)
        )
    };
    // The first window contains exactly one unanswered caller pulse.
    // Lower its bound without altering the checkpoint or any callback.
    let fresh = source("one");
    let short = source("zero");
    let claim = "%check traceBound depth wire send rho zero one zero one
          (fromZero one) (fromZero one) two saved0 log1 index1 saved1 trace1 :
          budget (visitCount depth log1) cap";
    let imports = modules(&fresh).unwrap();
    let checked = imports.checked(3_300_000).unwrap();
    let graph = checked.clone().compile_proof(&fresh, claim).unwrap();
    for proof in [claim, graph.as_str()] {
        assert_eq!(checked.clone().replay(&fresh, proof).unwrap(), 1);
        assert!(checked
            .clone()
            .replay(&short, proof)
            .unwrap_err()
            .contains("type mismatch"));
    }
}

// The direct run has its own events and terminal state. The split run
// first blocks on a call, then on a load, then revisits the same cursor.
// It also includes an unchanged window and a fresh command.
#[test]
fn splitting_the_scan_preserves_every_callback_and_history() {
    let mut pool = Pool::new();
    let split = laps(
        &mut pool,
        &[(1, 1, 2), (3, 1, 2), (3, 2, 2), (3, 2, 2), (3, 2, 3)],
    );
    let direct = laps(&mut pool, &[(3, 2, 2)]);
    assert!(split.addresses.starts_with(&direct.addresses));
    let whole = &direct.windows[0];
    let source = |seed: &str| {
        format!(
            "%import probe_history\n\
            %open probe_history\n\
            %import probe_grow\n\
            %open probe_grow\n\
            %import probe_partition\n\
            %open probe_partition\n\
            {REVISIT}\n\
            wire = again\n\
            send = feed\n\
            initial = ready empty start\n\
            tape = halt\n\
            {}\n\
            wholePoint : checkpoint depth = {}\n\
            wholeLog : visits depth = {}\n\
            wholeIndex = {}\n\
            wholeSample : sample depth = recorded wholeIndex wholePoint wholeLog\n\
            direct : traceAt depth wire send rho zero three zero two (fromZero three)
              (fromZero two) two saved0 wholeLog wholeIndex wholePoint =
              <refl (sample depth) wholeSample,
              <refl (sample depth) wholeSample,
              refl (sample depth) (recorded wholeIndex wholePoint noVisits)>>\n\
            growth = more zero two (fromZero two)\n\
            firstTwo = appendVisits depth log1 log2\n\
            part = partition depth wire send rho zero one three zero one one
              (fromZero one) growth (fromZero one) (sameBudget one) two zero
              saved0 saved1 saved2 log1 log2 index1 index2 trace1 trace2\n\
            together : eq (sample depth)
              (recorded index3 saved3 (appendVisits depth firstTwo log3)) wholeSample =
              partitionUnique depth wire send rho zero three three zero one two
              (fromZero three) (sameBudget three) (fromZero one) (nextBudget one) two zero
              saved0 saved2 saved3 firstTwo log3 index2 index3 part trace3
              wholeLog wholeIndex wholePoint direct\n\
            idle : eq (visits depth) (appendVisits depth log4 log5) log5 =
              partitionVisits depth wire send rho three three three two two two
              (sameBudget three) (sameBudget three) (sameBudget two) (sameBudget two) zero one
              saved3 saved4 saved5 log4 log5 index4 index5 trace4 trace5 log5 index5 saved5 trace5\n\
            incoming = {seed}\n\
            restores : history -> type = h => eq (visits depth) (decoded depth h log5) log5\n\
            %query restores incoming",
            replay(&pool, 3, &split, false),
            whole.point,
            visits(&pool, &whole.probes),
            depth(whole.scanned)
        )
    };
    let good = source("historyAt depth saved4");
    let altered = source("snoc (snoc start 3) 4");
    let claim = "%check traceHistory depth wire send rho three three two two
          (sameBudget three) (sameBudget two) one saved4 log5 index5 saved5 trace5 :
          restores incoming";
    let imports = modules(&good).unwrap();
    let checked = imports.checked(3_900_000).unwrap();
    let graph = checked.clone().compile_proof(&good, claim).unwrap();
    for proof in [claim, graph.as_str()] {
        assert_eq!(checked.clone().replay(&good, proof).unwrap(), 1);
        assert!(checked
            .clone()
            .replay(&altered, proof)
            .unwrap_err()
            .contains("type mismatch"));
    }
}

// Keep the same uninstrumented checkpoint for every mutation. A silent
// pulse is particularly easy to skip without changing that checkpoint.
#[test]
fn replay_binds_the_entire_provider_interaction() {
    let mut pool = Pool::new();
    let recording = laps(&mut pool, &[(1, 1, 2), (3, 1, 2), (3, 2, 2)]);
    let windows = &recording.windows;
    let source = |prior: &str, w: &Window| {
        let old = w.old;
        let end = w.end;
        format!(
            "{REVISIT}\n\
            {}\n\
            prior : checkpoint depth = {prior}\n\
            actual : checkpoint depth = {}\n\
            offset = {}\n\
            observed : visits depth = {}\n\
            report : sample depth = recorded offset actual observed\n\
            accepts : visits depth -> depth -> type = log j =>
              traceAt depth again feed rho {} {} {} {}
              {} {} {} prior log j actual\n\
            %query accepts observed offset",
            histories(&pool, &recording.addresses),
            w.point,
            depth(w.scanned),
            visits(&pool, &w.probes),
            depth(old.replies),
            depth(end.replies),
            depth(old.reads),
            depth(end.reads),
            budget(old.replies, end.replies),
            budget(old.reads, end.reads),
            depth(end.commands - old.commands)
        )
    };
    let claim = "%check <refl (sample depth) report,
          <refl (sample depth) report,refl (sample depth) (recorded offset actual noVisits)>> :
          accepts observed offset";
    let initial = "atCaller zero three empty start";
    let imports = modules(&source(initial, &windows[0])).unwrap();
    let checked = imports.checked(1_000_000).unwrap();
    let discriminate = |prior: &str, valid: &Window, altered: &[Window]| {
        let fresh = source(prior, valid);
        let graph = checked.clone().compile_proof(&fresh, claim).unwrap();
        for proof in [claim, graph.as_str()] {
            assert_eq!(checked.clone().replay(&fresh, proof).unwrap(), 1);
            for wrong in altered {
                assert!(checked
                    .clone()
                    .replay(&source(prior, wrong), proof)
                    .unwrap_err()
                    .contains("type mismatch"));
            }
        }
    };
    let [caller, load, again] = windows.as_slice() else {
        unreachable!()
    };
    let mut premature = caller.clone();
    premature.probes.clear();
    premature.scanned = 0;
    let mut bad_cursor = caller.clone();
    let [Probe::Call(_, cursor, _)] = bad_cursor.probes.as_mut_slice() else {
        panic!("no unanswered command")
    };
    *cursor += 1;
    discriminate(initial, caller, &[premature, bad_cursor]);

    let mut stale = load.clone();
    stale.scanned = 0;
    let mut replayed = load.clone();
    replayed.probes.splice(0..0, caller.probes.clone());
    let mut successor = load.clone();
    let Some(Probe::Call(_, _, Answer::Segment(_, next))) = successor.probes.first_mut() else {
        panic!("expected an issued segment")
    };
    *next += 1;
    discriminate(&caller.point, load, &[stale, replayed, successor]);

    let mut reordered = again.clone();
    reordered.probes.swap(0, 1);
    let mut history = again.clone();
    let prior = history
        .probes
        .iter_mut()
        .find_map(|p| match p {
            Probe::Read(_, h @ ObservedHistory::Prefix(1), _, _) => Some(h),
            _ => None,
        })
        .expect("same cursor should receive a new read history");
    *prior = ObservedHistory::Literal(vec![Word::small(4)].into_boxed_slice());
    let mut fetched = again.clone();
    let Some(Probe::Fetch(_, value)) = fetched.probes.last_mut() else {
        panic!("expected a successful fetch")
    };
    *value = Word::small(4);
    discriminate(&load.point, again, &[reordered, history, fetched]);
}

#[test]
fn scanned_offset_requires_the_original_history() {
    let source = |prior: &str| {
        format!(
            "{REVISIT}\n\
            prior = {prior}\n\
            resumed : history -> type = h =>
              eq gate (newReads feed h 3 one one) (seen feed two h 3)\n\
            %query resumed prior"
        )
    };
    let fresh = source("start");
    let stale = source("snoc start 3");
    let claim = "%check readsSince feed prior 3 one two (nextBudget one)
          (refl gate waiting) : resumed prior";
    let imports = modules(&fresh).unwrap();
    let checked = imports.checked(1_000_000).unwrap();
    let graph = checked.clone().compile_proof(&fresh, claim).unwrap();
    for proof in [claim, graph.as_str()] {
        assert_eq!(checked.clone().replay(&fresh, proof).unwrap(), 1);
        assert!(checked
            .clone()
            .replay(&stale, proof)
            .unwrap_err()
            .contains("type mismatch"));
    }
}
