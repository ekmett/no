//! Experimental evaluator for Caller.no. Each native advance produces a
//! record of the provider calls, first unread pulse and checkpoint. No
//! replays the log and compares compiled runs to source observations.
use no_core::{
    lf::Kernel,
    lf_parse::{Modules, Parser},
    number::{Pool, Word},
};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Push(Word),
    Load(Word),
    Add,
}
use Op::*;

// Silence leaves a request unanswered. The first reply to each cursor
// commits both the segment and its successor.
enum Reply<'a> {
    Stop,
    Segment(&'a [Op], usize),
}

trait Client {
    fn reply(&self, pulse: usize, cursor: usize) -> Option<Reply<'_>>;
    fn supplied(&self, pulse: usize, history: &[Word], address: Word) -> bool;
    fn read(&self, pool: &mut Pool, address: Word) -> Word;
}

enum Phase<'a> {
    Live(&'a [Op]),
    Stopped,
    Fault,
}

#[derive(Clone, Copy, Default)]
struct Limits {
    replies: usize,
    reads: usize,
    commands: usize,
}

struct Machine<'a, C: Client> {
    pool: &'a mut Pool,
    client: callbacks::Tracked<'a, C>,
    phase: Phase<'a>,
    cursor: usize,
    left: usize,
    // Pulses already tested for the outstanding load or caller request.
    scanned: usize,
    limits: Limits,
    stack: Vec<Word>,
}

impl<'a, C: Client> Machine<'a, C> {
    fn new(
        pool: &'a mut Pool,
        client: &'a C,
        program: &'a [Op],
        cursor: usize,
        stack: Vec<Word>,
        history: Vec<Word>,
    ) -> Self {
        Self {
            pool,
            client: callbacks::Tracked::new(client, history),
            phase: Phase::Live(program),
            cursor,
            left: 0,
            scanned: 0,
            limits: Limits::default(),
            stack,
        }
    }

    // Live code always starts at the next instruction. An empty slice
    // means halt, at which point the next command may be requested.
    fn advance(&mut self, to: Limits) {
        let old = self.limits;
        assert!(old.replies <= to.replies && old.reads <= to.reads && old.commands <= to.commands);
        self.left += to.commands - old.commands;
        self.limits = to;
        while let Phase::Live(code) = self.phase {
            let Some((&op, rest)) = code.split_first() else {
                if self.left == 0 {
                    return;
                }
                let mut unseen = std::mem::take(&mut self.scanned)..to.replies;
                match unseen.find_map(|t| self.client.reply(t, self.cursor)) {
                    None => {
                        self.scanned = to.replies;
                        return;
                    }
                    Some(Reply::Stop) => self.phase = Phase::Stopped,
                    Some(Reply::Segment(body, next)) => {
                        self.left -= 1;
                        self.cursor = next;
                        self.phase = Phase::Live(body);
                    }
                }
                continue;
            };
            match op {
                Push(x) => self.stack.push(x),
                Load(i) => {
                    let mut unseen = std::mem::take(&mut self.scanned)..to.reads;
                    if !unseen.any(|t| self.client.supplied(t, i)) {
                        self.scanned = to.reads;
                        return;
                    }
                    self.stack.push(self.client.read(self.pool, i));
                }
                Add => {
                    let Some(y) = self.stack.pop() else {
                        self.phase = Phase::Fault;
                        return;
                    };
                    let Some(x) = self.stack.last_mut() else {
                        self.phase = Phase::Fault;
                        return;
                    };
                    self.pool.add(x, y);
                }
            }
            self.phase = Phase::Live(rest);
        }
    }
}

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
%import Caller.
%import resumption.
%open Caller.
%open resumption.
%use foundation.
one = tick zero.
two = tick one.
openTree : nat -> expr = i => bin (var i) (bin (num 7) (var 1)).
send : pulses = t h i => case h of
  | start => case t of | zero => supplied | tick n => waiting end
  | snoc prev j => discardHistory prev gate
      (case t of | zero => waiting | tick n => supplied end)
end.
wire : generator depth = t p => case p of
  | zero => stop
  | tick q => case q of
    | zero => case t of
      | zero => await
      | tick n => segment (push_op 5 (load_op 5 halt)) zero
    end
    | tick r => case t of
      | zero => segment (load_op 1 halt) one
      | tick n => stop
    end
  end
end.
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
    ops.iter().rev().fold("halt".into(), |k, op| match *op {
        Push(n) => format!("(push_op {} {k})", pool.show(n)),
        Load(i) => format!("(load_op {} {k})", pool.show(i)),
        Add => format!("(add_op {k})"),
    })
}

impl<C: Client> Machine<'_, C> {
    fn stack_term(&self) -> String {
        self.stack.iter().fold("empty".into(), |s, &x| {
            format!("(push {} {s})", self.pool.show(x))
        })
    }

    fn history_term(&self) -> String {
        history(self.pool, self.client.history())
    }

    fn checkpoint(&self) -> String {
        let h = self.history_term();
        let (d, p, s) = (depth(self.left), depth(self.cursor), self.stack_term());
        match self.phase {
            Phase::Stopped => format!("finished (ready {s} {h})"),
            Phase::Fault => format!("finished (underflow {h})"),
            Phase::Live([]) => format!("atCaller {d} {p} {s} {h}"),
            Phase::Live([Load(i), k @ ..]) => format!(
                "atLoad {d} {p} {} {} {s} {h}",
                self.pool.show(*i),
                code(self.pool, k)
            ),
            Phase::Live(_) => panic!("stopped between nonblocking instructions"),
        }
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

#[derive(Clone)]
struct Window {
    old: Limits,
    end: Limits,
    probes: Vec<Probe>,
    scanned: usize,
    point: String,
}

struct Recording {
    addresses: Vec<Word>,
    windows: Vec<Window>,
}

#[path = "resumption/callbacks.rs"]
mod callbacks;

impl<C: Client> Machine<'_, C> {
    fn capture(&mut self, end: Limits) {
        let old = self.limits;
        self.advance(end);
        self.client.pause(old, end, self.scanned, self.checkpoint());
    }

    fn windows(mut self, clocks: &[(usize, usize, usize)]) -> Recording {
        for &(replies, reads, commands) in clocks {
            self.capture(Limits {
                replies,
                reads,
                commands,
            });
        }
        self.client.finish()
    }
}

fn history(pool: &Pool, entries: &[Word]) -> String {
    let mut h = "(snoc ".repeat(entries.len());
    h.push_str("start");
    for &i in entries {
        write!(h, " {})", pool.show(i)).unwrap();
    }
    h
}

impl Recording {
    // Give each history a shared name in the No source too. Pulse keys
    // and returned values are retained even when a caller repeats.
    fn histories(&self, pool: &Pool) -> String {
        let mut text = String::from("history0 = start.\n");
        for (n, &i) in self.addresses.iter().enumerate() {
            writeln!(text, "history{} = snoc history{n} {}.", n + 1, pool.show(i)).unwrap();
        }
        text
    }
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
                    ObservedHistory::Literal(entries) => history(pool, entries),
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
    let mut text = recording.histories(pool);
    writeln!(
        text,
        "saved0 = beginAt depth wire send rho zero zero zero {cursor} tape initial."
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
            "
          saved{j} : checkpoint depth = {}.
          log{j} : visits depth = {}.
          index{j} = {}.
          sample{j} : sample depth = recorded index{j} saved{j} log{j}.
          trace{j} : traceAt depth wire send rho {r} {s} {t} {v}
            {replies} {loads} (leftover {d} {e} {commands}) saved{prev} log{j} index{j} saved{j} =
            <refl (sample depth) sample{j},
             <refl (sample depth) sample{j},refl (sample depth) (recorded index{j} saved{j} noVisits)>>.
          law{j} : eq (checkpoint depth)
            (beginAt depth wire send rho {s} {v} {e} {cursor} tape initial) saved{j} =
            refl (checkpoint depth) saved{j}.",
            w.point,
            visits(pool, &w.probes),
            depth(w.scanned)
        )
        .unwrap();
        if source_view {
            writeln!(
                text,
                "
              %check refl view (checkpointView depth saved{j}) : eq view
                (sourceStream depth (poll depth wire {s}) send rho {v} {e} {cursor} tree suffix initial)
                (checkpointView depth saved{j})."
            )
            .unwrap();
        }
    }
    text
}

fn run(
    expression: &str,
    prefix: &[Op],
    suffix: &[Op],
    stack: Vec<Word>,
    history: Vec<Word>,
    offset: &str,
    clocks: &[(usize, usize, usize)],
) {
    let mut pool = Pool::new();
    let client = Example::new(pool.integer(offset));
    let program = [prefix, suffix].concat();
    let mut source = format!(
        "%import ProbeTrace. %open ProbeTrace.
        {SESSION}
        rho : env = i => add i {offset}.
        tree = {expression}.
        suffix = {}.
        tape = {}.
        %check refl code tape : eq code (compile tree suffix) tape.",
        code(&pool, suffix),
        code(&pool, &program)
    );
    let machine = Machine::new(&mut pool, &client, &program, 2, stack, history);
    writeln!(
        source,
        "initial = ready {} {}.",
        machine.stack_term(),
        machine.history_term()
    )
    .unwrap();
    let recording = machine.windows(clocks);
    source.push_str(&replay(&pool, 2, &recording, true));
    check(&source).unwrap_or_else(|e| panic!("{e}\n{source}"));
}

#[test]
fn issued_segment_retries_only_its_blocked_load() {
    let w = Word::small;
    run(
        "num 7",
        &[Push(w(7))],
        &[],
        vec![w(99)],
        vec![],
        "20",
        &[
            (0, 0, 0),
            (1, 0, 1),
            (1, 1, 1),
            (1, 1, 2),
            (1, 1, 3),
            (2, 1, 3),
            (3, 1, 3),
            (3, 2, 3),
            (4, 3, 4),
        ],
    );
}

#[test]
fn open_addition_and_fault_preserve_ordered_reads() {
    let w = Word::small;
    for i in [1, 3] {
        run(
            &format!("openTree {i}"),
            &[Load(w(i)), Push(w(7)), Load(w(1)), Add, Add],
            &[Add, Load(w(5))],
            vec![],
            vec![],
            &"9".repeat(95),
            &[(0, 0, 1), (1, 1, 1), (1, 2, 3), (2, 3, 4)],
        );
    }
}

#[test]
fn open_addition_extends_the_callers_stack_and_history() {
    let w = Word::small;
    run(
        "openTree 8",
        &[Load(w(8)), Push(w(7)), Load(w(1)), Add, Add],
        &[Add],
        vec![w(17), w(99)],
        vec![w(13)],
        &"9".repeat(95),
        &[(0, 1, 0), (0, 2, 0), (0, 2, 1)],
    );
}

#[test]
fn program_counter_inside_a_larger_store() {
    // Entering from address zero would fault. Running past the end of
    // the chosen slice would issue an extra load of address 99.
    let w = Word::small;
    let base = [
        Add,
        Add,
        Load(w(3)),
        Push(w(7)),
        Load(w(1)),
        Add,
        Add,
        Load(w(99)),
    ];
    let end = base.len() - 1;
    let mut pool = Pool::new();
    let client = Example::new(w(20));
    let mut machine = Machine::new(&mut pool, &client, &base[2..end], 2, vec![w(99)], vec![]);
    machine.capture(Limits {
        replies: 1,
        reads: 1,
        commands: 0,
    });
    let Phase::Live(rest @ [Load(_), tail @ ..]) = machine.phase else {
        panic!("expected a blocked load");
    };
    let pc = end - rest.len();
    assert!(std::ptr::eq(rest, &base[pc..end]));
    let stopped = |pc| {
        format!(
            "pausedAt {} {} {} {}",
            depth(pc),
            depth(tail.len()),
            machine.stack_term(),
            machine.history_term()
        )
    };
    let paused = stopped(pc);
    let stale = stopped(2);
    let saved = machine.checkpoint();

    machine.capture(Limits {
        replies: 2,
        reads: 2,
        commands: 0,
    });
    assert!(matches!(machine.phase, Phase::Live([])));
    let done = format!(
        "reached (ready {} {})",
        machine.stack_term(),
        machine.history_term()
    );
    machine.capture(Limits {
        replies: 2,
        reads: 2,
        commands: 1,
    });
    let memory = format!(
        "%import CounterMachine. %open CounterMachine.
      {SESSION}
      rho : env = i => add i 20.
      base = {}.
      before = {}.
      tape = compile (openTree 3) halt.
      trailer = {}.
      rom = cells base.
      initial = ready (push 99 empty) start.
      done = {done}.",
        code(machine.pool, &base),
        code(machine.pool, &base[..2]),
        code(machine.pool, &base[end..]),
    );
    let source = |point: &str| {
        format!(
            "%import ProgramCounter. %open ProgramCounter.
      {memory}
      layout = alignBlock before tape trailer.
      point = {point}.
      %check runBound rom (seen send one) rho (extent tape) two initial :
        withinPC two (extent tape) point.
      %check resumeBound rom (seen send two) rho two (extent tape) point
          (runBound rom (seen send one) rho (extent tape) two initial) :
        withinPC two (extent tape) done.
      %check sliceOK depth zero two (seen send one) rho
          (runCaller depth (poll depth wire one) (seen send one) rho zero two)
          rom two (extent tape) tape layout initial :
        representsPC depth rom zero two
          (runCaller depth (poll depth wire one) (seen send one) rho zero two)
          point ({saved}).
      %check replayPC depth wire send rho one two one two zero one
          (nextBudget one) (nextBudget one) (fromZero one)
          two rom two (extent tape) tape initial layout :
        representsPC depth rom one two
          (runCaller depth (poll depth wire two) (seen send two) rho one two)
          done ({}).
      %check refl pause (invalidFetch (extent base) initial) : eq pause
        (runPC rom available rho (extent base) one initial) (invalidFetch (extent base) initial).",
            machine.checkpoint()
        )
    };
    check(&source(&paused)).unwrap();
    assert!(check(&source(&stale))
        .unwrap_err()
        .contains("type mismatch"));
    let recording = machine.client.finish();
    let transcript = replay(&pool, 2, &recording, false);
    let resume = format!(
        "%import PulseResume. %open PulseResume.
      %import ProbeTrace. %open ProbeTrace.
      {memory}
      {transcript}
      %check scanPC rom send rho one two (nextBudget one) {} two initial :
        eq pause (retryPC rom send rho one two (nextBudget one) ({paused})) done.",
        depth(end - 2)
    );
    check(&resume).unwrap();
}

// Pulse one commits a self-loop. Pulse two's stop must never replace it.
// The very same instruction and address are visited on the second lap,
// but the first successful read has changed the request history.
const REVISIT: &str = r#"
%import Caller.
%import resumption.
%import ProbeTrace.
%import Pulse.
%open Caller.
%open resumption.
%open ProbeTrace.
%open Pulse.
%use foundation.
one = tick zero.
two = tick one.
three = tick two.
rho : env = i => i.
again : generator depth = t p => case t of
  | zero => await
  | tick u => case u of
    | zero => segment (load_op 3 halt) p
    | tick v => stop
  end
end.
feed : pulses = t h i => case h of
  | start => case t of | zero => waiting | tick _ => supplied end
  | snoc past j => discardHistory past gate
      (case t of | zero => supplied | tick _ => waiting end)
end.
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
    Machine::new(pool, &client, &[], 3, vec![], vec![]).windows(clocks)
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
        "%import CounterMachine. %open CounterMachine.
      %import PulseResume. %open PulseResume.
      {REVISIT}
      wire = again.
      send = feed.
      initial = ready empty start.
      tape = halt.
      {}
      %check sameHorizon (command depth) await (commit depth) (d => again d three) one (sameBudget one) :
        eq (command depth) (newReplies depth again three (leftover one one (sameBudget one)) one) await.
      rom = cells (load_op 3 halt).
      %check scanPC rom feed rho one two (nextBudget one) one zero initial :
        eq pause (retryPC rom feed rho one two (nextBudget one) (pausedAt zero zero empty start))
          (reached (ready (push 3 empty) (snoc start 3))).",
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
            "%import ProbeWindow. %open ProbeWindow.
        %import ProbeCost. %open ProbeCost.
        %import ProbeTotal. %open ProbeTotal.
        {REVISIT}
        wire = again.
        send = feed.
        initial = ready empty start.
        tape = halt.
        {}
        result : eq (checkpoint depth)
            (beginAt depth wire send rho three two two three tape initial) saved3 =
          traceBounds depth wire send rho three three one two two two
            (sameBudget three) (nextBudget one) (sameBudget two) three tape initial
            saved2 log3 index3 saved3 law2 trace3.
        witness = traceTotal depth wire send rho three three one two
          (sameBudget three) (nextBudget one) zero saved2.
        rebuilt = witness (sample depth) (j x xs valid paid => recorded j x xs).
        same : eq (sample depth) rebuilt sample3 = refl (sample depth) sample3.
        pulseLength : eq depth (visitCount depth log3) {pulses} = refl depth {pulses}.
        fullLength : eq depth (callbackCount depth log3) {entries} = refl depth {entries}.
        # One unread pulse, then a fresh caller and a fresh load.
        allowance = plusDepth one (plusDepth three two).
        allCalls : budget (callbackCount depth log3) (plusDepth allowance allowance) =
          callbackBound depth wire send rho three three one two (sameBudget three)
            (nextBudget one) zero saved2 log3 index3 saved3 trace3.

        # Even a checkpoint supplied independently of this provider
        # must consult only its unread interval. Pulse two says stop.
        late = atCaller one three empty start.
        lateLog = traceTotal depth wire send rho two three one one
          (nextBudget two) (sameBudget one) zero late (sample depth)
          (j x xs valid paid => recorded j x xs).
        expected : sample depth = recorded zero (finished initial) (asked noVisits two three stop).
        agrees : eq (sample depth) lateLog expected = refl (sample depth) expected.
        cap = {cap}.
        %query budget (visitCount depth log1) cap.",
            replay(&pool, 3, &recording, false)
        )
    };
    // The first window contains exactly one unanswered caller pulse.
    // Lower its bound without altering the checkpoint or any callback.
    let fresh = source("one");
    let short = source("zero");
    let claim = "%check traceBound depth wire send rho zero one zero one
        (fromZero one) (fromZero one) two saved0 log1 index1 saved1 trace1 :
        budget (visitCount depth log1) cap.";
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
            "%import ProbeHistory. %open ProbeHistory.
         %import ProbeGrow. %open ProbeGrow.
         %import ProbePartition. %open ProbePartition.
         {REVISIT}
         wire = again.
         send = feed.
         initial = ready empty start.
         tape = halt.
         {}
         wholePoint : checkpoint depth = {}.
         wholeLog : visits depth = {}.
         wholeIndex = {}.
         wholeSample : sample depth = recorded wholeIndex wholePoint wholeLog.
         direct : traceAt depth wire send rho zero three zero two (fromZero three)
           (fromZero two) two saved0 wholeLog wholeIndex wholePoint =
           <refl (sample depth) wholeSample,
            <refl (sample depth) wholeSample,
             refl (sample depth) (recorded wholeIndex wholePoint noVisits)>>.
         growth = more zero two (fromZero two).
         firstTwo = appendVisits depth log1 log2.
         part = partition depth wire send rho zero one three zero one one
           (fromZero one) growth (fromZero one) (sameBudget one) two zero
           saved0 saved1 saved2 log1 log2 index1 index2 trace1 trace2.
         together : eq (sample depth)
           (recorded index3 saved3 (appendVisits depth firstTwo log3)) wholeSample =
           partitionUnique depth wire send rho zero three three zero one two
             (fromZero three) (sameBudget three) (fromZero one) (nextBudget one) two zero
             saved0 saved2 saved3 firstTwo log3 index2 index3 part trace3
             wholeLog wholeIndex wholePoint direct.
         idle : eq (visits depth) (appendVisits depth log4 log5) log5 =
           partitionVisits depth wire send rho three three three two two two
             (sameBudget three) (sameBudget three) (sameBudget two) (sameBudget two) zero one
             saved3 saved4 saved5 log4 log5 index4 index5 trace4 trace5 log5 index5 saved5 trace5.
         incoming = {seed}.
         restores : history -> type = h => eq (visits depth) (decoded depth h log5) log5.
         %query restores incoming.",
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
        restores incoming.";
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
            "{REVISIT}
          {}
          prior : checkpoint depth = {prior}.
          actual : checkpoint depth = {}.
          offset = {}.
          observed : visits depth = {}.
          report : sample depth = recorded offset actual observed.
          accepts : visits depth -> depth -> type = log j =>
            traceAt depth again feed rho {} {} {} {}
              {} {} {} prior log j actual.
          %query accepts observed offset.",
            recording.histories(&pool),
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
        accepts observed offset.";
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
            "{REVISIT}
      prior = {prior}.
      resumed : history -> type = h =>
        eq gate (newReads feed h 3 one one) (seen feed two h 3).
      %query resumed prior."
        )
    };
    let fresh = source("start");
    let stale = source("snoc start 3");
    let claim = "%check readsSince feed prior 3 one two (nextBudget one)
        (refl gate waiting) : resumed prior.";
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
