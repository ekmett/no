//! Experimental evaluator for Caller.no. The native state is checked as
//! data against the actual No machine and source expression at each pause.
use no_core::{
    lf::Kernel,
    lf_parse::{Modules, Parser},
    number::{Pool, Word},
};
use std::fmt::Write;

#[derive(Clone, Copy)]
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

struct Machine<'a> {
    pool: &'a mut Pool,
    client: &'a dyn Client,
    phase: Phase<'a>,
    cursor: usize,
    left: usize,
    // Pulses already tested for the outstanding load or caller request.
    scanned: usize,
    limits: Limits,
    stack: Vec<Word>,
    history: Vec<Word>,
}

impl<'a> Machine<'a> {
    fn new(
        pool: &'a mut Pool,
        client: &'a dyn Client,
        program: &'a [Op],
        cursor: usize,
        stack: Vec<Word>,
        history: Vec<Word>,
    ) -> Self {
        Self {
            pool,
            client,
            phase: Phase::Live(program),
            cursor,
            left: 0,
            scanned: 0,
            limits: Limits::default(),
            stack,
            history,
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
                    if !unseen.any(|t| self.client.supplied(t, &self.history, i)) {
                        self.scanned = to.reads;
                        return;
                    }
                    self.stack.push(self.client.read(self.pool, i));
                    self.history.push(i);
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
    events: std::cell::RefCell<Vec<String>>,
}

impl Example {
    fn new(offset: Word) -> Self {
        let w = Word::small;
        Self {
            offset,
            first: [Load(w(1))],
            second: [Push(w(5)), Load(w(5))],
            events: Default::default(),
        }
    }
}

impl Client for Example {
    fn reply(&self, pulse: usize, cursor: usize) -> Option<Reply<'_>> {
        let command = match (pulse, cursor) {
            (_, 0) => Reply::Stop,
            (0, 1) => {
                self.events.borrow_mut().push("await".into());
                return None;
            }
            (_, 1) => Reply::Segment(&self.second, 0),
            (0, _) => Reply::Segment(&self.first, 1),
            _ => Reply::Stop,
        };
        self.events.borrow_mut().push(format!("issue {cursor}"));
        Some(command)
    }

    fn supplied(&self, pulse: usize, history: &[Word], _: Word) -> bool {
        let yes = (pulse == 0) == history.is_empty();
        if !yes {
            self.events.borrow_mut().push("blocked".into());
        }
        yes
    }

    fn read(&self, pool: &mut Pool, mut address: Word) -> Word {
        self.events
            .borrow_mut()
            .push(format!("load {}", pool.show(address)));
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

impl Machine<'_> {
    fn stack_term(&self) -> String {
        self.stack.iter().fold("empty".into(), |s, &x| {
            format!("(push {} {s})", self.pool.show(x))
        })
    }

    fn history_term(&self) -> String {
        self.history.iter().fold("start".into(), |h, &i| {
            format!("(snoc {h} {})", self.pool.show(i))
        })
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

fn run(
    expression: &str,
    prefix: &[Op],
    suffix: &[Op],
    stack: Vec<Word>,
    history: Vec<Word>,
    offset: &str,
    clocks: &[(usize, usize, usize)],
) -> Vec<String> {
    let mut pool = Pool::new();
    let client = Example::new(pool.integer(offset));
    let program = [prefix, suffix].concat();
    let mut source = format!(
        "{SESSION}
        rho : env = i => add i {offset}.
        tree = {expression}.
        suffix = {}.
        tape = {}.
        %check refl code tape : eq code (compile tree suffix) tape.",
        code(&pool, suffix),
        code(&pool, &program)
    );
    let mut machine = Machine::new(&mut pool, &client, &program, 2, stack, history);
    writeln!(
        source,
        "initial = ready {} {}.",
        machine.stack_term(),
        machine.history_term()
    )
    .unwrap();
    for (j, &(replies, reads, commands)) in clocks.iter().enumerate() {
        let extra = commands - machine.limits.commands;
        machine.advance(Limits {
            replies,
            reads,
            commands,
        });
        let (r, t, d) = (depth(replies), depth(reads), depth(commands));
        writeln!(
            source,
            "
          saved{j} : checkpoint depth = {}.
          %check refl (checkpoint depth) saved{j} : eq (checkpoint depth)
            (beginAt depth wire send rho {r} {t} {d} two tape initial) saved{j}.
          %check refl view (checkpointView depth saved{j}) : eq view
            (sourceStream depth (poll depth wire {r}) send rho {t} {d} two tree suffix initial)
            (checkpointView depth saved{j}).",
            machine.checkpoint()
        )
        .unwrap();
        if j > 0 {
            writeln!(
                source,
                "
              %check refl (checkpoint depth) saved{j} : eq (checkpoint depth)
                (resumeAt depth wire send rho {r} {t} {} saved{}) saved{j}.",
                depth(extra),
                j - 1
            )
            .unwrap();
        }
    }
    check(&source).unwrap_or_else(|e| panic!("{e}\n{source}"));
    client.events.into_inner()
}

#[test]
fn issued_segment_retries_only_its_blocked_load() {
    let w = Word::small;
    let events = run(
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
    assert_eq!(
        events,
        ["issue 2", "load 1", "await", "issue 1", "blocked", "load 5", "issue 0"]
    );
}

#[test]
fn open_addition_and_fault_preserve_ordered_reads() {
    let w = Word::small;
    for i in [1, 3] {
        let events = run(
            &format!("openTree {i}"),
            &[Load(w(i)), Push(w(7)), Load(w(1)), Add, Add],
            &[Add, Load(w(5))],
            vec![],
            vec![],
            &"9".repeat(95),
            &[(0, 0, 1), (1, 1, 1), (1, 2, 3), (2, 3, 4)],
        );
        assert_eq!(
            events,
            [format!("load {i}"), "blocked".into(), "load 1".into()]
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
    machine.advance(Limits {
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

    machine.advance(Limits {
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
    machine.advance(Limits {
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
    let resume = format!(
        "%import PulseResume. %open PulseResume.
      {memory}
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
%import CounterMachine.
%import Pulse.
%import PulseResume.
%open Caller.
%open resumption.
%open CounterMachine.
%open Pulse.
%open PulseResume.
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

#[test]
fn unread_pulses_are_local_to_one_request() {
    #[derive(Debug, PartialEq)]
    enum Probe {
        Request(usize, usize),
        Read(usize, usize, Vec<usize>),
    }
    struct Repeat {
        probes: std::cell::RefCell<Vec<Probe>>,
        body: [Op; 1],
    }
    impl Client for Repeat {
        fn reply(&self, t: usize, p: usize) -> Option<Reply<'_>> {
            self.probes.borrow_mut().push(Probe::Request(t, p));
            match t {
                0 => None,
                1 => Some(Reply::Segment(&self.body, p)),
                _ => Some(Reply::Stop),
            }
        }
        fn supplied(&self, t: usize, h: &[Word], i: Word) -> bool {
            let prior = h.iter().map(|w| w.index_value().unwrap()).collect();
            self.probes
                .borrow_mut()
                .push(Probe::Read(t, i.index_value().unwrap(), prior));
            (t == 0) != h.is_empty()
        }
        fn read(&self, _: &mut Pool, i: Word) -> Word {
            i
        }
    }

    let client = Repeat {
        probes: Default::default(),
        body: [Load(Word::small(3))],
    };
    let mut pool = Pool::new();
    let mut m = Machine::new(&mut pool, &client, &[], 3, vec![], vec![]);
    let mut bound = Limits {
        replies: 1,
        reads: 1,
        commands: 2,
    };
    m.advance(bound);
    let command = m.checkpoint();
    m.advance(bound);
    assert_eq!(m.scanned, 1);
    assert_eq!(m.checkpoint(), command);
    assert_eq!(client.probes.borrow().len(), 1);

    bound.replies = 3;
    m.advance(bound);
    let blocked = m.checkpoint();
    m.advance(bound);
    assert_eq!(m.scanned, 1);
    assert_eq!(m.checkpoint(), blocked);
    assert_eq!(client.probes.borrow().len(), 3);

    bound.reads = 2;
    m.advance(bound);
    let after = m.checkpoint();
    assert_eq!(m.scanned, 0);
    bound.commands = 3;
    m.advance(bound);
    let next = m.checkpoint();
    use Probe::{Read, Request};
    assert_eq!(
        *client.probes.borrow(),
        [
            Request(0, 3),
            Request(1, 3),
            Read(0, 3, vec![]),
            Read(1, 3, vec![]),
            Request(0, 3),
            Request(1, 3),
            Read(0, 3, vec![3]),
            Request(0, 3),
            Request(1, 3),
            Read(0, 3, vec![3, 3]),
        ]
    );

    let source = format!(
        "{REVISIT}
      initial = ready empty start.
      unanswered : checkpoint depth = {command}.
      loading : checkpoint depth = {blocked}.
      boundary : checkpoint depth = {after}.
      following : checkpoint depth = {next}.
      step = more zero two (fromZero two).
      %check sameHorizon (command depth) await (commit depth) (d => again d three) one (sameBudget one) :
        eq (command depth) (newReplies depth again three (leftover one one (sameBudget one)) one) await.
      %check scanBounds depth again feed rho one three one one two two
          step (sameBudget one) (sameBudget two) three halt initial :
        eq (checkpoint depth) (retryWindow depth unanswered again feed rho one three one one
          step (sameBudget one) zero) loading.
      %check scanBounds depth again feed rho three three one two two two
          (sameBudget three) (nextBudget one) (sameBudget two) three halt initial :
        eq (checkpoint depth) (retryWindow depth loading again feed rho three three one two
          (sameBudget three) (nextBudget one) zero) boundary.
      %check scanBounds depth again feed rho three three two two two three
          (sameBudget three) (sameBudget two) (nextBudget two) three halt initial :
        eq (checkpoint depth) (retryWindow depth boundary again feed rho three three two two
          (sameBudget three) (sameBudget two) one) following.
      rom = cells (load_op 3 halt).
      %check scanPC rom feed rho one two (nextBudget one) one zero initial :
        eq pause (retryPC rom feed rho one two (nextBudget one) (pausedAt zero zero empty start))
          (reached (ready (push 3 empty) (snoc start 3)))."
    );
    check(&source).unwrap();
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
