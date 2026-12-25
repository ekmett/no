//! Source quotation walks the guest tree directly. The independent No
//! compiler checks the instructions issued to the production session.
use super::{
    capture, check, checkpoint, code, depth, extend_history, history_term, modules, record, replay,
    stack_term, Example, Probe, Recording, Window, SESSION,
};
use no_runtime::Expr::{Bin, Num, Var};
use no_runtime::Op::{Add, Load, Push};
use no_runtime::{Client, CompileError, Expr, Limits, Op, Pool, Reason, Reply, Session, Word};

fn quote(pool: &Pool, e: &Expr<'_>) -> String {
    match e {
        Num(x) => format!("(num {})", pool.show(*x)),
        Var(i) => format!("(var {})", pool.show(*i)),
        Bin(x, y) => format!("(bin {} {})", quote(pool, x), quote(pool, y)),
    }
}

fn addresses(ops: &[Op]) -> Vec<Word> {
    ops.iter()
        .filter_map(|op| match op {
            Load(i) => Some(*i),
            _ => None,
        })
        .collect()
}

fn run(
    pool: &mut Pool,
    tree: &Expr<'_>,
    suffix: &[Op],
    stack: Vec<Word>,
    history: Vec<Word>,
    offset: Word,
    clocks: &[(usize, usize, usize)],
) {
    let client = Example::new(offset);
    let mut program = Vec::new();
    let range = tree.compile_into(pool, &mut program).unwrap();
    let loads = addresses(&program[range]);
    program.extend_from_slice(suffix);
    let mut source = format!(
        "%import ProbeTrace. %open ProbeTrace.
        {SESSION}
        rho : env = i => add i {}.
        tree = {}.
        suffix = {}.
        tape = {}.
        initial = ready {} {}.
        ordered = {}.
        %check refl code tape : eq code (compile tree suffix) tape.
        %check refl history ordered : eq history (reads tree start) ordered.",
        pool.show(offset),
        quote(pool, tree),
        code(pool, suffix),
        code(pool, &program),
        stack_term(pool, &stack),
        history_term(pool, &history),
        history_term(pool, &loads)
    );
    let prepared = tree.prepare(pool, suffix, program.len()).unwrap();
    assert!(matches!(
        tree.prepare(pool, suffix, program.len() - 1),
        Err(CompileError::InstructionLimit)
    ));
    assert_eq!(prepared.instruction_count(), program.len());
    assert!(prepared.instructions().eq(program.iter().copied()));
    let eager = record(
        Session::new(pool, &client, &program, 2, stack.clone(), history.clone()),
        clocks,
    );
    let recording = record(
        Session::from_prepared(pool, &client, prepared, 2, stack, history),
        clocks,
    );
    assert!(recording == eager);
    source.push_str(&replay(pool, 2, &recording, true));
    check(&source).unwrap_or_else(|e| panic!("{e}\n{source}"));
}

#[test]
fn issued_segment_retries_only_its_blocked_load() {
    let w = Word::small;
    run(
        &mut Pool::new(),
        &Num(w(7)),
        &[],
        vec![w(99)],
        vec![],
        w(20),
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
        let mut pool = Pool::new();
        let offset = pool.integer(&"9".repeat(95));
        run(
            &mut pool,
            &Bin(&Var(w(i)), &Bin(&Num(w(7)), &Var(w(1)))),
            &[Add, Load(w(5))],
            vec![],
            vec![],
            offset,
            &[(0, 0, 1), (1, 1, 1), (1, 2, 3), (2, 3, 4)],
        );
    }
}

#[test]
fn open_addition_extends_the_callers_stack_and_history() {
    let w = Word::small;
    let mut pool = Pool::new();
    let offset = pool.integer(&"9".repeat(95));
    run(
        &mut pool,
        &Bin(&Var(w(8)), &Bin(&Num(w(7)), &Var(w(1)))),
        &[Add],
        vec![w(17), w(99)],
        vec![w(13)],
        offset,
        &[(0, 1, 0), (0, 2, 0), (0, 2, 1)],
    );
}

#[test]
fn program_counter_inside_a_larger_store() {
    // Entering from address zero would fault. Running past the end of
    // the chosen slice would issue an extra load of address 99.
    let w = Word::small;
    let mut pool = Pool::new();
    let x = Var(w(3));
    let y = Num(w(7));
    let z = Var(w(1));
    let right = Bin(&y, &z);
    let expr = Bin(&x, &right);
    let mut base = vec![Add, Add];
    let range = expr.compile_into(&pool, &mut base).unwrap();
    let end = range.end;
    base.push(Load(w(99)));
    let client = Example::new(w(20));
    let mut session = Session::new(
        &mut pool,
        &client,
        &base[range.clone()],
        2,
        vec![w(99)],
        vec![],
    );
    let mut windows = Vec::new();
    let pause = capture(
        &mut session,
        Limits {
            replies: 1,
            reads: 1,
            commands: 0,
        },
        &mut windows,
    );
    let Reason::Load {
        address, suffix, ..
    } = pause.reason
    else {
        panic!("expected a blocked load")
    };
    let suffix = suffix.as_slice().expect("original program slice");
    let pc = end - suffix.len() - 1;
    assert!(address == w(1));
    assert!(std::ptr::eq(suffix, &base[pc + 1..end]));
    let stopped = |pc| {
        format!(
            "pausedAt {} {} {} {}",
            depth(pc),
            depth(suffix.len()),
            stack_term(pause.pool, pause.stack),
            history_term(pause.pool, pause.history)
        )
    };
    let paused = stopped(pc);
    let stale = stopped(range.start);
    let saved = checkpoint(&pause);
    let complete = capture(
        &mut session,
        Limits {
            replies: 2,
            reads: 2,
            commands: 0,
        },
        &mut windows,
    );
    assert!(matches!(complete.reason, Reason::Budget { .. }));
    let done = format!(
        "reached (ready {} {})",
        stack_term(complete.pool, complete.stack),
        history_term(complete.pool, complete.history)
    );
    let issued = capture(
        &mut session,
        Limits {
            replies: 2,
            reads: 2,
            commands: 1,
        },
        &mut windows,
    );
    let memory = format!(
        "%import CounterMachine. %open CounterMachine.
      {SESSION}
      rho : env = i => add i 20.
      base = {}.
      before = {}.
      tape = compile {} halt.
      trailer = {}.
      rom = cells base.
      initial = ready (push 99 empty) start.
      done = {done}.",
        code(issued.pool, &base),
        code(issued.pool, &base[..range.start]),
        quote(issued.pool, &expr),
        code(issued.pool, &base[end..]),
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
            checkpoint(&issued)
        )
    };
    check(&source(&paused)).unwrap();
    assert!(check(&source(&stale))
        .unwrap_err()
        .contains("type mismatch"));
    let (_, addresses) = session.into_parts();
    let recording = Recording { addresses, windows };
    let transcript = replay(&pool, 2, &recording, false);
    let resume = format!(
        "%import PulseResume. %open PulseResume.
      %import ProbeTrace. %open ProbeTrace.
      {memory}
      {transcript}
      %check scanPC rom send rho one two (nextBudget one) {} two initial :
        eq pause (retryPC rom send rho one two (nextBudget one) ({paused})) done.",
        depth(range.len())
    );
    check(&resume).unwrap();
}

#[test]
fn sharing_a_subtree_preserves_both_reads() {
    let mut pool = Pool::new();
    let leaf = Var(pool.integer(&"7".repeat(95)));
    let addend = Num(Word::small(5));
    let shared = Bin(&leaf, &addend);
    let tree = Bin(&shared, &shared);
    run(
        &mut pool,
        &tree,
        &[Push(Word::small(2)), Add],
        vec![],
        vec![],
        Word::small(3),
        &[(0, 1, 0), (0, 2, 0)],
    );
}

fn discriminate(valid: &str, claim: &str, others: &[String]) {
    let imports = modules(valid).unwrap();
    let checked = imports.checked(1_000_000).unwrap();
    let graph = checked.clone().compile_proof(valid, claim).unwrap();
    for proof in [claim, graph.as_str()] {
        assert_eq!(checked.clone().replay(valid, proof).unwrap(), 1);
        for altered in others {
            assert!(checked
                .clone()
                .replay(altered, proof)
                .unwrap_err()
                .contains("type mismatch"));
        }
    }
}

// The open certificate is parametric in the environment, incoming
// history and stack. It distinguishes the exact instructions as well
// as the read effect claimed from them.
#[test]
fn certificate_binds_the_program_and_its_ordered_effect() {
    let pool = Pool::new();
    let x = Var(Word::small(1));
    let y = Num(Word::small(7));
    let z = Var(Word::small(3));
    let left = Bin(&x, &y);
    let tree = Bin(&left, &z);
    let mut tape = Vec::new();
    tree.compile_into(&pool, &mut tape).unwrap();
    let mut other = Vec::new();
    Bin(&x, &Bin(&y, &z))
        .compile_into(&pool, &mut other)
        .unwrap();
    let mut ordered = addresses(&tape);
    assert!(addresses(&other) == ordered);
    let source = |program: &[Op], loads: &[Word]| {
        format!(
            "%import Caller. %import compiler. %open Caller. %open compiler. %use foundation.
         tree = {}.
         tape = {}.
         observed : effect = h => {}.
         %query certified tree tape (denote tree) observed.",
            quote(&pool, &tree),
            code(&pool, program),
            extend_history(&pool, "h", loads)
        )
    };
    let valid = source(&tape, &ordered);
    let changed = source(&other, &ordered);
    ordered.reverse();
    discriminate(
        &valid,
        "%check certificate tree : certified tree tape (denote tree) observed.",
        &[changed, source(&tape, &ordered)],
    );
}

// Reassociation preserves the value and the load order. Suspending
// on the second load exposes whether the first addition ran already.
#[test]
fn interrupted_stack_distinguishes_equal_totals_and_reads() {
    let x = Var(Word::small(1));
    let y = Num(Word::small(7));
    let z = Var(Word::small(3));
    let xy = Bin(&x, &y);
    let yz = Bin(&y, &z);
    let left = Bin(&xy, &z);
    let right = Bin(&x, &yz);
    let mut pool = Pool::new();
    let client = Example::new(Word::small(20));
    let mut execute = |tree: &Expr<'_>| {
        let mut program = Vec::new();
        tree.compile_into(&pool, &mut program).unwrap();
        record(
            Session::new(&mut pool, &client, &program, 2, vec![], vec![]),
            &[(0, 1, 0), (0, 2, 0)],
        )
    };
    let a = execute(&left);
    let b = execute(&right);
    assert!(a.addresses == b.addresses);
    assert_eq!(a.windows[1].point, b.windows[1].point);
    let source = |tree: &Expr<'_>, held: &Window| {
        format!(
            "{SESSION}
        rho : env = i => add i 20.
        tree = {}.
        initial = ready empty start.
        ordered = {}.
        done : checkpoint depth = {}.
        held : checkpoint depth = {}.
        sameOrder : eq history (reads tree start) ordered = refl history ordered.
        sameResult : eq view
          (sourceStream depth (poll depth wire zero) send rho two zero two tree halt initial)
          (checkpointView depth done) = refl view (checkpointView depth done).
        interrupted : expr -> type = e => eq view
          (sourceStream depth (poll depth wire zero) send rho one zero two e halt initial)
          (checkpointView depth held).
        %query interrupted tree.",
            quote(&pool, tree),
            history_term(&pool, &a.addresses),
            a.windows[1].point,
            held.point
        )
    };
    for (tree, other, held) in [
        (&left, &right, &a.windows[0]),
        (&right, &left, &b.windows[0]),
    ] {
        discriminate(
            &source(tree, held),
            "%check refl view (checkpointView depth held) : interrupted tree.",
            &[source(other, held)],
        );
    }
}

// Every successful load advances the history. Its new length is the
// first available pulse for the next load.
struct Successive {
    segment: [Op; 7],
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
    let mut code = Vec::new();
    source.compile_into(&lhs, &mut code).unwrap();
    code.extend_from_slice(&tail);
    let plan = source.prepare(&rhs, &tail, code.len()).unwrap();
    // The initial limit is smaller than the segment the client will issue.
    assert!(client.segment.len() > plan.instruction_count());
    let mut eager = Session::new(&mut lhs, &client, &code, 1, vec![], vec![]);
    let mut lazy = Session::from_prepared(&mut rhs, &client, plan, 1, vec![], vec![]);
    let mut original = Vec::new();
    let mut emitted = Vec::new();
    for reads in [0, 0, 1, 1, 2, 2, 3, 3, 4] {
        let horizon = Limits {
            replies: 1,
            reads,
            commands: 1,
        };
        let a = eager
            .advance_observed(horizon, |e| original.push(Probe::from(e)))
            .unwrap();
        let b = lazy
            .advance_observed(horizon, |e| emitted.push(Probe::from(e)))
            .unwrap();
        assert!(a.reason == b.reason && a.history == b.history && a.stack == b.stack);
        assert!(original == emitted);
        match b.reason {
            Reason::Load { suffix, .. } => match reads {
                0 | 1 => {
                    assert!(suffix.as_slice().is_none());
                    assert_eq!(suffix.len(), 4 - reads);
                    assert!(suffix.clone().eq(code[reads + 1..].iter().copied()));
                }
                2 => assert!(std::ptr::eq(suffix.as_slice().unwrap(), &tail[1..])),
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
}

#[test]
fn shared_trees_can_reach_the_machine_word_limit_before_one_fetch() {
    let leaf = Var(Word::small(1));
    let mut nodes = vec![leaf; usize::BITS as usize];
    let mut root = &leaf;
    let mut pool = Pool::new();
    for (height, node) in nodes.iter_mut().enumerate() {
        *node = Bin(root, root);
        root = node;
        if height + 2 == usize::BITS as usize {
            let plan = root.prepare(&pool, &[], usize::MAX).unwrap();
            assert_eq!(plan.instruction_count(), usize::MAX);
            assert_eq!(plan.expression_peak(), usize::BITS as usize);
            assert_eq!(
                root.prepare(&pool, &[Add], usize::MAX).err(),
                Some(CompileError::InstructionLimit)
            );
            let client = Example::new(Word::small(0));
            let mut session = Session::from_prepared(&mut pool, &client, plan, 0, vec![], vec![]);
            let waiting = session
                .advance_observed(Limits::default(), |_| panic!("empty horizon"))
                .unwrap();
            let Reason::Load { suffix, .. } = waiting.reason else {
                panic!("expected the first load")
            };
            assert_eq!(suffix.len(), usize::MAX - 1);
            assert!(suffix.clone().next() == Some(Load(Word::small(1))));
        }
    }
    assert_eq!(
        root.prepare(&pool, &[], usize::MAX).err(),
        Some(CompileError::InstructionLimit)
    );
}

#[test]
fn ancestor_cycles_fail_both_paths_without_partial_output() {
    static A: Expr<'static> = Bin(&B, &B);
    static B: Expr<'static> = Bin(&A, &A);
    let pool = Pool::new();
    let first = Var(Word::small(7));
    let cycle = Bin(&first, &A);
    let mut out = vec![Add];
    assert_eq!(
        cycle.compile_into(&pool, &mut out).err(),
        Some(CompileError::CyclicExpression)
    );
    assert!(out == [Add]);
    assert_eq!(
        cycle.prepare(&pool, &[], usize::MAX).err(),
        Some(CompileError::CyclicExpression)
    );
}

#[test]
fn compiled_extent_charges_the_shared_operand_twice_and_includes_the_tail() {
    let pool = Pool::new();
    let w = Word::small;
    let x = Var(w(1));
    let y = Num(w(7));
    let shared = Bin(&x, &y);
    let tree = Bin(&shared, &shared);
    let tail = [Load(w(3)), Add];
    let plan = tree.prepare(&pool, &tail, usize::MAX).unwrap();
    let program: Vec<_> = plan.instructions().collect();
    let source = |size| {
        format!(
            "%import Caller. %import ProgramCounter. %import CompileSize.
        %open Caller. %open ProgramCounter. %open CompileSize. %use foundation.
        tree = {}.
        suffix = {}.
        tape = {}.
        compiledCode : eq code (compile tree suffix) tape = refl code tape.
        claimed = {}.
        sizeOf : depth -> type = n => eq depth (extent tape) n.
        %query sizeOf claimed.",
            quote(&pool, &tree),
            code(&pool, &tail),
            code(&pool, &program),
            depth(size)
        )
    };
    let count = plan.instruction_count();
    assert_eq!(count, program.len());
    discriminate(
        &source(count),
        "%check compileCount tree suffix : sizeOf claimed.",
        &[source(count - 1), source(count + 1)],
    );
}

// Measure the actual production session at every instruction boundary
// without changing the evaluator or adding a per-instruction callback.
#[test]
fn checked_peak_includes_the_incoming_stack_and_bounds_a_blocked_load() {
    let mut pool = Pool::new();
    let w = Word::small;
    let client = Example::new(w(20));
    let initial = vec![w(99), w(11)];
    let x = Var(w(1));
    let y = Num(w(7));
    let z = Var(w(3));
    let xy = Bin(&x, &y);
    let yz = Bin(&y, &z);
    for tree in [Bin(&xy, &z), Bin(&x, &yz)] {
        let plan = tree.prepare(&pool, &[], usize::MAX).unwrap();
        let tape: Vec<_> = plan.instructions().collect();
        let bound = initial.len() + plan.expression_peak();
        let mut high = 0;
        let mut completed = String::new();
        for end in 0..=tape.len() {
            let mut run =
                Session::new(&mut pool, &client, &tape[..end], 2, initial.clone(), vec![]);
            let p = run
                .advance_to(Limits {
                    reads: 2,
                    ..Limits::default()
                })
                .unwrap();
            assert!(matches!(p.reason, Reason::Budget { .. }));
            high = high.max(p.stack.len());
            if end == tape.len() {
                completed = format!(
                    "ready {} {}",
                    stack_term(p.pool, p.stack),
                    history_term(p.pool, p.history)
                );
            }
        }
        assert_eq!(bound, high);
        let mut run = Session::from_prepared(&mut pool, &client, plan, 2, initial.clone(), vec![]);
        let p = run
            .advance_to(Limits {
                reads: 1,
                ..Limits::default()
            })
            .unwrap();
        assert!(matches!(p.reason, Reason::Load { .. }) && p.stack.len() <= bound);
        let source = |claimed| {
            format!(
                "%import CompilePeak. %open CompilePeak.
            {SESSION}
            rho : env = i => add i 20.
            tree = {}.
            tape = {}.
            compiledCode : eq code (compile tree halt) tape = refl code tape.
            incoming = {}.
            held : checkpoint depth = {}.
            done = {completed}.
            result : eq state
              (meter state rho tape stateOnly (ready incoming start) (height incoming)) done =
                meterState rho tape (ready incoming start) (height incoming).
            bounded : budget (viewHeight (checkpointView depth held)) {} =
              compileBudget tree (seen send one) rho incoming start.
            claimed = {}.
            highWater : depth -> type = n => eq depth (peakCode rho tape incoming start) n.
            %query highWater claimed.",
                quote(p.pool, &tree),
                code(p.pool, &tape),
                stack_term(p.pool, &initial),
                checkpoint(&p),
                depth(bound),
                depth(claimed)
            )
        };
        discriminate(
            &source(bound),
            "%check compilePeak tree rho incoming start : highWater claimed.",
            &[source(bound - 1), source(bound + 1)],
        );
    }
}
