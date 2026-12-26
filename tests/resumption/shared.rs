//! Quote the borrowed DAG once per identity. Each use still contributes
//! its full instruction count, even at the native word limit.
use super::{
    code,
    coherence::{path, staged, Successive},
    depth, histories, modules, visits, Example, Probe, SESSION,
};
use no_runtime::Expr::{Bin, Num, Var};
use no_runtime::Op::{Add, Load};
use no_runtime::{Block, Expr, Instructions, Limits, Pool, Reason, Session, Word};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

#[derive(Default)]
struct Labels {
    nodes: HashMap<usize, usize>,
    words: HashSet<usize>,
    height: usize,
    text: String,
}

impl Labels {
    // Share high digits between the labels as well.
    fn bits(&mut self, n: usize) {
        if self.words.insert(n) {
            if n == 0 {
                self.text.push_str("b0 = nilBits\n");
            } else {
                self.bits(n / 2);
                let digit = if n % 2 == 0 { "off" } else { "on" };
                writeln!(self.text, "b{n} = bit {digit} b{}", n / 2).unwrap();
            }
        }
    }

    fn depths(&mut self, h: usize) {
        if self.height == 0 {
            self.text.push_str("d0 = zero\n");
        }
        while self.height < h {
            let prev = self.height;
            self.height += 1;
            writeln!(self.text, "d{} = tick d{prev}", self.height).unwrap();
        }
    }

    fn label(&mut self, pool: &Pool, e: &Expr<'_>) -> usize {
        let key = std::ptr::from_ref(e).addr();
        if let Some(&i) = self.nodes.get(&key) {
            return i;
        }
        // Ask production for each label, then check both metrics against
        // the source node and the independent laws in No.
        let plan = e.prepare(pool, &[], usize::MAX).unwrap();
        let n = plan.instruction_count();
        let h = plan.expression_peak();
        self.depths(h);
        self.bits(n);
        let (tree, proof) = match e {
            Num(x) => (
                format!("num {}", pool.show(*x)),
                format!("labelNum {}", pool.show(*x)),
            ),
            Var(x) => (
                format!("var {}", pool.show(*x)),
                format!("labelVar {}", pool.show(*x)),
            ),
            Bin(x, y) => {
                let i = self.label(pool, x);
                let j = self.label(pool, y);
                (
                    format!("bin e{i} e{j}"),
                    format!("labelBin e{i} e{j} n{i} n{j} h{i} h{j} p{i} p{j}"),
                )
            }
        };
        let i = self.nodes.len();
        self.nodes.insert(key, i);
        writeln!(
            self.text,
            "e{i} = {tree}\nn{i} = b{n}\nh{i} = d{h}\np{i} : labeled e{i} n{i} h{i} = {proof}"
        )
        .unwrap();
        i
    }

    // Quote the actual retained blocks, then build the witness from
    // their child labels. Only No adds the pending instruction counts.
    fn remainder(&mut self, pool: &Pool, suffix: &Instructions<'_>) -> (String, String) {
        self.bits(suffix.len());
        let k = path(pool, suffix, |e| format!("e{}", self.label(pool, e)));
        let mut proof = String::new();
        let mut open = 0;
        suffix.visit_blocks(|block| match block {
            Block::Expression(e) => {
                write!(proof, "(atOperand p{} ", self.label(pool, e)).unwrap();
                open += 1;
            }
            Block::Add => {
                proof.push_str("(atAdd ");
                open += 1;
            }
            Block::Slice(ops) => {
                self.bits(ops.len());
                write!(
                    proof,
                    "(atSlice {} b{} (refl depth {}))",
                    code(pool, ops),
                    ops.len(),
                    depth(ops.len())
                )
                .unwrap();
            }
        });
        proof.push_str(&")".repeat(open));
        (k, proof)
    }
}

#[test]
fn costs_and_first_window_at_the_word_limit() {
    let mut pool = Pool::new();
    let a = Var(Word::small(3));
    let b = Var(Word::small(1));
    let leaf = Num(Word::small(7));
    // One leaf plus the powers 2^2 through 2^(W-2). The prefix contributes
    // two more leaves. For L leaves the compiler emits 2L-1 instructions.
    let mut powers = vec![leaf; usize::BITS as usize - 2];
    let mut sums = powers.clone();
    let mut power = &leaf;
    let mut body = &leaf;
    for (i, (p, sum)) in powers.iter_mut().zip(&mut sums).enumerate() {
        *p = Bin(power, power);
        power = p;
        if i > 0 {
            *sum = Bin(body, power);
            body = sum;
        }
    }
    let right = Bin(&b, body);
    let tree = Bin(&a, &right);
    let tail = [Load(Word::small(8)), Add];
    let plan = tree.prepare(&pool, &tail, usize::MAX).unwrap();
    let total = plan.instruction_count();
    assert_eq!(total, usize::MAX);
    // Moving the larger operand left saves one stack slot. Its result
    // occupies that slot while the smaller operand runs.
    let swapped = Bin(&right, &a);
    let other = swapped.prepare(&pool, &tail, usize::MAX).unwrap();
    assert_eq!(other.instruction_count(), total);
    let peak = plan.expression_peak();
    let lower = other.expression_peak();
    assert_eq!(lower + 1, peak);
    let mut labels = Labels::default();
    let root = labels.label(&pool, &tree);
    let flip = labels.label(&pool, &swapped);
    let right = labels.label(&pool, &right);
    let rest = labels.label(&pool, body);
    let first = labels.label(&pool, &a);
    let second = labels.label(&pool, &b);
    labels.bits(tail.len());
    labels.bits(total);
    labels.bits(total / 2);

    let client = Example::new(Word::small(20));
    let mut session = Session::from_prepared(&mut pool, &client, plan, 0, vec![], vec![]);
    let mut probes = Vec::new();
    let pause = session
        .advance_observed(
            Limits {
                reads: 1,
                ..Limits::default()
            },
            |event| probes.push(Probe::from(event)),
        )
        .unwrap();
    let Reason::Load { suffix, .. } = pause.reason else {
        panic!("expected the second read")
    };
    let len = suffix.len();
    let (path, witness) = labels.remainder(pause.pool, suffix);
    labels.bits(len + 1);
    let held = staged(&pause, |e| {
        assert!(std::ptr::eq(e, body));
        "x".into()
    });
    let offset = depth(pause.next_pulse());
    let pool = pause.pool;
    let source = |count, height, remaining, subtree: &str, log: &[Probe]| {
        format!(
            "%import count_bits\n\
            %open count_bits\n\
            %import shared_count\n\
            %open shared_count\n\
            %import probe_trace\n\
            %open probe_trace\n\
            %import cursor_code\n\
            %open cursor_code\n\
            %import cursor_count\n\
            %open cursor_count\n\
            %import cursor_window\n\
            %open cursor_window\n\
            {SESSION}\n\
            {}\n\
            {}\n\
            rho : env = i => add i 20\n\
            tree : expr -> expr = x => bin e{first} (bin e{second} x)\n\
            suffix = {}\n\
            startAt : expr -> cursor depth = x =>
              beginExpr depth rho zero zero (tree x) suffix (ready empty start)\n\
            endAt : expr -> cursor depth = x => {held}\n\
            rest = {path}\n\
            saved = {witness}\n\
            events : visits depth = {}\n\
            offset = {offset}\n\
            seenAt : expr -> receipt depth = x => logged offset (endAt x) events\n\
            window : expr -> expr -> type = x y =>
              cursorTrace depth wire send rho zero zero zero one (fromZero zero) (fromZero one)
              zero (startAt x) events offset (endAt y)\n\
            copy : expr -> expr = x => fst (prepareExpr depth zero zero x)\n\
            twice : (x : expr) -> eq expr (copy (copy x)) x = x =>
              trans expr (copy (copy x)) (copy x) x
              (fst (prepareExprOK depth rho zero zero (copy x)))
              (fst (prepareExprOK depth rho zero zero x))\n\
            target : type =
              ((programCosts {subtree} suffix b{count} d{height} &
              programCosts (bin e{right} e{first}) suffix b{count} d{lower}) & pathCount rest b{remaining}) &
              ((x : expr) -> window x x)\n\
            %query target",
            labels.text,
            histories(pool, pause.history),
            code(pool, &tail),
            visits(pool, log)
        )
    };
    // Check the callback log with an arbitrary deferred operand. The cursor
    // reconstructs it on entry and again after the first successful load.
    let cost = |i| {
        format!(
            "compileCosts e{i} suffix n{i} b{} h{i} p{i} (refl depth {})",
            tail.len(),
            depth(tail.len())
        )
    };
    let claim = format!(
        "%check <<<{}, {}>, saved>,
          x => twice x (y => window x y)
          <refl (receipt depth) (seenAt (copy (copy x))),
          <refl (receipt depth) (seenAt (copy (copy x))),
          refl (receipt depth) (logged {{depth}} offset (endAt (copy (copy x))) (noVisits {{depth}}))>>> : target",
        cost(root),
        cost(flip)
    );
    let original = format!("(tree e{rest})");
    let reassociated = format!("(bin (bin e{first} e{second}) e{rest})");
    let good = source(total, peak, len, &original, &probes);
    let imports = modules(&good).unwrap();
    let checked = imports.checked(4_000_000).unwrap();
    let graph = checked.clone().compile_proof(&good, &claim).unwrap();
    // Drop the high bit while leaving the low digits untouched.
    let changed_count = source(total / 2, peak, len, &original, &probes);
    let changed_peak = source(total, lower, len, &original, &probes);
    let counted_load = source(total, peak, len + 1, &original, &probes);
    let changed_shape = source(total, peak, len, &reassociated, &probes);
    probes.swap(0, 1);
    let changed_events = source(total, peak, len, &original, &probes);
    for proof in [claim, graph] {
        assert_eq!(checked.clone().replay(&good, &proof).unwrap(), 1);
        for bad in [
            &changed_count,
            &counted_load,
            &changed_peak,
            &changed_shape,
            &changed_events,
        ] {
            let err = checked.clone().replay(bad, &proof).unwrap_err();
            assert!(err.contains("type mismatch"), "{err}");
        }
    }
}

#[test]
fn every_held_load_excludes_itself_from_the_remaining_tape() {
    let w = Word::small;
    let mut pool = Pool::new();
    let x = Var(w(3));
    let y = Var(w(1));
    let pair = Bin(&x, &y);
    let term = Bin(&pair, &x);
    let tree = Bin(&term, &term);
    let tail = [Load(w(5)), Add, Load(w(6)), Add];
    let client = Successive {
        segment: [
            Load(w(7)),
            Add,
            Load(w(8)),
            Add,
            Load(w(3)),
            Add,
            Load(w(1)),
        ],
    };
    let mut tape = Vec::new();
    tree.compile_into(&pool, &mut tape).unwrap();
    tape.extend_from_slice(&tail);
    let plan = tree.prepare(&pool, &tail, tape.len()).unwrap();
    let mut session = Session::from_prepared(&mut pool, &client, plan, 0, vec![], vec![]);
    let mut labels = Labels::default();
    let mut goals = String::new();
    let mut claims = String::new();
    let mut reads = 0;
    for segment in [tape.as_slice(), &client.segment] {
        for (pos, &op) in segment.iter().enumerate() {
            let Load(i) = op else { continue };
            let pause = session
                .advance_to(Limits {
                    replies: 1,
                    reads,
                    commands: 1,
                })
                .unwrap();
            let Reason::Load {
                address, suffix, ..
            } = pause.reason
            else {
                panic!("expected load at instruction {pos}")
            };
            assert!(i == address);
            let actual = suffix.len();
            let expected = &segment[pos + 1..];
            assert!(suffix.clone().eq(expected.iter().copied()));
            let (k, proof) = labels.remainder(pause.pool, suffix);
            let tape = code(pause.pool, expected);
            writeln!(
                labels.text,
                "path{reads} = {k}\n\
                tape{reads} = {tape}\n\
                exact{reads} : eq code (flatten path{reads}) tape{reads} = refl code tape{reads}\n\
                saved{reads} = {proof}"
            )
            .unwrap();
            writeln!(goals, "%query sized tape{reads} b{actual}").unwrap();
            writeln!(
                claims,
                "%check remainingSize path{reads} b{actual} saved{reads} :
                  sized tape{reads} b{actual}"
            )
            .unwrap();
            reads += 1;
        }
    }
    let source = format!(
        "%import caller\n\
        %open caller\n\
        %import count_bits\n\
        %open count_bits\n\
        %import shared_count\n\
        %open shared_count\n\
        %import cursor_code\n\
        %open cursor_code\n\
        %import cursor_count\n\
        %open cursor_count\n\
        %use foundation\n\
        {}\n\
        {goals}",
        labels.text
    );
    let imports = modules(&source).unwrap();
    let checked = imports.checked(3_000_000).unwrap();
    let graph = checked.clone().compile_proof(&source, &claims).unwrap();
    for proof in [claims, graph] {
        assert_eq!(checked.clone().replay(&source, &proof).unwrap(), reads);
    }
}
