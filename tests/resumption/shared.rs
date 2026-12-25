//! Quote the borrowed DAG once per identity. Each use still contributes
//! its full instruction count, even at the native word limit.
use super::{code, coherence::staged, depth, histories, modules, visits, Example, Probe, SESSION};
use no_runtime::Expr::{Bin, Num, Var};
use no_runtime::Op::{Add, Load};
use no_runtime::{Expr, Limits, Pool, Reason, Session, Word};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

#[derive(Default)]
struct Labels {
    nodes: HashMap<usize, usize>,
    words: HashSet<usize>,
    text: String,
}

impl Labels {
    // Share high digits between the labels as well.
    fn bits(&mut self, n: usize) {
        if self.words.insert(n) {
            if n == 0 {
                self.text.push_str("b0 = nilBits.\n");
            } else {
                self.bits(n / 2);
                let digit = if n % 2 == 0 { "off" } else { "on" };
                writeln!(self.text, "b{n} = bit {digit} b{}.", n / 2).unwrap();
            }
        }
    }

    fn label(&mut self, pool: &Pool, e: &Expr<'_>) -> usize {
        let key = std::ptr::from_ref(e).addr();
        if let Some(&i) = self.nodes.get(&key) {
            return i;
        }
        // Ask production for each label. Only the kernel derives the
        // addition and checks it against the source and the child labels.
        let n = e
            .prepare(pool, &[], usize::MAX)
            .unwrap()
            .instruction_count();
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
                    format!("labelBin e{i} e{j} n{i} n{j} p{i} p{j}"),
                )
            }
        };
        let i = self.nodes.len();
        self.nodes.insert(key, i);
        writeln!(
            self.text,
            "e{i} = {tree}. n{i} = b{n}. p{i} : labeled e{i} n{i} = {proof}."
        )
        .unwrap();
        i
    }
}

#[test]
fn count_and_first_window_at_the_word_limit() {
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
    let mut labels = Labels::default();
    let root = labels.label(&pool, &tree);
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
    assert_eq!(suffix.len(), total - 2);
    let held = staged(&pause, |e| {
        assert!(std::ptr::eq(e, body));
        "x".into()
    });
    let offset = depth(pause.next_pulse());
    let pool = pause.pool;
    let source = |count, subtree: &str, log: &[Probe]| {
        format!(
            "%import CountBits. %open CountBits.
         %import SharedCount. %open SharedCount.
         %import ProbeTrace. %open ProbeTrace.
         %import CursorCode. %open CursorCode.
         %import CursorWindow. %open CursorWindow.
         {SESSION}
         {}
         {}
         rho : env = i => add i 20.
         tree : expr -> expr = x => bin e{first} (bin e{second} x).
         suffix = {}.
         startAt : expr -> cursor depth = x =>
           beginExpr depth rho zero zero (tree x) suffix (ready empty start).
         endAt : expr -> cursor depth = x => {held}.
         events : visits depth = {}.
         offset = {offset}.
         seenAt : expr -> receipt depth = x => logged offset (endAt x) events.
         window : expr -> expr -> type = x y =>
           cursorTrace depth wire send rho zero zero zero one (fromZero zero) (fromZero one)
             zero (startAt x) events offset (endAt y).
         copy : expr -> expr = x => fst (prepareExpr depth zero zero x).
         twice : pi (w x : expr). eq expr (copy (copy x)) x = x =>
           trans expr (copy (copy x)) (copy x) x
             (fst (prepareExprOK depth rho zero zero (copy x)))
             (fst (prepareExprOK depth rho zero zero x)).
         target : type = counted {subtree} suffix b{count} & (pi (w x : expr). window x x).
         %query target.",
            labels.text,
            histories(pool, pause.history),
            code(pool, &tail),
            visits(pool, log)
        )
    };
    // Check the callback log with an arbitrary deferred operand. The cursor
    // reconstructs it on entry and again after the first successful load.
    let claim = format!(
        "%check <sizeCompiled e{root} suffix n{root} b{} p{root} (refl depth {}),
           x => twice x (y => window x y)
             <refl (receipt depth) (seenAt (copy (copy x))),
             <refl (receipt depth) (seenAt (copy (copy x))),
              refl (receipt depth) (logged {{depth}} offset (endAt (copy (copy x))) (noVisits {{depth}}))>>> : target.",
        tail.len(),
        depth(tail.len())
    );
    let original = format!("(tree e{rest})");
    let reassociated = format!("(bin (bin e{first} e{second}) e{rest})");
    let good = source(total, &original, &probes);
    let imports = modules(&good).unwrap();
    let checked = imports.checked(3_000_000).unwrap();
    let graph = checked.clone().compile_proof(&good, &claim).unwrap();
    // Drop the high bit while leaving the low digits untouched.
    let changed_count = source(total / 2, &original, &probes);
    let changed_shape = source(total, &reassociated, &probes);
    probes.swap(0, 1);
    let changed_events = source(total, &original, &probes);
    for proof in [claim, graph] {
        assert_eq!(checked.clone().replay(&good, &proof).unwrap(), 1);
        for bad in [&changed_count, &changed_shape, &changed_events] {
            let err = checked.clone().replay(bad, &proof).unwrap_err();
            assert!(err.contains("type mismatch"), "{err}");
        }
    }
}
