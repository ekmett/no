//! Compare the two production entry points up to the first blocked read.
//! Input construction, observation logs and No replay are outside the timer.
use no_runtime::{Client, Expr, Limits, Op, Pool, Reason, Reply, Session, Word};
use std::{hint::black_box, mem::size_of, time::Instant};

struct Waiting;

impl Client for Waiting {
    fn reply(&self, _: usize, _: usize) -> Option<Reply<'_>> {
        unreachable!()
    }

    fn supplied(&self, _: usize, _: &[Word], _: Word) -> bool {
        false
    }

    fn read(&self, _: &mut Pool, _: Word) -> Word {
        unreachable!()
    }
}

fn measure(name: &str, expr: &Expr<'_>) {
    let mut pool = Pool::new();
    let plan = expr.prepare(&pool, &[], usize::MAX).unwrap();
    let count = plan.instruction_count();
    let mut times = [Vec::new(), Vec::new()];
    let mut bytes = 0;
    for i in 0..27 {
        for mode in [i % 2, 1 - i % 2] {
            let mut code = Vec::new();
            let start = Instant::now();
            let mut run = if mode == 0 {
                black_box(expr).compile_into(&pool, &mut code).unwrap();
                Session::new(&mut pool, &Waiting, &code, 0, vec![], vec![])
            } else {
                let bounded = black_box(expr).prepare(&pool, &[], count).unwrap();
                Session::from_prepared(&mut pool, &Waiting, bounded, 0, vec![], vec![])
            };
            let pause = run
                .advance_to(Limits {
                    reads: 1,
                    ..Limits::default()
                })
                .unwrap();
            black_box(&pause);
            let ns = start.elapsed().as_nanos();
            assert!(matches!(pause.reason, Reason::Load { next_pulse: 1, .. }));
            if mode == 0 {
                assert_eq!(code.len(), count);
                bytes = code.capacity() * size_of::<Op>();
            }
            if i >= 4 {
                times[mode].push(ns);
            }
        }
    }
    let [eager, prepared] = times.map(|mut ns| {
        ns.sort_unstable();
        ns[ns.len() / 2]
    });
    println!("{name}: {count} ops, {} stack words, {bytes} code bytes, eager {eager} ns, prepared {prepared} ns",
        plan.expression_peak());
}

// A full binary tree with a distinct allocation slot for every node.
fn tree<'a>(nodes: &'a mut [Expr<'a>]) -> &'a Expr<'a> {
    let (root, children) = nodes.split_last_mut().unwrap();
    if !children.is_empty() {
        let (l, r) = children.split_at_mut(children.len() / 2);
        *root = Expr::Bin(tree(l), tree(r));
    }
    root
}

fn repeated<'a>(mut root: &'a Expr<'a>, nodes: &'a mut [Expr<'a>]) -> &'a Expr<'a> {
    for parent in nodes {
        *parent = Expr::Bin(root, root);
        root = parent;
    }
    root
}

#[test]
#[ignore = "manual time to first load comparison"]
fn first_load() {
    let var = Expr::Var(Word::small(3));
    let constant = Expr::Num(Word::small(1));
    let mut distinct = vec![var; (1 << 13) - 1];
    measure("distinct", tree(&mut distinct));
    let mut shared = [var; 18];
    measure("shared", repeated(&var, &mut shared));
    let mut pure = [constant; 17];
    measure("late", &Expr::Bin(repeated(&constant, &mut pure), &var));
}
