// Run the ignored Cargo test as described in PERFORMANCE.md.
// Timings exclude parsing and checking.
// Each new conversion starts with a fresh evaluator and identical syntax.
use super::*;
use crate::lf_parse::Parser;
use std::time::Instant;

type Compare = fn(&mut Kernel, Id, Id) -> Result<bool, String>;

fn measure(k: &mut Kernel, a: Id, b: Id, cmp: Compare) -> (u128, usize, usize) {
    let base = k.mark();
    let mut once = || {
        k.truncate(base.nodes);
        k.names.truncate(base.names);
        k.pool.rewind(base.values);
        k.fuel = base.fuel;
        assert!(cmp(k, a, b).unwrap());
        (base.fuel - k.fuel, k.nodes.len() - base.nodes)
    };
    let (steps, nodes) = once();
    let n = (100_000 / steps.max(1)).clamp(1, 5000);
    let mut samples = [0; 9];
    for t in &mut samples {
        let start = Instant::now();
        for _ in 0..n {
            std::hint::black_box(once());
        }
        *t = start.elapsed().as_nanos() / n as u128;
    }
    samples.sort_unstable();
    k.rewind(base);
    (samples[4], steps, nodes)
}

fn compare(label: &str, source: &str) {
    let mut k = Kernel::new(100_000_000);
    Parser::new(source).unwrap().run(&mut k, false).unwrap();
    let a = k.lookup("left").unwrap();
    let b = k.lookup("right").unwrap();
    let (n, ns, nn) = measure(&mut k, a, b, Kernel::equal);
    let (s, ss, sn) = measure(&mut k, a, b, Kernel::syntax_equal);
    println!("{label},{n},{s},{ns},{ss},{nn},{sn}");
}

#[test]
#[ignore = "timing comparison"]
fn conversion_cost() {
    println!("case,nbe_ns,subst_ns,nbe_steps,subst_steps,nbe_syntax_nodes,subst_syntax_nodes");
    for d in [8, 32, 128] {
        let args = (0..d)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let ty = "nat -> ".repeat(d);
        let zeros = " 0".repeat(d - 1);
        compare(
            &format!("capture-{d}"),
            &format!(
                "first : {ty}nat = {args} => x0\n\
                left : nat -> nat = x => first x{zeros}\n\
                right : nat -> nat = x => x"
            ),
        );
        compare(
            &format!("normal-{d}"),
            &format!(
                "left : {ty}nat = {args} => x0\n\
                right : {ty}nat = {args} => x0"
            ),
        );
    }
    for d in [4, 8, 12, 16] {
        let expr = format!("{}1{}", "twice (".repeat(d), ")".repeat(d));
        compare(
            &format!("shared-{d}"),
            &format!(
                "twice : nat -> nat = x => add x x\n\
                left : nat = {expr}\n\
                right : nat = {}",
                1u32 << d
            ),
        );
    }
    let sudoku = include_str!("../../examples/sudoku.no")
        .split("row :")
        .next()
        .unwrap();
    compare(
        "perm9",
        &format!(
            "{sudoku}\n\
            left : type = perm9 1 2 3 4 5 6 7 8 9\n\
            right : type = perm9 1 2 3 4 5 6 7 8 9"
        ),
    );
}
