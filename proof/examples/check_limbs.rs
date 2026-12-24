//! Compare the four-word routine with the executable Lean specification.
//! From formal/ run lake env lean --run MontCases.lean and pipe here.
#[allow(dead_code)]
#[path = "../src/variable.rs"]
mod variable;
use std::io::{self, BufRead};

fn main() {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let words: Vec<u64> = line
            .unwrap()
            .split_whitespace()
            .map(|x| x.parse().expect("expected a u64"))
            .collect();
        assert_eq!(words.len(), 16);
        let limb = |i: usize| -> [u64; 4] { words[i..i + 4].try_into().unwrap() };
        let (x, y, q, expected) = (limb(0), limb(4), limb(8), limb(12));
        assert_eq!(q[0], 1);
        assert!(q[3] < 1 << 62 && q[3] >= 1 << 61);
        assert!(y.iter().rev().lt(q.iter().rev()));
        assert_eq!(variable::mont(x, y, q), expected, "case {count}");
        count += 1;
    }
    assert_eq!(count, 4 * 19 * 15);
    println!("Montgomery: {count} Lean and Rust reductions agree");
}
