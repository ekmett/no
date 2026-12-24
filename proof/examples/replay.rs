//! Compare reducing retained exact values, replaying a frozen arithmetic
//! tape after field selection, and evaluating the product algebra up front.
//! Run with cargo run --release --locked --manifest-path proof/Cargo.toml --features comparison --example replay
use std::{hint::black_box, time::Instant};
use winterfell::math::{fields::f64::BaseElement as F, FieldElement};

#[allow(dead_code)]
#[path = "../../src/nat.rs"]
mod nat;
#[allow(dead_code)]
mod number {
    include!("../../src/number.rs");
    use super::{FieldElement, F};
    impl Pool {
        pub fn residue(&self, x: Word) -> F {
            if x.escaped() {
                let big = &self.values[x.0[0] as usize];
                let radix = F::new(1 << 32);
                let mut z = F::ZERO;
                for &digit in big.value.digits().iter().rev() {
                    z = z * radix + F::new(digit as u64);
                }
                return if big.negative { -z } else { z };
            }
            // 2^64 = 2^32 - 1 modulo the Goldilocks prime.
            let radix = F::new(0xffff_ffff);
            let mut z = F::new(x.0[0]);
            if x.0[1] == 0 && x.0[2] == 0 && x.0[3] == 0 {
                return z;
            }
            let mut hi = F::new(x.0[3]);
            hi = hi * radix + F::new(x.0[2]);
            hi = hi * radix + F::new(x.0[1]);
            z += hi * radix;
            z
        }
    }
}
use number::{Pool, Word};

#[derive(Clone, Copy)]
enum Op {
    Add(usize, usize),
    Mul(usize, usize),
}
use Op::*;
// Two inputs. Squares share their input, and two earlier sums feed later additions.
const OPS: [Op; 8] = [
    Mul(0, 1),
    Add(2, 0),
    Mul(3, 3),
    Add(4, 1),
    Mul(5, 5),
    Add(6, 3),
    Mul(7, 7),
    Add(8, 5),
];
const N: usize = 65536;
const WIDTH: usize = 2 + OPS.len();
type Columns<T> = Vec<Vec<T>>;

fn make<T: Copy>(zero: T) -> Columns<T> {
    vec![vec![zero; N]; WIDTH]
}

// Separate loops, one per operation, with no runtime dispatch per row.
#[inline(never)]
fn exact(pool: &mut Pool, values: &mut Columns<Word>, ops: &[Op]) {
    for (i, &op) in ops.iter().enumerate() {
        let (v, out) = values.split_at_mut(i + 2);
        let dst = &mut out[0];
        let (Add(l, r) | Mul(l, r)) = op;
        let input = v[l].iter().zip(&v[r]).zip(dst);
        match op {
            Add(..) => {
                for ((&a, &b), z) in input {
                    *z = a;
                    pool.add(z, b);
                }
            }
            Mul(..) => {
                for ((&a, &b), z) in input {
                    *z = a;
                    pool.mul(z, b);
                }
            }
        }
    }
}

#[inline(never)]
fn reduce(pool: &Pool, values: &[Vec<Word>], field: &mut Columns<F>) {
    for (src, dst) in values.iter().zip(field) {
        for (&v, z) in src.iter().zip(dst) {
            *z = pool.residue(v);
        }
    }
}

#[inline(never)]
fn replay(field: &mut Columns<F>, ops: &[Op]) {
    for (i, &op) in ops.iter().enumerate() {
        let (v, out) = field.split_at_mut(i + 2);
        let (Add(l, r) | Mul(l, r)) = op;
        let input = v[l].iter().zip(&v[r]).zip(&mut out[0]);
        match op {
            Add(..) => {
                for ((&a, &b), z) in input {
                    *z = a + b;
                }
            }
            Mul(..) => {
                for ((&a, &b), z) in input {
                    *z = a * b;
                }
            }
        }
    }
}
#[inline(never)]
fn both(pool: &mut Pool, values: &mut Columns<Word>, field: &mut Columns<F>, ops: &[Op]) {
    reduce(pool, &values[..2], field);
    for (i, &op) in ops.iter().enumerate() {
        let (v, out) = values.split_at_mut(i + 2);
        let (f, ff) = field.split_at_mut(i + 2);
        let (Add(l, r) | Mul(l, r)) = op;
        let input = v[l]
            .iter()
            .zip(&v[r])
            .zip(&mut out[0])
            .zip(f[l].iter().zip(&f[r]).zip(&mut ff[0]));
        match op {
            Add(..) => {
                for (((&a, &b), z), ((&x, &y), t)) in input {
                    *z = a;
                    pool.add(z, b);
                    *t = x + y;
                }
            }
            Mul(..) => {
                for (((&a, &b), z), ((&x, &y), t)) in input {
                    *z = a;
                    pool.mul(z, b);
                    *t = x * y;
                }
            }
        }
    }
}

fn timed(f: impl FnOnce()) -> u128 {
    let start = Instant::now();
    f();
    start.elapsed().as_nanos()
}

// Keep exact data independent of the eventual proof field. The reference
// reader independently checks every row before deriving its test primes.
fn freeze() {
    let rows = 256;
    let mut v = vec![vec![number::zero(); rows]; WIDTH];
    for i in 0..rows {
        v[0][i] = Word::small((1usize << 59) + i * 17 + 7);
        v[1][i] = Word::small((1usize << 58) + i * i + 3);
    }
    let mut pool = Pool::new();
    exact(&mut pool, &mut v, &OPS);
    println!("NO-TAPE-1 {rows} {}", OPS.len());
    for op in OPS {
        match op {
            Add(x, y) => println!("add {x} {y}"),
            Mul(x, y) => println!("mul {x} {y}"),
        }
    }
    for column in v {
        println!(
            "{}",
            column
                .into_iter()
                .map(|x| pool.show(x))
                .collect::<Vec<_>>()
                .join(" ")
        );
    }
}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("--freeze") {
        return freeze();
    }
    println!("input_bits,interned,exact_ms,reduce_only_ms,replay_only_ms,exact_reduce_ms,exact_replay_ms,fused_ms,extra_replay_pct");
    for bits in [3, 13, 30, 60] {
        let mut state = 123456789u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let mask = (1u64 << bits) - 1;
            Word::small(((state & mask) | (1 << (bits - 1))) as usize)
        };
        let mut v = make(number::zero());
        for row in &mut v[..2] {
            for n in row {
                *n = next()
            }
        }
        let mut f = make(F::ZERO);
        let mut reference = f.clone();
        let mut p = Pool::new();
        exact(&mut p, &mut v, &OPS);
        reduce(&p, &v, &mut reference);
        let big = p.mark() - 1;
        let mut samples = [
            Vec::<u128>::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        ];
        // Interleave all strategies. Retain the result and pool until
        // after timing. Never let a later repetition reuse interned values.
        for turn in 0..12 {
            for step in 0..3 {
                let which = (turn + step) % 3;
                let mut pool = Pool::new();
                f.iter_mut().for_each(|c| c.fill(F::ZERO));
                let start = Instant::now();
                let mut primal = 0;
                let mut post = 0;
                if which == 2 {
                    both(&mut pool, &mut v, &mut f, black_box(&OPS));
                } else {
                    primal = timed(|| exact(&mut pool, &mut v, black_box(&OPS)));
                    post = timed(|| {
                        if which == 0 {
                            reduce(&pool, &v, &mut f);
                        } else {
                            reduce(&pool, &v[..2], &mut f);
                            replay(&mut f, black_box(&OPS));
                        }
                    });
                }
                let total = start.elapsed().as_nanos();
                assert_eq!(pool.mark(), big + 1);
                assert!(f == reference, "residue disagreement at {bits} bits");
                if turn > 0 {
                    if which != 2 {
                        samples[0].push(primal);
                        samples[1 + which].push(post);
                    }
                    samples[3 + which].push(total);
                }
            }
        }
        let m = samples.map(|mut xs| {
            xs.sort_unstable();
            xs[xs.len() / 2] as f64 / 1e6
        });
        println!(
            "{bits},{big},{:.3},{:.3},{:.3},{:.3},{:.3},{:.3},{:.1}",
            m[0],
            m[1],
            m[2],
            m[3],
            m[4],
            m[5],
            100. * m[2] / m[0]
        );
    }
}
