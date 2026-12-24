//! Compare reducing retained exact values, replaying a frozen arithmetic
//! tape after field selection, and evaluating the product algebra up front.
//! Run with cargo run --release --locked --manifest-path proof/Cargo.toml --example replay
use std::{hint::black_box, time::Instant};
#[allow(dead_code)]
#[path = "../src/variable.rs"]
mod variable;
use variable::{Element, Field};
#[cfg(feature = "comparison")]
use winterfell::math::{fields::f64::BaseElement as F, FieldElement};

#[allow(dead_code)]
#[path = "../../src/nat.rs"]
mod nat;
#[allow(dead_code)]
mod number {
    include!("../../src/number.rs");
    use super::{Element, Field};
    #[cfg(feature = "comparison")]
    use super::{FieldElement, F};
    impl Pool {
        pub fn canonicalize(&self, q: &Field, x: &mut Word) {
            // Every sampled prime is at least 2^253. The escape tag also
            // lies above that bound. Read the tagged payload before reducing.
            if x.0[3] >> 61 != 0 {
                x.0 = q.canonical(self.runtime(q, *x));
            }
        }
        pub fn runtime(&self, q: &Field, x: Word) -> Element {
            if !x.escaped() {
                return q.blocks(std::iter::once(x.0));
            }
            let big = &self.values[x.0[0] as usize];
            assert!(!big.negative);
            q.blocks(big.value.digits().chunks(8).rev().map(|block| {
                let mut limbs = [0; 4];
                for (j, &v) in block.iter().enumerate() {
                    limbs[j / 2] |= u64::from(v) << (32 * (j % 2));
                }
                limbs
            }))
        }
        #[cfg(feature = "comparison")]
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

trait Ring {
    type Value: Copy + Eq;
    fn zero(&self) -> Self::Value;
    fn residue(&self, p: &Pool, x: Word) -> Self::Value;
    fn add(&self, x: Self::Value, y: Self::Value) -> Self::Value;
    fn mul(&self, x: Self::Value, y: Self::Value) -> Self::Value;
}
impl Ring for Field {
    type Value = Element;
    fn zero(&self) -> Element {
        self.blocks(std::iter::empty())
    }
    fn residue(&self, p: &Pool, x: Word) -> Element {
        p.runtime(self, x)
    }
    fn add(&self, x: Element, y: Element) -> Element {
        Field::add(self, x, y)
    }
    fn mul(&self, x: Element, y: Element) -> Element {
        Field::mul(self, x, y)
    }
}
#[cfg(feature = "comparison")]
struct Fixed;
#[cfg(feature = "comparison")]
impl Ring for Fixed {
    type Value = F;
    fn zero(&self) -> F {
        F::ZERO
    }
    fn residue(&self, p: &Pool, x: Word) -> F {
        p.residue(x)
    }
    fn add(&self, x: F, y: F) -> F {
        x + y
    }
    fn mul(&self, x: F, y: F) -> F {
        x * y
    }
}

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
fn reduce<R: Ring>(q: &R, pool: &Pool, values: &[Vec<Word>], field: &mut Columns<R::Value>) {
    for (src, dst) in values.iter().zip(field) {
        for (&v, z) in src.iter().zip(dst) {
            *z = q.residue(pool, v);
        }
    }
}

#[inline(never)]
fn replay<R: Ring>(q: &R, field: &mut Columns<R::Value>, ops: &[Op]) {
    for (i, &op) in ops.iter().enumerate() {
        let (v, out) = field.split_at_mut(i + 2);
        let (Add(l, r) | Mul(l, r)) = op;
        let input = v[l].iter().zip(&v[r]).zip(&mut out[0]);
        match op {
            Add(..) => {
                for ((&a, &b), z) in input {
                    *z = q.add(a, b);
                }
            }
            Mul(..) => {
                for ((&a, &b), z) in input {
                    *z = q.mul(a, b);
                }
            }
        }
    }
}
#[inline(never)]
fn both<R: Ring>(
    q: &R,
    pool: &mut Pool,
    values: &mut Columns<Word>,
    field: &mut Columns<R::Value>,
    ops: &[Op],
) {
    reduce(q, pool, &values[..2], field);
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
                    *t = q.add(x, y);
                }
            }
            Mul(..) => {
                for (((&a, &b), z), ((&x, &y), t)) in input {
                    *z = a;
                    pool.mul(z, b);
                    *t = q.mul(x, y);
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
// Destructive handoff when the exact tape is no longer required. A
// column may contain both ordinary naturals and handles into the pool.
fn handoff(q: &Field, p: &Pool, v: &Columns<Word>) {
    let mut times = Vec::new();
    let mut scratch = v.clone();
    for _ in 0..11 {
        for (src, dst) in v.iter().zip(&mut scratch) {
            dst.copy_from_slice(src);
        }
        times.push(timed(|| {
            for col in &mut scratch {
                for x in col {
                    p.canonicalize(q, x);
                }
            }
            black_box(&scratch);
        }));
    }
    times.sort();
    for (src, dst) in v.iter().flatten().zip(scratch.iter().flatten()) {
        assert_eq!(p.runtime(q, *src), p.runtime(q, *dst));
    }
    eprintln!("in_place_ms={:.3}", times[5] as f64 / 1e6);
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
        let mut p = Pool::new();
        exact(&mut p, &mut v, &OPS);
        #[cfg(feature = "comparison")]
        if std::env::args().any(|s| s == "--fixed") {
            bench(&Fixed, &p, &mut v, bits);
            continue;
        }
        let start = Instant::now();
        let mut h = blake3::Hasher::new();
        h.update(b"No/column-bench/v1");
        h.update(&(N as u64).to_le_bytes());
        for op in OPS {
            let (Add(l, r) | Mul(l, r)) = op;
            h.update(&[u8::from(matches!(op, Mul(..))), l as u8, r as u8]);
        }
        // The two inputs and this fixed graph determine every column.
        for col in &v[..2] {
            for x in col {
                h.update(&x.index_value().unwrap().to_le_bytes());
            }
        }
        let root = h.finalize();
        let bind = start.elapsed();
        let start = Instant::now();
        let q = Field::select(root.as_bytes()).unwrap();
        eprintln!(
            "bits={bits} bind={bind:?} select={:?} candidates={} q={}",
            start.elapsed(),
            q.attempts,
            q.modulus()
        );
        handoff(&q, &p, &v);
        bench(&q, &p, &mut v, bits);
    }
}

fn bench<R: Ring>(q: &R, p: &Pool, v: &mut Columns<Word>, bits: usize) {
    let mut f = make(q.zero());
    let mut reference = f.clone();
    reduce(q, p, v, &mut reference);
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
            f.iter_mut().for_each(|c| c.fill(q.zero()));
            let start = Instant::now();
            let mut primal = 0;
            let mut post = 0;
            if which == 2 {
                both(q, &mut pool, v, &mut f, black_box(&OPS));
            } else {
                primal = timed(|| exact(&mut pool, v, black_box(&OPS)));
                post = timed(|| {
                    if which == 0 {
                        reduce(q, &pool, v, &mut f);
                    } else {
                        reduce(q, &pool, &v[..2], &mut f);
                        replay(q, &mut f, black_box(&OPS));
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
