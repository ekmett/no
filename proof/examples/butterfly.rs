//! Generate a Winterfell reference stream and measure its scalar field
//! operations. See proof/bench/run.sh for the AVX2 and CUDA consumers.
use std::{
    hint::black_box,
    io::{self, Write},
    time::Instant,
};
use winterfell::math::fields::f64::BaseElement as B;

const N: usize = 1 << 20;
#[inline(never)]
fn butterfly(x: &[B], y: &[B], w: &[B], a: &mut [B], b: &mut [B]) {
    for ((((x, y), w), a), b) in x.iter().zip(y).zip(w).zip(a).zip(b) {
        let t = *y * *w;
        *a = *x + t;
        *b = *x - t;
    }
}
fn main() -> io::Result<()> {
    let mut state = 54321u64;
    let mut random = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        B::new(state)
    };
    let mut x: Vec<_> = (0..N).map(|_| random()).collect();
    let mut y: Vec<_> = (0..N).map(|_| random()).collect();
    let mut w: Vec<_> = (0..N).map(|_| random()).collect();
    let edges = [
        0,
        1,
        2,
        0xffff_ffff,
        1 << 32,
        0xffff_ffff_0000_0000,
        u64::MAX,
    ];
    for i in 0..edges.len().pow(3) {
        x[i] = B::new(edges[i % 7]);
        y[i] = B::new(edges[i / 7 % 7]);
        w[i] = B::new(edges[i / 49]);
    }
    let mut a = x.clone();
    let mut b = y.clone();
    eprintln!("count,winterfell_us");
    for n in [64, 1024, 32768, 262144, N] {
        let mut times = Vec::new();
        let reps = (N / n).clamp(1, 1024);
        for _ in 0..11 {
            let t = Instant::now();
            for _ in 0..reps {
                butterfly(
                    black_box(&x[..n]),
                    &y[..n],
                    &w[..n],
                    black_box(&mut a[..n]),
                    &mut b[..n],
                );
            }
            times.push(t.elapsed().as_nanos());
        }
        times.sort();
        eprintln!("{n},{:.3}", times[5] as f64 / reps as f64 / 1000.);
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for col in [&x, &y, &w, &a, &b] {
        for v in col {
            out.write_all(&v.inner().to_le_bytes())?;
        }
    }
    out.flush()
}
