//! Supply Montgomery inputs, reusable coset powers and reference answers
//! for a 32x extension of four columns. Binary stream consumed by lde.cu.
use std::{
    hint::black_box,
    io::{self, Write},
    time::Instant,
};
use winterfell::math::{fft, fields::f64::BaseElement as F, FieldElement, StarkField};

const RATE: usize = 32;
const BATCH: usize = 4;

fn write(w: &mut impl Write, xs: &[F]) -> io::Result<()> {
    for x in xs {
        w.write_all(&x.inner().to_le_bytes())?;
    }
    Ok(())
}

// Matched scalar control with exactly the same tables and ordering as
// the AVX2 experiment. Reuse the output allocation across iterations.
fn precomputed(coeff: &[F], powers: &[F], stages: &[F], rev: &[usize], out: &mut [F]) {
    let n = rev.len();
    for (input, a) in coeff.chunks_exact(n).zip(out.chunks_exact_mut(n * RATE)) {
        for (i, &x) in input.iter().enumerate() {
            for j in 0..RATE {
                a[rev[i] * RATE + j] = x * powers[i * RATE + j];
            }
        }
        for log in 0..n.ilog2() {
            let h = 1usize << log;
            for block in a.chunks_exact_mut(2 * h * RATE) {
                let (left, right) = block.split_at_mut(h * RATE);
                for ((u, v), &w) in left
                    .chunks_exact_mut(RATE)
                    .zip(right.chunks_exact_mut(RATE))
                    .zip(&stages[h..2 * h])
                {
                    for (x, y) in u.iter_mut().zip(v) {
                        let t = *y * w;
                        *y = *x - t;
                        *x += t;
                    }
                }
            }
        }
    }
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut seed = 87654321u64;
    eprintln!("rows,winterfell_lde_us,table_control_us");
    for n in [64usize, 1024, 8192] {
        let coeff: Vec<_> = (0..BATCH * n)
            .map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                F::new(seed)
            })
            .collect();
        let tw = fft::get_twiddles::<F>(n);
        let offset = F::GENERATOR;
        let mut times = Vec::new();
        let mut expected = Vec::new();
        for _ in 0..12 {
            expected.clear();
            let start = Instant::now();
            for col in coeff.chunks_exact(n) {
                expected.push(fft::evaluate_poly_with_offset(
                    black_box(col),
                    &tw,
                    offset,
                    RATE,
                ));
            }
            times.push(start.elapsed().as_nanos());
        }
        times.sort();
        let baseline = times[6] as f64 / 1000.;
        let root = F::get_root_of_unity((n * RATE).ilog2());
        let mut powers = vec![F::ONE; n * RATE];
        let mut factor = offset;
        for j in 0..RATE {
            for i in 1..n {
                powers[i * RATE + j] = powers[(i - 1) * RATE + j] * factor;
            }
            factor *= root;
        }
        let mut stages = vec![F::ONE; n];
        for log in 1..=n.ilog2() {
            let h = 1usize << (log - 1);
            let w = F::get_root_of_unity(log);
            for i in 1..h {
                stages[h + i] = stages[h + i - 1] * w;
            }
        }
        let rev: Vec<_> = (0..n)
            .map(|x| x.reverse_bits() >> (usize::BITS - n.ilog2()))
            .collect();
        let mut control = vec![F::ZERO; n * RATE * BATCH];
        times.clear();
        for _ in 0..11 {
            let start = Instant::now();
            precomputed(black_box(&coeff), &powers, &stages, &rev, &mut control);
            times.push(start.elapsed().as_nanos());
        }
        for (x, y) in control.chunks_exact(n * RATE).zip(&expected) {
            assert_eq!(x, y);
        }
        times.sort();
        eprintln!("{n},{baseline:.3},{:.3}", times[5] as f64 / 1000.);
        write(&mut out, &coeff)?;
        write(&mut out, &powers)?;
        write(&mut out, &stages)?;
        for col in &expected {
            write(&mut out, col)?;
        }
    }
    out.flush()
}
