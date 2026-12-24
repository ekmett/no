//! Reference vectors for a shared arithmetic tape. The last multiplication
//! is a trace boundary. All earlier operations are linear.
use std::io::{self, Write};
use winterfell::math::{fft, fields::f64::BaseElement as F, FieldElement, StarkField};
const RATE: usize = 32;

fn write(out: &mut impl Write, values: &[F]) -> io::Result<()> {
    for x in values {
        out.write_all(&x.inner().to_le_bytes())?;
    }
    Ok(())
}
fn extend(mut values: Vec<F>) -> Vec<F> {
    let n = values.len();
    fft::interpolate_poly(&mut values, &fft::get_inv_twiddles(n));
    fft::evaluate_poly_with_offset(&values, &fft::get_twiddles(n), F::GENERATOR, RATE)
}

// Four-byte instructions: opcode, lhs, rhs, destination register.
// Alternate the two registers so every step shares a previous result.
fn program() -> Vec<[u8; 4]> {
    let mut ops = Vec::new();
    for i in 0u8..12 {
        ops.push([0, i % 2, 1 - i % 2, i % 2]);
    }
    ops.push([1, 0, 1, 2]);
    ops
}

fn execute(x: F, y: F, ops: &[[u8; 4]], mut emit: impl FnMut(usize, F)) -> F {
    let mut r = [x, y, F::ZERO];
    for (i, &[op, l, k, d]) in ops.iter().enumerate() {
        let (a, b) = (r[l as usize], r[k as usize]);
        let v = if op == 0 { a + b } else { a * b };
        r[d as usize] = v;
        emit(i, v);
    }
    r[2]
}

fn wraparound() {
    let root = F::get_root_of_unity(2);
    let x: Vec<_> = (0..4).map(|i| root.exp(3 * i)).collect();
    let z = extend(x.iter().map(|&v| v * v).collect());
    let f = extend(x.clone());
    let g = F::get_root_of_unity(7);
    for i in 0..128 {
        let point = F::GENERATOR * g.exp(i as u64);
        assert_eq!(z[i], point.exp(2));
        assert_eq!(f[i] * f[i], point.exp(6));
        assert_eq!((f[i] * f[i] - z[i]) / (point.exp(4) - F::ONE), point.exp(2));
    }
}

fn main() -> io::Result<()> {
    wraparound();
    let ops = program();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for op in &ops {
        out.write_all(op)?;
    }
    let mut seed = 0x44233715677u64;
    for n in [512usize, 8192, 32768] {
        let mut trace = vec![vec![F::ZERO; n]; 2 + ops.len()];
        for i in 0..n {
            for column in &mut trace[..2] {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                column[i] = F::new(seed);
            }
            execute(trace[0][i], trace[1][i], &ops, |j, v| trace[2 + j][i] = v);
        }
        for col in &trace {
            write(&mut out, col)?;
        }
        let root = F::get_root_of_unity((n * RATE).ilog2());
        let mut powers = vec![F::ONE; n * RATE];
        let mut zi = vec![F::ZERO; RATE];
        let mut offset = F::GENERATOR;
        for j in 0..RATE {
            for i in 1..n {
                powers[i * RATE + j] = powers[(i - 1) * RATE + j] * offset;
            }
            zi[j] = (offset.exp(n as u64) - F::ONE).inv();
            offset *= root;
        }
        write(&mut out, &powers)?;
        for inverse in [false, true] {
            let mut stages = vec![F::ONE; n];
            for log in 1..=n.ilog2() {
                let h = 1usize << (log - 1);
                let mut w = F::get_root_of_unity(log);
                if inverse {
                    w = w.inv();
                }
                for i in 1..h {
                    stages[h + i] = stages[h + i - 1] * w;
                }
            }
            write(&mut out, &stages)?;
        }
        write(&mut out, &zi)?;
        write(&mut out, &[F::new(n as u64).inv()])?;
        let table: Vec<_> = trace.into_iter().map(extend).collect();
        let mut quotient = Vec::with_capacity(n * RATE);
        for i in 0..n * RATE {
            let product = execute(table[0][i], table[1][i], &ops, |j, v| {
                if ops[j][0] == 0 {
                    assert_eq!(v, table[j + 2][i]);
                }
            });
            quotient.push((product - table.last().unwrap()[i]) * zi[i % RATE]);
        }
        assert!(quotient.iter().any(|&x| x != F::ZERO));
        let mut coeff = quotient.clone();
        fft::interpolate_poly(&mut coeff, &fft::get_inv_twiddles(n * RATE));
        // Interpolating the coset values rescales coefficients but preserves degree.
        assert!(coeff[n - 1..].iter().all(|&x| x == F::ZERO));
        write(&mut out, table.last().unwrap())?;
        write(&mut out, &quotient)?;
        eprintln!(
            "rows={n} affine_equal={} quotient_degree<{}",
            12 * n * RATE,
            n - 1
        );
    }
    out.flush()
}
