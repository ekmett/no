//! Derive all public byte weights and replies from one late opening.
//! Only the prover constructs and checks the full arithmetic rows.
#[cfg(test)]
use crate::field::padding::masked::TRIANGLE;
use crate::field::{Element, Field};
#[cfg(test)]
use crate::Plan;

use super::{
    layout::{Instance, Mode},
    G,
};
#[cfg(test)]
use std::{io::Read, time::Instant};
use winterfell::math::FieldElement;
#[cfg(test)]
use winterfell::math::StarkField;

#[cfg(test)]
use super::agreement::{issue, verify, Cpu};

pub(super) const B: u64 = 1 << 32;
pub(super) const C: u64 = 1 << 28;
type Digits = [u32; 8];
pub(super) type Columns<T> = [[T; 8]; 3];

fn digits(x: [u64; 4]) -> Digits {
    std::array::from_fn(|i| (x[i / 2] >> (32 * (i % 2))) as u32)
}

pub(in crate::field) struct Public {
    pub(in crate::field) q: Digits,
    pub(in crate::field) y: Columns<u32>,
    pub(in crate::field) coeff: Vec<Columns<u32>>,
}

// Only public inputs. Split canonical residues, never Montgomery limbs.
// Reserve bytes run low to high within each X, Y, then Z word.
pub(in crate::field) fn request(
    f: &Field,
    shape: &Instance<'_>,
    x: Element,
    claim: [Element; 5],
) -> Result<Public, String> {
    let l = &shape.layout;
    let rows = shape.active;
    // Only the first spare root has a key. The other spare roots
    // affect the interpolation domain, never the size of the byte body.
    let live = rows + usize::from(shape.mode == Mode::Padded);
    let mut w: Vec<_> = f.reverse_lagrange(shape.late, live, x).collect();
    w.reverse();
    let (w, reserve) = w.split_at(rows);
    let opening = l.opening(f, w)?;
    let bias = opening.bias();
    if bias[3..] != claim[3..] {
        return Err("selector mismatch".into());
    }
    let chunks = |a| digits(f.canonical(a));
    let y = std::array::from_fn(|i| chunks(f.sub(claim[i], bias[i])));
    let mut coeff = Vec::with_capacity(shape.bytes);
    coeff.extend(opening.byte_weights().map(|v| v.map(chunks)));
    let radix = f.encode(256);
    for c in 0..3 {
        for &weight in reserve {
            let mut a = weight;
            for _ in 0..64 {
                let mut row = [[0; 8]; 3];
                row[c] = chunks(a);
                coeff.push(row);
                a = f.mul(a, radix);
            }
        }
    }
    Ok(Public {
        q: digits(f.q),
        y,
        coeff,
    })
}

pub(super) struct Tail {
    pub(super) quotient: [G; 28],
    pub(super) carry: [[G; 29]; 9],
}
pub(super) struct Late {
    pub(super) sums: Vec<Columns<G>>,
    pub(super) end: [Tail; 3],
}

pub(super) fn bits<const N: usize>(x: u64) -> [G; N] {
    assert!(x < 1 << N);
    std::array::from_fn(|i| G::new((x >> i) & 1))
}

// Witness generation uses ordinary nonnegative integer arithmetic.
pub(super) fn build(b: &[u8], p: &Public) -> Late {
    assert_eq!(b.len(), p.coeff.len());
    assert!(255 * (b.len() as u64) < C);
    let mut acc = [[0u64; 8]; 3];
    let mut sums = Vec::with_capacity(b.len() + 1);
    sums.push([[G::ZERO; 8]; 3]);
    for (&x, row) in b.iter().zip(&p.coeff) {
        for (t, &digit) in acc.iter_mut().flatten().zip(row.iter().flatten()) {
            *t += u64::from(x) * u64::from(digit);
        }
        sums.push(acc.map(|col| col.map(G::new)));
    }
    let end = std::array::from_fn(|i| {
        let (s, y) = (acc[i], p.y[i]);
        // q = 1 mod B and k < C < B, so the low digit determines k.
        assert_eq!(p.q[0], 1);
        let k = (s[0] + B - u64::from(y[0])) % B;
        let (mut left, mut right) = (0, 0);
        let mut carry = [bits(C); 9];
        for j in 0..8 {
            left = (s[j] + left) / B;
            right = (u64::from(y[j]) + k * u64::from(p.q[j]) + right) / B;
            carry[j + 1] = bits(C + left - right);
        }
        Tail {
            quotient: bits(k),
            carry,
        }
    });
    Late { sums, end }
}

// The constraint evaluator takes arbitrary field rows. Reconstructing
// the linear combination alone would not enforce the bit ranges.
fn value(v: &[G]) -> Option<G> {
    v.iter().rev().try_fold(G::ZERO, |a, &b| {
        (b * (b - G::ONE) == G::ZERO).then_some(a + a + b)
    })
}

pub(super) fn check(p: &Public, early: &[[G; 8]], late: &Late) -> Option<()> {
    let n = p.coeff.len();
    if n > (C as usize - 1) / 255
        || early.len() != n
        || late.sums.len() != n + 1
        || late.sums[0] != [[G::ZERO; 8]; 3]
    {
        return None;
    }
    for ((byte, row), pair) in early.iter().zip(&p.coeff).zip(late.sums.windows(2)) {
        let x = value(byte)?;
        for ((&before, &after), &digit) in pair[0]
            .iter()
            .flatten()
            .zip(pair[1].iter().flatten())
            .zip(row.iter().flatten())
        {
            if before + x * G::from(digit) != after {
                return None;
            }
        }
    }
    for (i, tail) in late.end.iter().enumerate() {
        let k = value(&tail.quotient)?;
        let mut d = value(&tail.carry[0])?;
        if d != G::new(C) {
            return None;
        }
        for j in 0..8 {
            let next = value(&tail.carry[j + 1])?;
            let lhs = late.sums[n][i][j] + d + G::new(C * (B - 1));
            let rhs = G::from(p.y[i][j]) + k * G::from(p.q[j]) + G::new(B) * next;
            if lhs != rhs {
                return None;
            }
            d = next;
        }
        if d != G::new(C) {
            return None;
        }
    }
    Some(())
}

#[cfg(test)]
fn round_trip(
    shape: &Instance<'_>,
    body: &[u8],
    rng: &mut impl std::io::Read,
) -> Result<(usize, usize), String> {
    let nonce = [55; 32];
    let t = std::time::Instant::now();
    let mut result = None;
    let mut tape = nonce.as_slice().chain(rng);
    issue(shape, body, 1, &mut tape, &mut Cpu, |_, proof| {
        result = Some(proof);
        Ok(())
    })?;
    let proof = result.unwrap();
    let prover = t.elapsed();
    let t = std::time::Instant::now();
    verify(shape, nonce, &proof)?;
    eprintln!("prover={prover:?} verifier={:?}", t.elapsed());
    Ok((
        proof.late.proof.len() + 96,
        proof.opening.len() + 64 + 32 * usize::from(proof.mask.is_some()),
    ))
}

#[cfg(test)]
fn audit(source: &str, values: &str, mode: Mode) -> Result<(), String> {
    let plan = Plan::parse(source)?;
    let ring = plan.compile_ring()?;
    let shape = Instance::new(&plan, &ring, mode)?;
    let mut body = ring.pack(values)?;
    let bytes = body.len();
    body.resize(shape.bytes, 0);
    let mut rng =
        std::io::BufReader::new(std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?);
    rng.read_exact(&mut body[bytes..])
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    let (native, early) = round_trip(&shape, &body, &mut rng)?;
    eprintln!(
        "bytes={} mode={mode:?} native={native} agreement={early} total={:?}",
        body.len(),
        start.elapsed()
    );
    Ok(())
}

#[test]
fn full_rows() -> Result<(), String> {
    assert_eq!(G::MODULUS, u64::MAX - (1 << 32) + 2);
    audit(TRIANGLE, "$values 7 24 625 49 576 625", Mode::Plain)?;
    audit(TRIANGLE, "$values 7 24 625 49 576 625", Mode::Padded)?;
    audit(TRIANGLE, "$values 15 20 625 225 400 625", Mode::Plain)?;
    // (2^256 - 1)^2 has a nonzero low limb and all high bits set.
    let x = no_numbers::decimal_limbs(vec![u32::MAX; 8]);
    let mut square = vec![u32::MAX; 16];
    square[..8].fill(0);
    square[0] = 1;
    square[8] -= 1;
    let y = no_numbers::decimal_limbs(square);
    let plan = "NO-NAT-1 512\nv\nv\nmul 0 0 1\neq 1 1\n";
    audit(plan, &format!("$values {x} {y}"), Mode::Plain)?;
    audit(plan, &format!("$values {x} {y}"), Mode::Padded)
}
