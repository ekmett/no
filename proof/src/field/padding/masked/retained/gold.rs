//! Full-row arithmetic control for GoldOpening, GoldTrace and EarlyTrace.
//! All witness cells stay local. This creates no proof or public verifier.
use super::{super::horner, frame, header, Element, Field, Plan, Retained, TRIANGLE, ZERO};
use crate::field::Trace;
use std::time::Instant;
use winterfell::math::{fields::f64::BaseElement as G, FieldElement, StarkField};

mod cyclic;

const B: u64 = 1 << 32;
const C: u64 = 1 << 28;
type Digits = [u32; 8];
type Columns<T> = [[T; 8]; 3];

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
    l: &Retained<'_>,
    h: usize,
    x: Element,
    claim: [Element; 5],
) -> Result<Public, String> {
    let rows = l.ring_rows().count();
    let live = rows + h;
    let mut w: Vec<_> = f
        .reverse_lagrange(live.next_power_of_two().max(2), live, x)
        .collect();
    w.reverse();
    let (w, reserve) = w.split_at(rows);
    let opening = l.opening(f, w)?;
    let bias = opening.bias();
    if bias[3..] != claim[3..] {
        return Err("selector mismatch".into());
    }
    let chunks = |a| digits(f.canonical(a));
    let y = std::array::from_fn(|i| chunks(f.sub(claim[i], bias[i])));
    let mut coeff = Vec::with_capacity(l.payload_bytes() + 192 * h);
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

struct Tail {
    quotient: [G; 28],
    carry: [[G; 29]; 9],
}
struct Late {
    sums: Vec<Columns<G>>,
    end: [Tail; 3],
}

fn bits<const N: usize>(x: u64) -> [G; N] {
    assert!(x < 1 << N);
    std::array::from_fn(|i| G::new((x >> i) & 1))
}

// Witness generation uses ordinary nonnegative integer arithmetic.
fn build(b: &[u8], p: &Public) -> Late {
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

fn check(p: &Public, early: &[[G; 8]], late: &Late) -> Option<()> {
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

// Compute all five claims by coefficient interpolation from the full
// rows, independently of the public reverse request.
fn claims(
    f: &Field,
    integer: [u8; 32],
    plan: &Plan,
    l: &Retained<'_>,
    h: usize,
    body: &[u8],
) -> Result<(Element, [Element; 5], blake3::Hash), String> {
    let (payload, coins) = body.split_at(l.payload_bytes());
    let words = l.reconstruct(payload)?;
    let width = l.limbs();
    let rows = l.ring_rows().map(|i| {
        f.trace_row(plan.gates[i], |id| {
            f.project_digits(&words[id * width..(id + 1) * width])
        })
        .unwrap()
    });
    let reserve = (0..h).map(|i| {
        let mut row = [ZERO; 5];
        for (j, x) in row[..3].iter_mut().enumerate() {
            let start = 64 * (j * h + i);
            *x = f.project_bytes(&coins[start..start + 64]);
        }
        row
    });
    let (mut table, live) = f.trace_table(rows.chain(reserve), 0)?;
    let size = 4 * table[0].len();
    let shift = f.coset_shift(size);
    let mut direct = table.clone();
    f.extend(&mut table, shift)?;
    let root = Trace::Residual(live).commitment(integer, f.tree(table).root());
    let x = f.outside_point(integer, root, size, shift)?;
    let claim = direct.each_mut().map(|col| {
        f.fft(col, true);
        horner(f, col, x)
    });
    Ok((x, claim, root))
}

fn audit(source: &str, values: &str, h: usize, r: usize) -> Result<(), String> {
    let p = Plan::parse(source)?;
    let ring = p.compile_ring()?;
    let layout = ring.retained()?;
    let span = frame::span(ring.plan(), h);
    let mut context = b"No/audit/gold-opening/v1".to_vec();
    context.extend(header(&p, ring.plan(), &layout, h, span));
    let mut body = ring.pack(values)?;
    let mut reader = blake3::Hasher::new()
        .update(b"disclosed reserve control")
        .finalize_xof();
    body.resize(layout.payload_bytes() + 192 * h, 0);
    reader.fill(&mut body[layout.payload_bytes()..]);
    let n = body.len();
    let begin = Instant::now();
    let (early, integer) = cyclic::early(&body, &context, r);
    let early_time = begin.elapsed();
    let begin = Instant::now();
    let f = &Field::select(&integer)?;
    let (x, claim, root) = claims(f, integer, ring.plan(), &layout, h, &body)?;
    let native_time = begin.elapsed();
    let begin = Instant::now();
    let request = request(f, &layout, h, x, claim)?;
    assert_eq!(request.coeff.len(), layout.payload_bytes() + 192 * h);
    let request_time = begin.elapsed();
    let begin = Instant::now();
    let mut binding = blake3::Hasher::new();
    binding.update(b"No/audit/gold-late/v1");
    binding.update(&integer);
    binding.update(root.as_bytes());
    binding.update(&f.bytes(x));
    for a in claim {
        binding.update(&f.bytes(a));
    }
    let seed = binding.finalize();
    let late = build(&body, &request);
    let late_time = begin.elapsed();
    let begin = Instant::now();
    assert_eq!(check(&request, &early[..n], &late), Some(()));
    let elapsed = begin.elapsed();
    let bytes: Vec<_> = early[..n]
        .iter()
        .map(|row| u8::try_from(value(row).unwrap().as_int()).unwrap())
        .collect();
    assert_eq!(bytes, body);
    cyclic::audit(&early, &request, late, r, seed.as_bytes());
    eprintln!("payload={} h={h} bytes={n} early={early_time:?} native={native_time:?} request={request_time:?} build={late_time:?} check={elapsed:?}",layout.payload_bytes());
    Ok(())
}

#[test]
fn full_rows() -> Result<(), String> {
    assert_eq!(G::MODULUS, u64::MAX - (1 << 32) + 2);
    audit(TRIANGLE, "$values 7 24 625 49 576 625", 1025, 2048)?;
    audit(TRIANGLE, "$values 15 20 625 225 400 625", 1025, 2048)?;
    // (2^256 - 1)^2 has a nonzero low limb and all high bits set.
    let x = no_numbers::decimal_limbs(vec![u32::MAX; 8]);
    let mut square = vec![u32::MAX; 16];
    square[..8].fill(0);
    square[0] = 1;
    square[8] -= 1;
    let y = no_numbers::decimal_limbs(square);
    let plan = "NO-NAT-1 512\nv\nv\nmul 0 0 1\neq 1 1\n";
    audit(plan, &format!("$values {x} {y}"), 0, 0)?;
    audit(plan, &format!("$values {x} {y}"), 0, 24)
}
