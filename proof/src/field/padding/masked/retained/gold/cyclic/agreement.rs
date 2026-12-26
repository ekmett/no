//! Bind the early rows before q and batch the 177 tests only after
//! the complete native packet and every later oracle have been fixed.
mod sampled;

use super::{
    super::{bits, build, check},
    bias,
    domain::Domain,
    residual, Bias, Params, Row, Trace, HELP,
};
use crate::{
    field::{
        fri::{paired, DRAWS},
        gold::{
            challenge, fri,
            merkle::{read_rows, Tree},
            root, E, G, SHIFT,
        },
        padding::masked::packet,
    },
    Plan,
};
use blake3::{Hash, Hasher};
use std::{collections::BTreeSet, io::Read};
use winterfell::math::{ExtensionOf, FieldElement};

pub(in crate::field) struct Proof {
    pub(in crate::field) early: Hash,
    pub(in crate::field) late: packet::Packet,
    pub(in crate::field) helper: Hash,
    pub(in crate::field) mask: Option<Hash>,
    pub(in crate::field) opening: Vec<u8>,
}

struct Shape {
    context: Hasher,
    bytes: usize,
    n: usize,
}

impl Shape {
    fn new(source: &Plan, h: usize, r: usize, nonce: [u8; 32]) -> Result<Self, String> {
        let ring = source.compile_ring()?;
        let layout = ring.retained()?;
        let bytes = h
            .checked_mul(192)
            .and_then(|n| n.checked_add(layout.payload_bytes()))
            .filter(|&n| n <= 1 << 20)
            .ok_or("oversized early input")?;
        let n = (bytes
            .max(HELP)
            .checked_add(r)
            .filter(|&n| n < 1 << 18)
            .ok_or("oversized early reserve")?
            + 1)
        .next_power_of_two();
        let mut context = Hasher::new();
        context.update(b"No/gold/early-masked/v1");
        context.update(&source.digest());
        context.update(&ring.plan().digest());
        context.update(&nonce);
        for x in [
            h,
            r,
            bytes,
            n,
            4 * n,
            HELP,
            8,
            27,
            177,
            DRAWS,
            layout.ring_rows().count(),
            layout.coordinates().count(),
        ] {
            context.update(&(x as u64).to_le_bytes());
        }
        for (id, width) in layout.coordinates() {
            context.update(&(id as u64).to_le_bytes());
            context.update(&(width as u64).to_le_bytes());
        }
        for x in [root(4 * n), SHIFT] {
            context.update(&x.as_int().to_le_bytes());
        }
        Ok(Self { context, bytes, n })
    }
    fn pin(&self, early: Hash) -> [u8; 32] {
        *self
            .context
            .clone()
            .update(early.as_bytes())
            .finalize()
            .as_bytes()
    }
}

// EarlyAgreement.columnsFor. First 35 trace columns paired with x^n
// multiples, then 11 local quotients, then 48 quotient pairs.
struct Mix {
    context: Hash,
    factors: [[E; 94]; 4],
    digits: [(E, E); 24],
    bias: Bias,
}

impl Mix {
    fn new(n: usize, late: [u8; 32], helper: Hash, mask: Option<Hash>, bias: Bias) -> Self {
        let mut h = Hasher::new();
        h.update(b"No/gold/agreement/v1");
        h.update(&late);
        h.update(helper.as_bytes());
        h.update(&[mask.is_some() as u8]);
        if let Some(m) = mask {
            h.update(m.as_bytes());
        }
        let mut stream = h.clone().update(b"weights").finalize_xof();
        let weights: [E; 177] = std::array::from_fn(|_| challenge(&mut stream));
        let factors = std::array::from_fn(|phase| {
            let xn = (SHIFT * root(4 * n).exp(phase as u64)).exp(n as u64);
            let inv = (xn - G::ONE).inv();
            let mut w = weights.into_iter();
            std::array::from_fn(|k| {
                let mut term = w.next().unwrap();
                if !(35..46).contains(&k) {
                    term += w.next().unwrap().mul_base(xn);
                }
                if k < 35 {
                    term
                } else {
                    term.mul_base(inv)
                }
            })
        });
        Self {
            context: h.update(b"fri").finalize(),
            factors,
            digits: std::array::from_fn(|k| {
                let i = weights.len() - 2 * 24 + 2 * k;
                (weights[i], weights[i + 1])
            }),
            bias,
        }
    }

    fn at(&self, i: usize, u: Row, v: Row, p: &Params, mask: E) -> E {
        let q = residual(&u, &v, p, &self.bias);
        self.factors[i % 4]
            .iter()
            .zip(u.into_iter().chain(q))
            .fold(mask, |sum, (w, x)| sum + w.mul_base(x))
    }
}

fn join(first: [G; 8], last: [G; 27]) -> Row {
    let mut row = [G::ZERO; 35];
    row[..8].copy_from_slice(&first);
    row[8..].copy_from_slice(&last);
    row
}

fn rotations(signs: &BTreeSet<usize>, size: usize) -> BTreeSet<usize> {
    signs.iter().flat_map(|&i| [i, (i + 4) % size]).collect()
}
fn fresh(rng: &mut impl Read) -> Result<G, String> {
    loop {
        let mut b = [0; 8];
        rng.read_exact(&mut b).map_err(|e| e.to_string())?;
        if let Ok(x) = G::try_from(b) {
            return Ok(x);
        }
    }
}

pub(in crate::field) fn prove(
    source: &Plan,
    h: usize,
    r: usize,
    nonce: [u8; 32],
    body: &[u8],
) -> Result<Proof, String> {
    let shape = Shape::new(source, h, r, nonce)?;
    let n = shape.n;
    if body.len() != shape.bytes {
        return Err("wrong early body length".into());
    }
    let domain = Domain::new(n);
    let mut rng = if r > 0 {
        Some(std::io::BufReader::new(
            std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?,
        ))
    } else {
        None
    };
    let mut bits: Vec<[G; 8]> = body.iter().map(|&x| bits(x.into())).collect();
    bits.resize(n, [G::ZERO; 8]);
    if let Some(rng) = rng.as_mut() {
        for x in bits[body.len()..].iter_mut().flatten() {
            *x = fresh(rng)?;
        }
    }
    let first = Tree::<G, 8>::new(std::array::from_fn(|i| {
        domain.extend(bits.iter().map(|row| row[i]).collect())
    }))?;
    let early = first.root();
    let pin = shape.pin(early);
    let (late, p) = packet::prove(source, h, pin, body)?;
    let private = build(body, &p);
    check(&p, &bits[..shape.bytes], &private).ok_or("invalid local early witness")?;

    let count = 3 * (n - HELP) + 24 * (n - shape.bytes.max(HELP));
    let mut blinders = vec![G::ZERO; count];
    if let Some(rng) = rng.as_mut() {
        for x in &mut blinders {
            *x = fresh(rng)?;
        }
    }
    let mut pads = blinders.into_iter();
    let trace = Trace::pack(&bits, &p, private, || pads.next().unwrap());
    if !trace.valid(&p) {
        return Err("invalid packed trace".into());
    }
    #[cfg(test)]
    if n == 256 {
        super::off_grid(&trace, &p);
    }
    let last = Tree::<G, 27>::new(std::array::from_fn(|j| {
        domain.extend(
            (0..n)
                .map(|i| {
                    if j < 3 {
                        trace.helper[i][j]
                    } else {
                        trace.sums[i].as_flattened()[j - 3]
                    }
                })
                .collect(),
        )
    }))?;
    drop(trace);
    drop(bits);
    drop(pads);
    let helper = last.root();
    let blind = if let Some(rng) = rng.as_mut() {
        let mut coefficients = Vec::with_capacity(4 * n);
        for _ in 0..2 * n {
            coefficients.push(E::new(fresh(rng)?, fresh(rng)?, fresh(rng)?));
        }
        Some(Tree::<E, 1>::new([domain.mask(coefficients)])?)
    } else {
        None
    };
    let mask = blind.as_ref().map(|tree| tree.root());
    let mix = Mix::new(n, late.context(pin), helper, mask, bias(&p));
    let mut mixed = vec![E::ZERO; 4 * n];
    let row = |i| join(first.row(i), last.row(i));
    // Visit each coset in rotation order. Reuse the previously read
    // successor when it becomes the current row.
    let mut previous = None;
    mix.visit_public(
        n,
        &p,
        |phase| (phase..4 * n).step_by(4),
        |i, s, digit| {
            let mask = blind.as_ref().map_or(E::ZERO, |t| t.row(i)[0]);
            let u = if i < 4 { row(i) } else { previous.unwrap() };
            let v = row((i + 4) % (4 * n));
            mixed[i] = mix.at_public(i, u, v, s, digit, mask);
            previous = Some(v);
        },
    );
    let mut opening = Vec::new();
    let draws = fri::prove(mix.context, n, mixed, &mut opening)?;
    let signs = paired(&draws, 4 * n);
    let indices = rotations(&signs, 4 * n);
    first.open(indices.clone(), &mut opening);
    last.open(indices, &mut opening);
    if let Some(tree) = blind {
        tree.open(signs, &mut opening);
    }
    Ok(Proof {
        early,
        late,
        helper,
        mask,
        opening,
    })
}

pub(in crate::field) fn verify(
    source: &Plan,
    h: usize,
    r: usize,
    nonce: [u8; 32],
    proof: &Proof,
) -> Result<(), String> {
    let shape = Shape::new(source, h, r, nonce)?;
    if proof.mask.is_some() != (r > 0) {
        return Err("wrong Goldilocks mask mode".into());
    }
    let n = shape.n;
    let pin = shape.pin(proof.early);
    let p = packet::verify(source, h, pin, &proof.late)?;
    let mix = Mix::new(
        n,
        proof.late.context(pin),
        proof.helper,
        proof.mask,
        bias(&p),
    );
    let mut input = &proof.opening[..];
    let fri = fri::verify(mix.context, n, &mut input)?;
    let signs = paired(&fri.draws, 4 * n);
    let indices = rotations(&signs, 4 * n);
    let first = read_rows::<G, 8>(4 * n, proof.early, indices.clone(), &mut input)?;
    let last = read_rows::<G, 27>(4 * n, proof.helper, indices, &mut input)?;
    let blind = proof
        .mask
        .map(|root| read_rows::<E, 1>(4 * n, root, signs.clone(), &mut input))
        .transpose()?;
    if !input.is_empty() {
        return Err("trailing agreement bytes".into());
    }
    let row = |i| join(first[&i], last[&i]);
    let mut checked = 0;
    mix.visit_public(
        n,
        &p,
        |phase| signs.iter().copied().filter(move |i| i % 4 == phase),
        |i, x, digit| {
            if let Some(&value) = fri.mixed.get(&i) {
                let m = blind.as_ref().map_or(E::ZERO, |t| t[&i][0]);
                if mix.at_public(i, row(i), row((i + 4) % (4 * n)), x, digit, m) == value {
                    checked += 1;
                }
            }
        },
    );
    if checked != signs.len() {
        return Err("wrong Goldilocks composition".into());
    }
    Ok(())
}
