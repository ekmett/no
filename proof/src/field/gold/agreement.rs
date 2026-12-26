//! Bind the early rows before q and batch the 177 tests only after
//! the complete native packet and every later oracle have been fixed.
mod sampled;

use super::{
    challenges,
    cyclic::{bias, residual, Bias, Params, Row, Trace, HELP},
    domain::Domain,
    fri,
    layout::{Instance, Mode},
    merkle::{read_with, Tree},
    request::{bits, build, check},
    root, E, G, SHIFT,
};
use crate::field::{fri::paired, merkle::Salts, padding::packet};
use blake3::{Hash, Hasher};
use std::{collections::BTreeSet, io::Read};
use winterfell::math::{ExtensionOf, FieldElement};

#[cfg(all(test, feature = "experimental-gold"))]
mod parity;

pub(super) struct Proof {
    pub(super) early: Hash,
    pub(super) late: packet::Packet,
    pub(super) helper: Hash,
    pub(super) mask: Option<Hash>,
    pub(super) opening: Vec<u8>,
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
    fn new(
        n: usize,
        late: [u8; 32],
        helper: Hash,
        mask: Option<Hash>,
        bias: Bias,
    ) -> Result<Self, String> {
        let mut h = Hasher::new();
        h.update(if mask.is_some() {
            b"No/gold/agreement/v3"
        } else {
            b"No/gold/agreement/v1"
        });
        h.update(&late);
        h.update(helper.as_bytes());
        h.update(&[mask.is_some() as u8]);
        if let Some(m) = mask {
            h.update(m.as_bytes());
        }
        let weights = challenges::<177>(h.clone().update(b"weights").finalize_xof(), 1024)?;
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
        Ok(Self {
            context: h.update(b"fri").finalize(),
            factors,
            digits: std::array::from_fn(|k| {
                let i = weights.len() - 2 * 24 + 2 * k;
                (weights[i], weights[i + 1])
            }),
            bias,
        })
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

pub(super) fn prove(shape: &Instance<'_>, nonce: [u8; 32], body: &[u8]) -> Result<Proof, String> {
    let n = shape.n;
    if body.len() != shape.bytes {
        return Err("wrong early body length".into());
    }
    let domain = Domain::new(n);
    let mut rng = if shape.mode == Mode::Padded {
        Some(std::io::BufReader::new(
            std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?,
        ))
    } else {
        None
    };
    // Allocate the entire independent tape before committing any root.
    let [first_salts, trace_salts, aux_salts, last_salts, mask_salts] =
        if let Some(rng) = rng.as_mut() {
            let [bits, helpers, mask] = shape.gold_tags(nonce);
            let [trace, aux] = shape.native_tags(nonce);
            [
                Salts::draw(bits, 4 * n, rng)?,
                Salts::draw(trace, 4 * shape.late, rng)?,
                Salts::draw(aux, 4 * shape.late, rng)?,
                Salts::draw(helpers, 4 * n, rng)?,
                Salts::draw(mask, 4 * n, rng)?,
            ]
        } else {
            Default::default()
        };
    let mut bits: Vec<[G; 8]> = body.iter().map(|&x| bits(x.into())).collect();
    bits.resize(n, [G::ZERO; 8]);
    if let Some(rng) = rng.as_mut() {
        for x in bits[body.len()..].iter_mut().flatten() {
            *x = fresh(rng)?;
        }
    }
    let first = Tree::<G, 8>::with_salts(
        std::array::from_fn(|i| domain.extend(bits.iter().map(|row| row[i]).collect())),
        first_salts,
    )?;
    let early = first.root();
    let pin = shape.pin(nonce, early);
    let (late, bound) = packet::prove(shape, pin, body, [trace_salts, aux_salts])?;
    let p = bound.request;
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
        super::cyclic::off_grid(&trace, &p);
    }
    let last = Tree::<G, 27>::with_salts(
        std::array::from_fn(|j| {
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
        }),
        last_salts,
    )?;
    drop(trace);
    drop(bits);
    drop(pads);
    let helper = last.root();
    let blind = if let Some(rng) = rng.as_mut() {
        let mut coefficients = Vec::with_capacity(4 * n);
        for _ in 0..2 * n {
            coefficients.push(E::new(fresh(rng)?, fresh(rng)?, fresh(rng)?));
        }
        Some(Tree::<E, 1>::with_salts(
            [domain.mask(coefficients)],
            mask_salts,
        )?)
    } else {
        None
    };
    let mask = blind.as_ref().map(|tree| tree.root());
    let mix = Mix::new(n, bound.context, helper, mask, bias(&p))?;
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

pub(super) fn verify(shape: &Instance<'_>, nonce: [u8; 32], proof: &Proof) -> Result<(), String> {
    if proof.mask.is_some() != (shape.mode == Mode::Padded) {
        return Err("wrong Goldilocks mask mode".into());
    }
    let n = shape.n;
    let pin = shape.pin(nonce, proof.early);
    let bound = packet::verify(shape, pin, &proof.late, shape.native_tags(nonce))?;
    let p = bound.request;
    let [bits, helpers, mask] = shape.gold_tags(nonce);
    let mix = Mix::new(n, bound.context, proof.helper, proof.mask, bias(&p))?;
    let mut input = &proof.opening[..];
    let fri = fri::verify(mix.context, n, &mut input)?;
    let signs = paired(&fri.draws, 4 * n);
    let indices = rotations(&signs, 4 * n);
    let first = read_with::<G, 8>(4 * n, proof.early, indices.clone(), &mut input, bits)?;
    let last = read_with::<G, 27>(4 * n, proof.helper, indices, &mut input, helpers)?;
    let blind = proof
        .mask
        .map(|root| read_with::<E, 1>(4 * n, root, signs.clone(), &mut input, mask))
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
