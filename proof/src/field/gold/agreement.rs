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
use crate::field::{entropy, fri::paired, merkle::Salts, padding::packet};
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
fn gold(word: [u8; 8]) -> Option<G> {
    G::try_from(word).ok()
}

// Each batch evaluates its columns independently on the same 4n grid.
// The bit commitment must precede the late packet and the helper batch.
pub(super) trait Helpers {
    fn extend<const W: usize, I: ExactSizeIterator<Item = G>>(
        &mut self,
        domain: &Domain,
        column: impl Fn(usize) -> I,
    ) -> Result<[Vec<G>; W], String>;
}

fn column<'a>(trace: &'a Trace<'_>, j: usize) -> impl ExactSizeIterator<Item = G> + 'a {
    (0..trace.helper.len()).map(move |i| {
        if j < 3 {
            trace.helper[i][j]
        } else {
            trace.sums[i].as_flattened()[j - 3]
        }
    })
}

pub(super) struct Cpu;

impl Helpers for Cpu {
    fn extend<const W: usize, I: ExactSizeIterator<Item = G>>(
        &mut self,
        domain: &Domain,
        column: impl Fn(usize) -> I,
    ) -> Result<[Vec<G>; W], String> {
        Ok(std::array::from_fn(|j| domain.extend(column(j).collect())))
    }
}

// Commit the prior exactly once. Each member has its own nonce, selected
// modulus, late trace, helpers, folds and independently derived query set.
pub(super) fn issue(
    shape: &Instance<'_>,
    body: &[u8],
    members: usize,
    rng: &mut impl Read,
    helpers: &mut impl Helpers,
    mut emit: impl FnMut([u8; 32], Proof) -> Result<(), String>,
) -> Result<(), String> {
    if members == 0 || (shape.mode == Mode::Padded && members != 1) {
        return Err("invalid Goldilocks member count".into());
    }
    let mut nonce = [0; 32];
    rng.read_exact(&mut nonce).map_err(|e| e.to_string())?;
    let witness = packet::Witness::read(shape, body)?;
    let n = shape.n;
    let domain = Domain::new(n);
    let padded = shape.mode == Mode::Padded;
    // Allocate the entire independent tape before committing any root.
    let [first_salts, trace_salts, aux_salts, last_salts, mask_salts] = if padded {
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
    if padded {
        let mut draw = entropy::draws(rng, 8 * (n - body.len()), gold);
        for x in bits[body.len()..].iter_mut().flatten() {
            *x = draw()?;
        }
    }
    let first = Tree::<G, 8>::with_salts(
        helpers.extend(&domain, |i| bits.iter().map(move |row| row[i]))?,
        first_salts,
    )?;
    let prior = Prior {
        domain,
        first,
        bits,
        body,
    };
    let mut salts = [trace_salts, aux_salts, last_salts, mask_salts];
    let mut fields = BTreeSet::new();
    for member in 0..members {
        if member != 0 {
            rng.read_exact(&mut nonce).map_err(|e| e.to_string())?;
        }
        // The only salted profile has a single member.
        let [trace_salts, aux_salts, last_salts, mask_salts] = std::mem::take(&mut salts);
        let pin = shape.pin(nonce, prior.first.root());
        let (late, bound) = packet::prove(shape, pin, &witness, [trace_salts, aux_salts], rng)?;
        if !fields.insert(bound.request.q) {
            return Err("repeated certified modulus".into());
        }
        let proof = prior.open(
            late,
            bound,
            [last_salts, mask_salts],
            padded.then_some(&mut *rng),
            helpers,
        )?;
        emit(nonce, proof)?;
    }
    Ok(())
}

struct Prior<'a> {
    domain: Domain,
    first: Tree<G, 8>,
    bits: Vec<[G; 8]>,
    body: &'a [u8],
}

impl Prior<'_> {
    fn open(
        &self,
        late: packet::Packet,
        bound: packet::Bound,
        [last_salts, mask_salts]: [Salts; 2],
        rng: Option<&mut impl Read>,
        helpers: &mut impl Helpers,
    ) -> Result<Proof, String> {
        let Self {
            domain,
            first,
            bits,
            body,
        } = self;
        let n = bits.len();
        let p = bound.request;
        let private = build(body, &p);
        check(&p, &bits[..body.len()], &private).ok_or("invalid local early witness")?;

        let count = super::layout::helper_count(n, body.len());
        let mut draws = rng.map(|r| entropy::draws(r, count + 6 * n, gold));
        let mut blinders = vec![G::ZERO; count];
        if let Some(draw) = draws.as_mut() {
            for x in &mut blinders {
                *x = draw()?;
            }
        }
        let mut pads = blinders.into_iter();
        let trace = Trace::pack(bits, &p, private, || pads.next().unwrap());
        if !trace.valid(&p) {
            return Err("invalid packed trace".into());
        }
        #[cfg(test)]
        if n == 256 {
            super::cyclic::off_grid(&trace, &p);
        }
        let last =
            Tree::<G, 27>::with_salts(helpers.extend(domain, |j| column(&trace, j))?, last_salts)?;
        drop(trace);
        drop(pads);
        let helper = last.root();
        let blind = if let Some(draw) = draws.as_mut() {
            let mut coefficients = Vec::with_capacity(4 * n);
            for _ in 0..2 * n {
                coefficients.push(E::new(draw()?, draw()?, draw()?));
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
        first.open_ref(indices.clone(), &mut opening);
        last.open(indices, &mut opening);
        if let Some(tree) = blind {
            tree.open(signs, &mut opening);
        }
        Ok(Proof {
            early: first.root(),
            late,
            helper,
            mask,
            opening,
        })
    }
}

// Return the actual modulus only after authentication, both arithmetic
// checks and exact consumption of the complete packet.
pub(super) fn verify(
    shape: &Instance<'_>,
    nonce: [u8; 32],
    proof: &Proof,
) -> Result<[u32; 8], String> {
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
    Ok(p.q)
}
