//! Internal late proof. Verifying it authenticates the sampled equations
//! and returns a *request* that still needs an early agreement proof.
//! No wire format, privacy guarantee or frequency claim.
use super::{horner, Element, Field, RATE, ZERO};
use crate::field::{
    entropy::draws, fold::Sampler, fri::Statement, padding::Blend, Public, Table, Trace,
};
use blake3::{Hash, Hasher};
use std::collections::BTreeMap;

use crate::field::merkle::{recover_with, Salts, Tag, Tree};
mod rotated;
#[cfg(feature = "comparison")]
use crate::field::gold::layout::Mode;
use rotated::{Reserve, Rotation};

#[cfg(feature = "comparison")]
mod retained;
#[cfg(feature = "comparison")]
pub(in crate::field) use retained::{prove, verify, Bound, Witness};

#[derive(Clone)]
pub(in crate::field) struct Packet {
    pub(in crate::field) trace: Hash,
    pub(in crate::field) mask: Hash,
    pub(in crate::field) initial: Hash,
    pub(in crate::field) proof: Vec<u8>,
}

#[cfg(feature = "comparison")]
impl Packet {
    // Version 1 plain retains the original complete-packet context.
    pub(in crate::field) fn context(&self, pin: [u8; 32]) -> [u8; 32] {
        *Hasher::new()
            .update(b"No/gold/late-packet/v1")
            .update(&pin)
            .update(self.trace.as_bytes())
            .update(self.mask.as_bytes())
            .update(self.initial.as_bytes())
            .update(&(self.proof.len() as u64).to_le_bytes())
            .update(&self.proof)
            .finalize()
            .as_bytes()
    }
}

pub(super) enum Profile {
    #[cfg(test)]
    Audit,
    #[cfg(feature = "comparison")]
    Agreement(Hash, Mode),
}

pub(super) struct Shape {
    pub(super) integer: [u8; 32],
    pub(super) active: usize,
    pub(super) reserved: usize,
    pub(super) profile: Profile,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Opening {
    pub(super) table: Hash,
    pub(super) point: Element,
    pub(super) claim: [Element; 5],
}

impl Opening {
    fn quotient_weight(&self, f: &Field) -> Result<Element, String> {
        let mut first = Hasher::new();
        first.update(b"No/audit/masked-quotient/v1");
        first.update(self.table.as_bytes());
        first.update(&f.bytes(self.point));
        for value in self.claim {
            first.update(&f.bytes(value));
        }
        Sampler::Gold.draw(f, &first)
    }
}

fn batch<const W: usize>(
    f: &Field,
    size: usize,
    root: Hash,
    tag: Tag,
    cells: &BTreeMap<usize, [Element; 1]>,
    input: &mut &[u8],
) -> Result<BTreeMap<usize, [Element; W]>, String> {
    let mut rows = BTreeMap::new();
    let mut salts = Salts::disclosed(tag);
    for &i in cells.keys() {
        salts.read(input)?;
        let mut row = [ZERO; W];
        for x in &mut row {
            *x = f.read_cell(input)?;
        }
        rows.insert(i, row);
    }
    if recover_with(f, size, &rows, input, &salts)? != root {
        return Err("Merkle authentication failed".into());
    }
    Ok(rows)
}

impl Shape {
    fn size(&self) -> usize {
        RATE * (self.active + self.reserved).next_power_of_two().max(2)
    }

    fn binding(&self, trace: Hash, mask: Hash) -> Hash {
        let mut h = Hasher::new();
        match &self.profile {
            #[cfg(feature = "comparison")]
            Profile::Agreement(profile, mode) => {
                h.update(match mode {
                    Mode::Plain => b"No/gold/masked-pair/v1",
                    Mode::Padded => b"No/gold/masked-pair/v3",
                });
                h.update(profile.as_bytes());
            }
            #[cfg(test)]
            Profile::Audit => {
                h.update(b"No/audit/masked-pair/v1");
            }
        }
        let layout = Trace::Residual(self.active);
        h.update(layout.commitment(self.integer, trace).as_bytes());
        h.update(&(self.reserved as u64).to_le_bytes());
        h.update(mask.as_bytes());
        h.finalize()
    }

    fn statement(&self, shift: Element, opening: &Opening, initial: Hash) -> Statement {
        Statement {
            sampler: Sampler::Gold,
            integer: self.integer,
            shift,
            openings: opening.claim,
            public: Public {
                trace: Trace::Residual(self.active),
                size: self.size(),
                table: opening.table,
                initial,
            },
        }
    }

    fn rotated(&self) -> bool {
        match self.profile {
            #[cfg(feature = "comparison")]
            Profile::Agreement(_, mode) => mode == Mode::Padded,
            #[cfg(test)]
            Profile::Audit => false,
        }
    }

    pub(super) fn produce(
        &self,
        f: &Field,
        trace: Table,
        salts: [Salts; 2],
        rng: &mut impl std::io::Read,
    ) -> Result<(Packet, Opening, Hasher), String> {
        if self.rotated() {
            self.produce_with::<4>(f, trace, salts, rng)
        } else {
            self.produce_with::<1>(f, trace, salts, rng)
        }
    }

    // W=1 authenticates just the mask. W=4 adds three rotated columns.
    fn produce_with<const W: usize>(
        &self,
        f: &Field,
        mut trace: Table,
        [trace_salts, aux_salts]: [Salts; 2],
        rng: &mut impl std::io::Read,
    ) -> Result<(Packet, Opening, Hasher), String> {
        let size = self.size();
        let n = size / 4;
        if trace.iter().any(|col| col.len() != n) {
            return Err("wrong masked trace length".into());
        }
        let shift = f.coset_shift(size);
        // Independent of the early keys. The unblinded control fixes
        // this entire oracle to zero.
        let mut aux: [Vec<Element>; W] = std::array::from_fn(|_| Vec::new());
        let mut reserve = None;
        if self.reserved == 0 {
            aux[0] = vec![ZERO; size];
        } else {
            let count = 2 * n + (W - 1) * self.reserved;
            let mut draw = draws(rng, count, |word| f.candidate(word));
            let mut mask = vec![ZERO; 2 * n];
            for coefficient in &mut mask {
                *coefficient = draw()?;
            }
            if W == 4 {
                reserve = Some(Reserve::prepare(
                    f,
                    self,
                    shift,
                    &mut trace,
                    &mut aux[1..],
                    draw,
                )?);
            }
            // The mask has 2n coefficients but uses the same 4n coset
            // as the trace. Evaluate on that grid directly.
            f.shifted_fft(&mut mask, shift, size);
            aux[0] = mask;
        }
        let masks = Tree::build_with(f, aux, aux_salts);
        let direct = f.extend_with_coefficients(&mut trace, shift);
        let tree = Tree::build_with(f, trace, trace_salts);
        let (trace, mask) = (tree.root(), masks.root());
        let table = self.binding(trace, mask);
        let point = f.outside_point(Sampler::Gold, self.integer, table, size, shift)?;
        let claim = direct.map(|col| horner(f, &col, point));
        let mut opening = Opening {
            table,
            point,
            claim,
        };
        let mut proof = Vec::new();
        let rotation = if let Some(reserve) = reserve {
            let (lambda, r) = reserve.claims(f, point);
            for x in r {
                proof.extend(f.bytes(x));
            }
            Some(Rotation::bind(f, &mut opening, lambda, r, size, shift)?)
        } else {
            None
        };
        // Add M + (c-1)Q to the native Q + fifteen terms.
        let adjustment = f.sub(opening.quotient_weight(f)?, f.one);
        let mix = f.mix_parameters(
            Sampler::Gold,
            self.integer,
            opening.table,
            size,
            shift,
            claim,
        )?;
        let mut quotient = Vec::new();
        let mut values = Blend {
            field: f,
            size,
            shift,
            point,
            mix,
            tree: &tree,
        }
        .host(Some(&mut quotient))?;
        for (i, v) in values.iter_mut().enumerate() {
            *v = f.add(masks.row(i)[0], f.add(*v, f.mul(adjustment, quotient[i])));
        }
        if let Some(rotation) = &rotation {
            let mut inv: Vec<_> = f
                .points(size, shift)
                .map(|x| f.sub(x, rotation.at))
                .collect();
            f.invert_all(&mut inv)?;
            let power = (2 * n - self.reserved) as u128;
            let mut xn = f.pow(shift, n as u128);
            let mut high = f.pow(shift, power);
            let fourth = f.generator(4);
            let step = f.pow(f.generator(size), power);
            for (i, (v, d)) in values.iter_mut().zip(inv).enumerate() {
                *v = f.add(*v, rotation.mix(f, &masks.row(i)[1..], d, xn, high));
                xn = f.mul(xn, fourth);
                high = f.mul(high, step);
            }
        }
        #[cfg(test)]
        if matches!(self.profile, Profile::Audit) {
            let mut coefficients = values.clone();
            f.fft(&mut coefficients, true);
            assert!(coefficients[2 * n..].iter().all(|&x| x == ZERO));
        }
        let initial = f.tree([values]);
        let statement = self.statement(shift, &opening, initial.root());
        let (native, indices, draw) = f.prove_fri(statement, initial)?;
        proof.extend(native);
        if let Some(rotation) = rotation {
            rotation.reduce(f, self, &mut opening);
        }
        tree.open(indices.clone(), &mut proof);
        masks.open(indices, &mut proof);
        Ok((
            Packet {
                trace,
                mask,
                initial: statement.public.initial,
                proof,
            },
            opening,
            draw,
        ))
    }

    pub(super) fn check(
        &self,
        f: &Field,
        packet: &Packet,
        tags: [Tag; 2],
    ) -> Result<(Opening, Hasher), String> {
        if self.rotated() {
            self.check_with::<4>(f, packet, tags)
        } else {
            self.check_with::<1>(f, packet, tags)
        }
    }

    fn check_with<const W: usize>(
        &self,
        f: &Field,
        packet: &Packet,
        tags: [Tag; 2],
    ) -> Result<(Opening, Hasher), String> {
        let size = self.size();
        let n = size / 4;
        let shift = f.coset_shift(size);
        let table = self.binding(packet.trace, packet.mask);
        let point = f.outside_point(Sampler::Gold, self.integer, table, size, shift)?;
        let mut input = packet.proof.as_slice();
        let mut r = [ZERO; 3];
        if W == 4 {
            for x in &mut r {
                *x = f.read_cell(&mut input)?;
            }
        }
        let mut claim = [ZERO; 5];
        for x in &mut claim {
            *x = f.read_cell(&mut input)?;
        }
        let mut opening = Opening {
            table,
            point,
            claim,
        };
        let rotation = if W == 4 {
            let lambda = rotated::rotation(f, size, shift)?;
            Some(Rotation::bind(f, &mut opening, lambda, r, size, shift)?)
        } else {
            None
        };
        let statement = self.statement(shift, &opening, packet.initial);
        let domain = f.query_domain(size);
        let (cells, draw) = f.verify_layers(statement, &domain, &mut input)?;
        let rows = batch::<5>(f, size, packet.trace, tags[0], &cells, &mut input)?;
        let blind = batch::<W>(f, size, packet.mask, tags[1], &cells, &mut input)?;
        if !input.is_empty() {
            return Err("trailing masked proof bytes".into());
        }

        // Use the same native quotient and fifteen terms at both signs.
        let adjustment = f.sub(opening.quotient_weight(f)?, f.one);
        let mix = f.mix_parameters(
            Sampler::Gold,
            self.integer,
            opening.table,
            size,
            shift,
            claim,
        )?;
        let mut at = domain.ordered_points(size, shift);
        let mut denominators = Vec::with_capacity(cells.len());
        let mut extra = Vec::new();
        let mut powers = Vec::new();
        for &i in cells.keys() {
            let x = at(i)?;
            denominators.push(f.sub(x, point));
            if let Some(rotation) = &rotation {
                extra.push(f.sub(x, rotation.at));
                powers.push(f.pow(x, (2 * n - self.reserved) as u128));
            }
        }
        f.invert_all(&mut denominators)?;
        if rotation.is_some() {
            f.invert_all(&mut extra)?;
        }
        for (j, ((i, [value]), inv)) in cells.into_iter().zip(denominators).enumerate() {
            let (q, base) = f.compose_row(&mix, i, rows[&i], inv);
            let aux = &blind[&i];
            if self.reserved == 0 && aux[0] != ZERO {
                return Err("nonzero unblinded mask".into());
            }
            let mut total = f.add(aux[0], f.add(base, f.mul(adjustment, q)));
            if let Some(rotation) = &rotation {
                total = f.add(
                    total,
                    rotation.mix(f, &aux[1..], extra[j], mix.powers[i % 4], powers[j]),
                );
            }
            if total != value {
                return Err("masked composition mismatch".into());
            }
        }
        if let Some(rotation) = rotation {
            rotation.reduce(f, self, &mut opening);
        }
        Ok((opening, draw))
    }
}

#[test]
fn unrelated_low_degree_layer() -> Result<(), String> {
    let integer = [7; 32];
    let shape = Shape {
        integer,
        active: 2,
        reserved: 0,
        profile: Profile::Audit,
    };
    let f = &Field::select(&integer)?;
    let size = shape.size();
    let shift = f.coset_shift(size);
    let claim = [f.one, f.one, f.encode(2), f.one, ZERO];
    let rows = f.tree(claim.map(|x| vec![x; size]));
    let blind = f.tree([vec![ZERO; size]]);
    let (trace, mask) = (rows.root(), blind.root());
    let table = shape.binding(trace, mask);
    let point = f.outside_point(Sampler::Gold, integer, table, size, shift)?;
    let opening = Opening {
        table,
        point,
        claim,
    };
    // Every Merkle path authenticates and all FRI folds hold. This
    // polynomial is unrelated to the weighted arithmetic columns.
    let layer = f.tree([vec![ZERO; size]]);
    let initial = layer.root();
    let (mut proof, indices, _) = f.prove_fri(shape.statement(shift, &opening, initial), layer)?;
    rows.open(indices.clone(), &mut proof);
    blind.open(indices, &mut proof);
    let packet = Packet {
        trace,
        mask,
        initial,
        proof,
    };
    assert_eq!(
        shape.check(f, &packet, Default::default()).unwrap_err(),
        "masked composition mismatch"
    );
    Ok(())
}
