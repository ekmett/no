//! Internal late proof. Verifying it authenticates the sampled equations
//! and returns a *request* that still needs an early agreement proof.
//! No wire format, privacy guarantee or frequency claim.
use super::{horner, Element, Field, RATE, ZERO};
use crate::field::{fri::Statement, padding::Blend, Public, Table, Trace};
use blake3::{Hash, Hasher};
use std::collections::BTreeMap;

#[cfg(feature = "comparison")]
mod retained;
#[cfg(feature = "comparison")]
pub(in crate::field) use retained::{prove, verify};

#[derive(Clone)]
pub(in crate::field) struct Packet {
    pub(in crate::field) trace: Hash,
    pub(in crate::field) mask: Hash,
    pub(in crate::field) initial: Hash,
    pub(in crate::field) proof: Vec<u8>,
}

#[cfg(feature = "comparison")]
impl Packet {
    // Freeze all late messages, including both Merkle batches, before
    // sampling any early agreement weights.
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
    Agreement(Hash),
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
    fn quotient_weight(&self, f: &Field) -> Element {
        let mut first = Hasher::new();
        first.update(b"No/audit/masked-quotient/v1");
        first.update(self.table.as_bytes());
        first.update(&f.bytes(self.point));
        for value in self.claim {
            first.update(&f.bytes(value));
        }
        f.challenge(&first)
    }
}

fn batch<const W: usize>(
    f: &Field,
    size: usize,
    root: Hash,
    cells: &BTreeMap<usize, [Element; 1]>,
    input: &mut &[u8],
) -> Result<BTreeMap<usize, [Element; W]>, String> {
    let mut rows = BTreeMap::new();
    for &i in cells.keys() {
        let mut row = [ZERO; W];
        for x in &mut row {
            *x = f.read_cell(input)?;
        }
        rows.insert(i, row);
    }
    f.authenticate(size, root, &rows, input)?;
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
            Profile::Agreement(profile) => {
                h.update(b"No/gold/masked-pair/v1");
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

    pub(super) fn produce(&self, f: &Field, mut trace: Table) -> Result<(Packet, Opening), String> {
        let size = self.size();
        let n = size / 4;
        if trace.iter().any(|col| col.len() != n) {
            return Err("wrong masked trace length".into());
        }
        let shift = f.coset_shift(size);
        // Independent of the three reserve blocks in the early table.
        // The unblinded control fixes this entire oracle to zero.
        let mut mask = vec![ZERO; 2 * n];
        if self.reserved != 0 {
            let mut rng = std::io::BufReader::new(
                std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?,
            );
            for coefficient in &mut mask {
                *coefficient = f.random(&mut rng)?;
            }
        }
        // Even positions of the 8n-point extension give the 4n-point coset.
        let check = horner(f, &mask, shift);
        f.extend_coefficients(&mut mask, shift);
        let masks = f.tree([mask.into_iter().step_by(2).collect()]);
        debug_assert_eq!(masks.row(0), [check]);
        let mut direct = trace.clone();
        f.extend(&mut trace, shift)?;
        let tree = f.tree(trace);
        let (trace, mask) = (tree.root(), masks.root());
        let table = self.binding(trace, mask);
        let point = f.outside_point(self.integer, table, size, shift)?;
        let claim = direct.each_mut().map(|col| {
            f.fft(col, true);
            horner(f, col, point)
        });
        let opening = Opening {
            table,
            point,
            claim,
        };
        // Add M + (c-1)Q to the native Q + fifteen terms.
        let adjustment = f.sub(opening.quotient_weight(f), f.one);
        let mix = f.mix_parameters(self.integer, table, size, shift, claim);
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
        #[cfg(test)]
        if matches!(self.profile, Profile::Audit) {
            let mut coefficients = values.clone();
            f.fft(&mut coefficients, true);
            assert!(coefficients[2 * n..].iter().all(|&x| x == ZERO));
        }
        let initial = f.tree([values]);
        let statement = self.statement(shift, &opening, initial.root());
        let (mut proof, indices) = f.prove_fri(statement, initial)?;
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
        ))
    }

    pub(super) fn check(&self, f: &Field, packet: &Packet) -> Result<Opening, String> {
        let size = self.size();
        let n = size / 4;
        let shift = f.coset_shift(size);
        let table = self.binding(packet.trace, packet.mask);
        let point = f.outside_point(self.integer, table, size, shift)?;
        let mut input = packet.proof.as_slice();
        let mut claim = [ZERO; 5];
        for x in &mut claim {
            *x = f.read_cell(&mut input)?;
        }
        let opening = Opening {
            table,
            point,
            claim,
        };
        let statement = self.statement(shift, &opening, packet.initial);
        let domain = f.query_domain(size);
        let cells = f.verify_layers(statement, &domain, &mut input)?;
        let rows = batch::<5>(f, size, packet.trace, &cells, &mut input)?;
        let blind = batch::<1>(f, size, packet.mask, &cells, &mut input)?;
        if !input.is_empty() {
            return Err("trailing masked proof bytes".into());
        }

        // Independent equation on both signs of each authenticated pair.
        let c = opening.quotient_weight(f);
        let weights = f
            .mix_parameters(self.integer, table, size, shift, claim)
            .weights;
        let mut at = domain.ordered_points(size, shift);
        let mut powers = Vec::with_capacity(cells.len());
        let mut denominators = Vec::with_capacity(2 * cells.len());
        for &i in cells.keys() {
            let x = at(i)?;
            let xn = f.pow(x, n as u128);
            powers.push(xn);
            denominators.extend([f.sub(x, point), f.sub(xn, f.one)]);
        }
        f.invert_all(&mut denominators)?;
        for (((i, [value]), xn), inv) in cells
            .into_iter()
            .zip(powers)
            .zip(denominators.chunks_exact(2))
        {
            let row @ [a, b, d, add, mul] = rows[&i];
            let numerator = f.add(
                f.mul(add, f.sub(f.add(a, b), d)),
                f.mul(mul, f.sub(f.mul(a, b), d)),
            );
            let q = f.mul(numerator, inv[1]);
            let mask = blind[&i][0];
            if self.reserved == 0 && mask != ZERO {
                return Err("nonzero unblinded mask".into());
            }
            let mut total = f.add(mask, f.mul(c, q));
            for ((v, at_u), [r, s, t]) in row.into_iter().zip(claim).zip(weights) {
                total = f.add(total, f.mul(r, v));
                total = f.add(total, f.mul(s, f.mul(xn, v)));
                total = f.add(total, f.mul(t, f.mul(f.sub(v, at_u), inv[0])));
            }
            if total != value {
                return Err("masked composition mismatch".into());
            }
        }
        Ok(opening)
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
    let point = f.outside_point(integer, table, size, shift)?;
    let opening = Opening {
        table,
        point,
        claim,
    };
    // Every Merkle path authenticates and all FRI folds hold. This
    // polynomial is unrelated to the weighted arithmetic columns.
    let layer = f.tree([vec![ZERO; size]]);
    let initial = layer.root();
    let (mut proof, indices) = f.prove_fri(shape.statement(shift, &opening, initial), layer)?;
    rows.open(indices.clone(), &mut proof);
    blind.open(indices, &mut proof);
    let packet = Packet {
        trace,
        mask,
        initial,
        proof,
    };
    assert_eq!(
        shape.check(f, &packet).unwrap_err(),
        "masked composition mismatch"
    );
    Ok(())
}
