//! Runtime-field trace extension, composition and padding. The disclosed
//! diagnostic uses full records. The experimental packet verifies samples.
use super::{canonical, mont, Element, Field, Public, Table, Trace, ZERO};
use crate::plan::{Gate, Row};
use std::io::Read;

#[cfg(test)]
pub(super) mod masked;
#[cfg(any(test, feature = "experimental-gold"))]
pub(super) mod packet;

#[cfg(any(test, feature = "experimental-gold"))]
fn horner(f: &Field, coefficients: &[Element], x: Element) -> Element {
    coefficients
        .iter()
        .rev()
        .fold(ZERO, |v, &a| f.add(f.mul(v, x), a))
}

pub(super) const RATE: usize = 4;

type Openings = Result<[Element; 5], String>;
pub(crate) const HORNER: Option<fn(Element) -> Openings> = None;

pub struct Certificate {
    pub report: String,
    pub statement: String,
    pub proof: Vec<u8>,
}

// Extension may retain the coset table for one later use. The caller
// can only request composition after committing and opening that table.
pub(crate) trait Extended {
    fn blend(self, job: Blend<'_>) -> Result<Vec<Element>, String>;
}

impl Extended for () {
    fn blend(self, job: Blend<'_>) -> Result<Vec<Element>, String> {
        job.host(None)
    }
}

pub(crate) struct Blend<'a> {
    pub(super) field: &'a Field,
    pub(super) size: usize,
    pub(super) shift: Element,
    pub(super) point: Element,
    pub(super) mix: super::composition::Mix,
    tree: &'a super::merkle::Tree<'a, 5>,
}

impl Blend<'_> {
    pub(super) fn host(self, mut audit: Option<&mut Vec<Element>>) -> Result<Vec<Element>, String> {
        let mut inverses: Vec<_> = self
            .field
            .points(self.size, self.shift)
            .map(|x| self.field.sub(x, self.point))
            .collect();
        self.field.invert_all(&mut inverses)?;
        let mut blended = Vec::with_capacity(self.size);
        for (i, inv) in inverses.into_iter().enumerate() {
            let (q, value) = self.field.compose_row(&self.mix, i, self.tree.row(i), inv);
            blended.push(value);
            if let Some(ref mut quotient) = audit {
                quotient.push(q);
            }
        }
        Ok(blended)
    }
}

impl Field {
    pub(super) fn inverse(&self, x: Element) -> Element {
        // q - 2 = (k - 1) * 2^128 + (2^128 - 1).
        let k = u128::from(self.q[2]) | (u128::from(self.q[3]) << 64);
        let mut high = self.pow(x, k - 1);
        for _ in 0..128 {
            high = self.mul(high, high);
        }
        self.mul(high, self.pow(x, u128::MAX))
    }
    fn random(&self, rng: &mut impl Read) -> Result<Element, String> {
        loop {
            let mut bytes = [0u8; 32];
            rng.read_exact(&mut bytes).map_err(|e| e.to_string())?;
            bytes[31] &= 0x3f;
            let limbs = std::array::from_fn(|i| {
                u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap())
            });
            if canonical(limbs, self.q) == limbs {
                return Ok(Element(mont(limbs, self.r2, self.q)));
            }
        }
    }
    fn extend_coefficients(&self, v: &mut Vec<Element>, shift: Element) {
        self.shifted_fft(v, shift, v.len() * RATE);
    }
    fn shifted_fft(&self, v: &mut Vec<Element>, shift: Element, size: usize) {
        assert!(size >= v.len());
        let mut power = self.one;
        for x in v.iter_mut() {
            *x = self.mul(*x, power);
            power = self.mul(power, shift);
        }
        v.resize(size, ZERO);
        self.fft(v, false);
    }
    // Columns X, Y, Z and the two public opcode selectors. Equality
    // lowers to X + 0 = Y. Order tests remain exact in the host checker.
    pub(crate) fn trace_row(
        &self,
        gate: Gate,
        at: impl Fn(usize) -> Element,
    ) -> Option<[Element; 5]> {
        Some(self.gather(gate.row()?, at))
    }
    pub(crate) fn gather(&self, row: Row, at: impl FnMut(usize) -> Element) -> [Element; 5] {
        row.gather(ZERO, self.one, at)
    }
    pub(crate) fn trace_rows(
        &self,
        events: &[Gate],
        at: impl Fn(usize) -> Element,
        reserved: usize,
    ) -> Result<([Vec<Element>; 5], usize), String> {
        self.trace_table(
            events.iter().filter_map(|&gate| self.trace_row(gate, &at)),
            reserved,
        )
    }
    pub(crate) fn trace_table(
        &self,
        rows: impl Iterator<Item = [Element; 5]>,
        reserved: usize,
    ) -> Result<([Vec<Element>; 5], usize), String> {
        let mut table: [Vec<Element>; 5] = std::array::from_fn(|_| Vec::new());
        for row in rows {
            for (col, value) in table.iter_mut().zip(row) {
                col.push(value);
            }
        }
        let used = table[0].len();
        if reserved > 4096 {
            return Err("too many experimental random rows".into());
        }
        let n = (used + reserved).next_power_of_two().max(2);
        for col in &mut table {
            col.resize(n, ZERO);
        }
        if reserved > 0 {
            let mut rng = std::io::BufReader::new(
                std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?,
            );
            for col in &mut table[..3] {
                for x in &mut col[used..used + reserved] {
                    *x = self.random(&mut rng)?;
                }
            }
        }
        Ok((table, used))
    }
    pub(crate) fn audit(
        &self,
        events: &[Gate],
        f: &[Element],
        audit: Option<usize>,
        integer_root: [u8; 32],
    ) -> Result<Certificate, String> {
        let reserved = audit.unwrap_or(0);
        let (table, used) = self.trace_rows(events, |i| f[i], reserved)?;
        let n = table[0].len();
        if used == 0 {
            return Err("padding audit needs at least one ring gate".into());
        }
        let mut certificate = self.quotient(
            table,
            integer_root,
            Trace::Expanded,
            audit.is_some(),
            HORNER,
        )?;
        certificate.report = format!(
            "ring_rows={used} random_rows={reserved} alignment_rows={} domain={n} quotient={}",
            n - used - reserved,
            certificate.report
        );
        Ok(certificate)
    }

    pub(crate) fn extend(&self, table: &mut Table, shift: Element) -> Result<(), String> {
        for col in table {
            self.fft(col, true);
            self.extend_coefficients(col, shift);
        }
        Ok(())
    }

    // The opening point is derived from the extended table. Retain
    // the coefficients until then so Horner needs no second inverse FFT.
    fn extend_with_coefficients(&self, table: &mut Table, shift: Element) -> Table {
        for col in &mut *table {
            self.fft(col, true);
        }
        let coeff = table.clone();
        for col in table {
            self.extend_coefficients(col, shift);
        }
        coeff
    }

    pub(crate) fn quotient(
        &self,
        table: Table,
        integer_root: [u8; 32],
        trace: Trace,
        audit: bool,
        open: Option<impl FnOnce(Element) -> Openings>,
    ) -> Result<Certificate, String> {
        self.quotient_with(table, integer_root, trace, audit, open, Self::extend)
    }

    pub(crate) fn quotient_with<C: Extended>(
        &self,
        mut table: Table,
        integer_root: [u8; 32],
        trace: Trace,
        audit: bool,
        open: Option<impl FnOnce(Element) -> Openings>,
        extend: impl FnOnce(&Self, &mut Table, Element) -> Result<C, String>,
    ) -> Result<Certificate, String> {
        let n = table[0].len();
        let size = n * RATE;
        let shift = self.coset_shift(size);
        // The tape opens after the commitment, so its extension needs no
        // coefficient copy. Horner keeps the coefficients instead.
        let (coeff, extended) = if open.is_some() {
            (None, Some(extend(self, &mut table, shift)?))
        } else {
            (Some(self.extend_with_coefficients(&mut table, shift)), None)
        };
        let tree = self.tree(table);
        let table_root = trace.commitment(integer_root, tree.root());
        let point = self.outside_point(integer_root, table_root, size, shift)?;
        let openings = match open {
            Some(replay) => replay(point)?,
            None => coeff.unwrap().map(|v| {
                v.iter()
                    .rev()
                    .fold(ZERO, |acc, &c| self.add(self.mul(acc, point), c))
            }),
        };
        let mix = self.mix_parameters(integer_root, table_root, size, shift, openings);
        let job = Blend {
            field: self,
            size,
            shift,
            point,
            mix,
            tree: &tree,
        };
        let mut quotient = Vec::new();
        let blended = match extended {
            Some(result) if !audit => result.blend(job)?,
            _ => job.host(audit.then_some(&mut quotient))?,
        };

        // The sampled prover folds evaluations directly. Keep the independent
        // tight quotient and coefficient calculation for explicit audits.
        let report = if audit {
            let mut hash = blake3::Hasher::new();
            for &x in &quotient {
                hash.update(&self.bytes(x));
            }
            let mut coeff = quotient.clone();
            self.fft(&mut coeff, true);
            if coeff[2 * n - 2..].iter().any(|&v| v != ZERO) {
                return Err("constraint quotient exceeds degree bound".into());
            }
            let log =
                self.audit_folds(integer_root, table_root, quotient, coeff, shift, 2 * n - 2)?;
            format!("{} {log}", hash.finalize().to_hex())
        } else {
            String::new()
        };
        let initial = self.tree([blended]);
        let statement = super::fri::Statement {
            integer: integer_root,
            openings,
            public: Public {
                trace,
                table: table_root,
                initial: initial.root(),
                size,
            },
            shift,
        };
        let (mut proof, indices, _) = self.prove_fri(statement, initial)?;
        tree.open(indices, &mut proof);
        let certificate = Certificate {
            report: format!("{report} fri_bytes={}", proof.len()),
            statement: statement.public.external(),
            proof,
        };
        self.verify_quotient_fri(integer_root, statement.public, &certificate.proof, None)?;
        Ok(certificate)
    }
}

#[test]
fn selectors_gate_only_the_inactive_rows() {
    let f = Field::select(&[0x75; 32]).unwrap();
    let o = f.one;
    let z = ZERO;
    let mut rows = [vec![o, o], vec![o, o], vec![o, z], vec![z, z], vec![o, z]];
    assert!(f
        .quotient(rows.clone(), [0; 32], Trace::Expanded, true, HORNER)
        .is_ok());
    rows[4][1] = o;
    assert!(f
        .quotient(rows.clone(), [0; 32], Trace::Expanded, true, HORNER)
        .is_err());
    rows[4][1] = z;
    rows[2][0] = z;
    assert!(f
        .quotient(rows, [0; 32], Trace::Expanded, true, HORNER)
        .is_err());
}

#[test]
fn mask_uses_the_trace_coset() {
    let f = Field::select(&[0x75; 32]).unwrap();
    for n in [2, 8, 256] {
        let shift = f.coset_shift(4 * n);
        let mut mask: Vec<_> = (0..2 * n).map(|i| f.encode((i + 1) as u128)).collect();
        let mut wide = mask.clone();
        let first = horner(&f, &mask, shift);
        f.extend_coefficients(&mut wide, shift);
        f.shifted_fft(&mut mask, shift, 4 * n);
        assert_eq!(mask[0], first);
        assert!(mask.into_iter().eq(wide.into_iter().step_by(2)));
    }
}
