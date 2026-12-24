//! Algebraic control for hiding rows on the runtime field.
//! Public diagnostic only. Full input records and their digests are exposed.
use super::{canonical, mont, Element, Field, ZERO};
use std::io::Read;

const RATE: usize = 4;

pub struct Certificate {
    pub report: String,
    pub statement: String,
    pub proof: Vec<u8>,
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
    fn extend(&self, v: &mut Vec<Element>, shift: Element) -> Vec<Element> {
        self.fft(v, true);
        let coeff = v.clone();
        let mut power = self.one;
        for x in v.iter_mut() {
            *x = self.mul(*x, power);
            power = self.mul(power, shift);
        }
        v.resize(v.len() * RATE, ZERO);
        self.fft(v, false);
        coeff
    }
    // Columns X, Y, Z and the two public opcode selectors. Equality
    // lowers to X + 0 = Y. Order tests remain exact in the host checker.
    pub fn trace_rows<'a>(
        &self,
        events: impl Iterator<Item = (&'a str, &'a [usize])>,
        f: &[Element],
        reserved: usize,
    ) -> Result<([Vec<Element>; 5], usize), String> {
        let mut table: [Vec<Element>; 5] = std::array::from_fn(|_| Vec::new());
        for (op, ids) in events {
            let x = f[ids[0]];
            let y = f[ids[1]];
            let row = match op {
                "eq" => [x, ZERO, y, self.one, ZERO],
                "add" => [x, y, f[ids[2]], self.one, ZERO],
                "mul" => [x, y, f[ids[2]], ZERO, self.one],
                _ => continue,
            };
            for (col, value) in table.iter_mut().zip(row) {
                col.push(value);
            }
        }
        let used = table[0].len();
        if used == 0 {
            return Err("padding audit needs at least one ring gate".into());
        }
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
    pub fn audit<'a>(
        &self,
        events: impl Iterator<Item = (&'a str, &'a [usize])>,
        f: &[Element],
        audit: Option<usize>,
        integer_root: [u8; 32],
    ) -> Result<Certificate, String> {
        let reserved = audit.unwrap_or(0);
        let (table, used) = self.trace_rows(events, f, reserved)?;
        let n = table[0].len();
        let mut certificate = self.quotient(table, integer_root, audit.is_some())?;
        certificate.report = format!(
            "ring_rows={used} random_rows={reserved} alignment_rows={} domain={n} quotient={}",
            n - used - reserved,
            certificate.report
        );
        Ok(certificate)
    }

    fn quotient(
        &self,
        mut table: [Vec<Element>; 5],
        integer_root: [u8; 32],
        audit: bool,
    ) -> Result<Certificate, String> {
        let n = table[0].len();
        let size = n * RATE;
        let shift = self.coset_shift(size);
        let coeff = table.each_mut().map(|col| self.extend(col, shift));
        let tree = self.tree(&table);
        let table_root = tree.root();
        let point = self.outside_point(integer_root, table_root, size, shift)?;
        let openings = coeff.map(|v| {
            v.iter()
                .rev()
                .fold(ZERO, |acc, &c| self.add(self.mul(acc, point), c))
        });
        let mix = self.mix_parameters(integer_root, table_root, size, shift, openings);
        let mut inverses: Vec<_> = self
            .points(size, shift)
            .map(|x| self.sub(x, point))
            .collect();
        self.invert_all(&mut inverses)?;
        let mut blended = Vec::with_capacity(size);
        let mut quotient = Vec::new();
        for (i, inv) in inverses.into_iter().enumerate() {
            let row = std::array::from_fn(|j| table[j][i]);
            let (q, value) = self.compose_row(&mix, i, row, inv);
            blended.push(value);
            if audit {
                quotient.push(q);
            }
        }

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
        let statement = super::fri::Statement {
            integer: integer_root,
            openings,
            table: table_root,
            initial: self.row_root(std::slice::from_ref(&blended)),
            size,
            shift,
        };
        let (mut proof, indices) = self.prove_fri(statement, blended)?;
        for &i in &indices {
            for col in &table {
                proof.extend(self.bytes(col[i]));
            }
        }
        tree.open(indices, &mut proof);
        let certificate = Certificate {
            report: format!("{report} fri_bytes={}", proof.len()),
            statement: statement.external(),
            proof,
        };
        self.verify_quotient_fri(
            integer_root,
            &certificate.statement,
            &certificate.proof,
            None,
        )?;
        Ok(certificate)
    }
}

#[test]
fn selectors_gate_only_the_inactive_rows() {
    let f = Field::select(&[0x75; 32]).unwrap();
    let o = f.one;
    let z = ZERO;
    let mut rows = [vec![o, o], vec![o, o], vec![o, z], vec![z, z], vec![o, z]];
    assert!(f.quotient(rows.clone(), [0; 32], true).is_ok());
    rows[4][1] = o;
    assert!(f.quotient(rows.clone(), [0; 32], true).is_err());
    rows[4][1] = z;
    rows[2][0] = z;
    assert!(f.quotient(rows, [0; 32], true).is_err());
}
