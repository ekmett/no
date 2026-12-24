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
    fn extend(&self, v: &mut Vec<Element>, shift: Element) {
        self.fft(v, true);
        let mut power = self.one;
        for x in v.iter_mut() {
            *x = self.mul(*x, power);
            power = self.mul(power, shift);
        }
        v.resize(v.len() * RATE, ZERO);
        self.fft(v, false);
    }
    // Columns X, Y, Z and the two public opcode selectors. Equality
    // lowers to X + 0 = Y. Order tests remain exact in the host checker.
    pub fn audit<'a>(
        &self,
        events: impl Iterator<Item = (&'a str, &'a [usize])>,
        f: &[Element],
        reserved: usize,
        integer_root: [u8; 32],
    ) -> Result<Certificate, String> {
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
        let mut certificate = self.quotient(table, integer_root)?;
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
    ) -> Result<Certificate, String> {
        let n = table[0].len();
        let size = n * RATE;
        let shift = self.coset_shift(size);
        for col in &mut table {
            self.extend(col, shift);
        }
        let table_root = self.row_root(&table);
        let [x, y, z, add, mul] = table;
        let mut root = self.root;
        for _ in RATE.ilog2()..128 {
            root = self.mul(root, root);
        }
        let mut zn = self.pow(shift, n as u128);
        let mut inv = [ZERO; RATE];
        for c in &mut inv {
            *c = self.inverse(self.sub(zn, self.one));
            zn = self.mul(zn, root);
        }
        let mut h = blake3::Hasher::new();
        let mut q = Vec::with_capacity(size);
        for i in 0..size {
            let a = self.mul(add[i], self.sub(self.add(x[i], y[i]), z[i]));
            let b = self.mul(mul[i], self.sub(self.mul(x[i], y[i]), z[i]));
            let value = self.mul(self.add(a, b), inv[i % RATE]);
            for limb in self.canonical(value) {
                h.update(&limb.to_le_bytes());
            }
            q.push(value);
        }
        // D(X) has degree at most 3(n-1). Division by X^n-1 must
        // therefore leave degree <= 2n-3. Shifting rescales coefficients.
        let evals = q.clone();
        self.fft(&mut q, true);
        if q[2 * n - 2..].iter().any(|&v| v != ZERO) {
            return Err("constraint quotient exceeds degree bound".into());
        }
        // The exact audit uses the tight bound 2n-2. The sampled FRI
        // claim uses degree < 2n so every fold halves the bound exactly.
        let statement = super::fri::Statement {
            integer: integer_root,
            table: table_root,
            initial: self.row_root(std::slice::from_ref(&evals)),
            size,
            shift,
        };
        let proof = self.prove_fri(statement, evals.clone())?;
        let public = statement.external();
        let log = self.audit_folds(integer_root, table_root, evals, q, shift, 2 * n - 2)?;
        let certificate = Certificate {
            report: format!("{} {log} fri_bytes={}", h.finalize().to_hex(), proof.len()),
            statement: public,
            proof,
        };
        self.verify_quotient_fri(integer_root, &certificate.statement, &certificate.proof)?;
        Ok(certificate)
    }
}

#[test]
fn selectors_gate_only_the_inactive_rows() {
    let f = Field::select(&[0x75; 32]).unwrap();
    let o = f.one;
    let z = ZERO;
    let mut rows = [vec![o, o], vec![o, o], vec![o, z], vec![z, z], vec![o, z]];
    assert!(f.quotient(rows.clone(), [0; 32]).is_ok());
    rows[4][1] = o;
    assert!(f.quotient(rows.clone(), [0; 32]).is_err());
    rows[4][1] = z;
    rows[2][0] = z;
    assert!(f.quotient(rows, [0; 32]).is_err());
}
