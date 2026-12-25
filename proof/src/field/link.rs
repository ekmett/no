//! Full-data algebra check for a later integer-to-field opening protocol.
//! The projections are public and recomputed. Neither digest is a PCS.
use super::{canonical, hex, mont, Element, Field, ZERO};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};

mod delta;

/// The evaluation and its inputs all belong to one selected field.
pub(crate) struct Link<'a> {
    field: &'a Field,
    exact: &'a [Vec<u64>],
    values: &'a [Element],
    point: Element,
    fingerprint: Element,
    report: String,
}

impl std::fmt::Display for Link<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str(&self.report)
    }
}

impl Field {
    // Commit to the physical order, not arena pointers or host endianness.
    fn trace_digest(&self, values: &[Element]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"No/field-column/v1");
        for limb in self.q {
            h.update(&limb.to_le_bytes());
        }
        h.update(&(values.len() as u64).to_le_bytes());
        for &x in values {
            for limb in self.canonical(x) {
                h.update(&limb.to_le_bytes());
            }
        }
        *h.finalize().as_bytes()
    }

    // Draw only after the integer and projected-column digests are fixed.
    fn point(&self, root: [u8; 32], column: [u8; 32], n: usize) -> Element {
        let mut h = Shake256::default();
        h.update(b"No/column-link/v1");
        h.update(&root);
        h.update(&column);
        let mut stream = h.finalize_xof();
        loop {
            let mut bytes = [0u8; 32];
            stream.read(&mut bytes);
            bytes[31] &= 0x3f;
            let limbs = std::array::from_fn(|i| {
                u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap())
            });
            if canonical(limbs, self.q) != limbs {
                continue;
            }
            let z = Element(mont(limbs, self.r2, self.q));
            if z != ZERO && self.pow(z, n as u128) != self.one {
                return z;
            }
        }
    }

    pub(crate) fn link<'a>(
        &'a self,
        root: [u8; 32],
        exact: &'a [Vec<u64>],
        values: &'a [Element],
    ) -> Result<Link<'a>, String> {
        if exact.len() != values.len() || values.is_empty() {
            return Err("different column lengths".into());
        }
        let n = values.len().next_power_of_two().max(2);
        let column = self.trace_digest(values);
        let z = self.point(root, column, n);
        // Independently reduce the exact cells by 16-bit Horner steps.
        let radix = self.encode(65536);
        let mut v: Vec<_> = exact
            .iter()
            .map(|digits| {
                digits.iter().rev().fold(ZERO, |a, &d| {
                    self.add(self.mul(a, radix), self.encode(d.into()))
                })
            })
            .collect();
        v.resize(n, ZERO);
        // First fold adjacent entries, so the first coordinate is the low bit.
        let mut power = z;
        let mut scale = self.one;
        while v.len() > 1 {
            let denominator = self.add(self.one, power);
            let r = self.mul(power, self.inverse(denominator));
            scale = self.mul(scale, denominator);
            for i in 0..v.len() / 2 {
                let a = v[2 * i];
                let b = v[2 * i + 1];
                v[i] = self.add(a, self.mul(r, self.sub(b, a)));
            }
            v.truncate(v.len() / 2);
            power = self.mul(power, power);
        }
        // These are trace entries, not coefficients of its interpolant.
        let fingerprint = values
            .iter()
            .rev()
            .fold(ZERO, |a, &b| self.add(b, self.mul(z, a)));
        if self.mul(v[0], scale) != fingerprint {
            return Err("integer and projected column disagree".into());
        }
        let show = |x| hex(self.canonical(x));
        let digest: String = column.iter().map(|b| format!("{b:02x}")).collect();
        let report = format!(
            "column={digest} z={} mle={} scale={} fingerprint={}",
            show(z),
            show(v[0]),
            show(scale),
            show(fingerprint)
        );
        Ok(Link {
            field: self,
            exact,
            values,
            point: z,
            fingerprint,
            report,
        })
    }
}

#[test]
fn links_depend_on_order_and_value() {
    let root = [19; 32];
    let f = Field::select(&root).unwrap();
    let xs = vec![vec![4], vec![7], vec![9]];
    let mut ys: Vec<_> = xs.iter().map(|v| f.project(v)).collect();
    assert!(f.link(root, &xs, &ys).is_ok());
    ys.swap(0, 2);
    assert!(f.link(root, &xs, &ys).is_err());
    ys.swap(0, 2);
    ys[1] = f.one;
    assert!(f.link(root, &xs, &ys).is_err());
    assert!(f.link(root, &xs, &ys[..2]).is_err());
}
