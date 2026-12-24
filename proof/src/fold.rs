//! Full-data FRI consistency test. Every value is available locally.
//! There are no query openings or succinct verification in this audit.
use super::{canonical, mont, Element, Field, ZERO};

impl Field {
    // Domain-separated leaf and internal node hashes. One leaf holds
    // all columns of one physical row, in the specified order.
    pub(super) fn row_root(&self, columns: &[Vec<Element>]) -> blake3::Hash {
        let n = columns[0].len();
        assert!(n.is_power_of_two());
        let mut nodes = Vec::with_capacity(n);
        for i in 0..n {
            let mut leaf = blake3::Hasher::new();
            leaf.update(b"No/fold-test/row/v1");
            leaf.update(&(i as u64).to_le_bytes());
            for col in columns {
                for limb in self.canonical(col[i]) {
                    leaf.update(&limb.to_le_bytes());
                }
            }
            nodes.push(leaf.finalize());
        }
        while nodes.len() > 1 {
            for i in 0..nodes.len() / 2 {
                let mut node = blake3::Hasher::new();
                node.update(b"No/fold-test/node/v1");
                node.update(nodes[2 * i].as_bytes());
                node.update(nodes[2 * i + 1].as_bytes());
                nodes[i] = node.finalize();
            }
            nodes.truncate(nodes.len() / 2);
        }
        nodes[0]
    }

    fn challenge(&self, h: &blake3::Hasher) -> Element {
        let mut stream = h.finalize_xof();
        loop {
            let mut bytes = [0; 32];
            stream.fill(&mut bytes);
            bytes[31] &= 0x3f;
            let limbs = std::array::from_fn(|i| {
                u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap())
            });
            if canonical(limbs, self.q) == limbs {
                return Element(mont(limbs, self.r2, self.q));
            }
        }
    }

    // Given f(x), f(-x), evaluate even(x²)+beta*odd(x²).
    fn fold_evals(&self, ys: &mut Vec<Element>, beta: Element, inv_shift: Element) {
        let n = ys.len();
        let mut g = self.root;
        for _ in n.ilog2()..128 {
            g = self.mul(g, g);
        }
        let inv_g = self.pow(g, (n - 1) as u128);
        let half = self.inverse(self.encode(2));
        let mut k = self.mul(beta, inv_shift);
        for i in 0..n / 2 {
            let (a, b) = (ys[i], ys[i + n / 2]);
            let sum = self.add(a, b);
            let diff = self.sub(a, b);
            ys[i] = self.mul(half, self.add(sum, self.mul(k, diff)));
            k = self.mul(k, inv_g);
        }
        ys.truncate(n / 2);
    }

    pub(super) fn audit_folds(
        &self,
        integer_root: [u8; 32],
        table: blake3::Hash,
        mut evals: Vec<Element>,
        mut coeff: Vec<Element>,
        shift: Element,
        mut bound: usize,
    ) -> Result<String, String> {
        let mut h = blake3::Hasher::new();
        h.update(b"No/fold-test/v1");
        h.update(&integer_root);
        for limb in self.q {
            h.update(&limb.to_le_bytes());
        }
        for limb in self.canonical(shift) {
            h.update(&limb.to_le_bytes());
        }
        h.update(&(bound as u64).to_le_bytes());
        h.update(table.as_bytes());
        let mut inv_shift = self.inverse(shift);
        let mut rounds = 0;
        loop {
            let root = self.row_root(std::slice::from_ref(&evals));
            h.update(&(evals.len() as u64).to_le_bytes());
            h.update(root.as_bytes());
            if bound == 1 {
                if !evals.iter().all(|&v| v == coeff[0]) {
                    return Err("nonconstant terminal fold".into());
                }
                return Ok(format!(
                    "folds={rounds} fold_digest={}",
                    h.finalize().to_hex()
                ));
            }
            let beta = self.challenge(&h);
            for limb in self.canonical(beta) {
                h.update(&limb.to_le_bytes());
            }
            self.fold_evals(&mut evals, beta, inv_shift);
            // Interpolation of a shifted coset returns c_j*shift^j.
            // The odd terms therefore carry one additional factor of shift.
            let factor = self.mul(beta, inv_shift);
            for i in 0..coeff.len() / 2 {
                coeff[i] = self.add(coeff[2 * i], self.mul(factor, coeff[2 * i + 1]));
            }
            coeff.truncate(coeff.len() / 2);
            bound = bound.div_ceil(2);
            if coeff[bound..].iter().any(|&v| v != ZERO) {
                return Err("fold exceeds degree bound".into());
            }
            let mut reference = coeff.clone();
            self.fft(&mut reference, false);
            if reference != evals {
                return Err("coset and coefficient folds disagree".into());
            }
            inv_shift = self.mul(inv_shift, inv_shift);
            rounds += 1;
        }
    }
}

#[test]
fn folds_follow_squared_cosets_and_reject_changed_values() {
    let f = Field::select(&[17; 32]).unwrap();
    let mut coeff = vec![ZERO; 32];
    for (i, v) in coeff[..9].iter_mut().enumerate() {
        *v = f.encode(3 + i as u128);
    }
    let mut evals = coeff.clone();
    f.fft(&mut evals, false);
    let root = f.row_root(std::slice::from_ref(&evals));
    let ok = f
        .audit_folds([42; 32], root, evals.clone(), coeff.clone(), f.encode(7), 9)
        .unwrap();
    assert!(ok.starts_with("folds=4 "));
    evals[3] = f.add(evals[3], f.one);
    assert!(f
        .audit_folds([42; 32], root, evals, coeff, f.encode(7), 9)
        .is_err());
}
