//! Out-of-domain evaluations tying each trace column to its ordered rows.
//! The prover evaluates coefficients. A full-opening verifier derives the
//! expected values independently by interpolating the committed wires.
use super::{Element, Field, ZERO};

impl Field {
    pub(super) fn generator(&self, size: usize) -> Element {
        debug_assert!(size.is_power_of_two());
        let mut g = self.root;
        for _ in size.ilog2()..128 {
            g = self.mul(g, g);
        }
        g
    }

    pub(super) fn outside_point(
        &self,
        integer: [u8; 32],
        table: blake3::Hash,
        size: usize,
        shift: Element,
    ) -> Result<Element, String> {
        let mut h = blake3::Hasher::new();
        h.update(b"No/trace/open/v1");
        h.update(&integer);
        for limb in self.q {
            h.update(&limb.to_le_bytes());
        }
        h.update(&self.bytes(shift));
        h.update(&(size as u64).to_le_bytes());
        h.update(table.as_bytes());
        let shifted = self.pow(shift, size as u128);
        for counter in 0u32..128 {
            let z = self.challenge(h.clone().update(&counter.to_le_bytes()));
            if z != ZERO
                && self.pow(z, (size / 4) as u128) != self.one
                && self.pow(z, size as u128) != shifted
            {
                return Ok(z);
            }
        }
        Err("outside challenge exhausted".into())
    }

    // Prefix products and a backwards pass share one field inversion.
    pub(super) fn invert_all(&self, xs: &mut [Element]) -> Result<(), String> {
        let mut prefix = Vec::with_capacity(xs.len());
        let mut total = self.one;
        for &x in xs.iter() {
            prefix.push(total);
            total = self.mul(total, x);
        }
        if total == ZERO {
            return Err("zero opening denominator".into());
        }
        total = self.inverse(total);
        for (x, prior) in xs.iter_mut().zip(prefix).rev() {
            let old = *x;
            *x = self.mul(total, prior);
            total = self.mul(total, old);
        }
        Ok(())
    }

    pub(super) fn points(&self, size: usize, shift: Element) -> impl Iterator<Item = Element> + '_ {
        let g = self.generator(size);
        std::iter::successors(Some(shift), move |x| Some(self.mul(*x, g))).take(size)
    }

    pub(super) fn evaluate_rows(
        &self,
        cols: &[Vec<Element>; 5],
        z: Element,
    ) -> Result<[Element; 5], String> {
        let n = cols[0].len();
        if n < 2 || !n.is_power_of_two() || cols.iter().any(|col| col.len() != n) {
            return Err("invalid trace dimensions".into());
        }
        // L_i(z) = (z^n-1) * w_i / (n * (z-w_i)) on the roots of unity.
        let mut diff: Vec<_> = self.points(n, self.one).map(|w| self.sub(z, w)).collect();
        self.invert_all(&mut diff)?;
        let scale = self.mul(
            self.sub(self.pow(z, n as u128), self.one),
            self.inverse(self.encode(n as u128)),
        );
        let mut out = [ZERO; 5];
        for (i, (root, inv)) in self.points(n, self.one).zip(diff).enumerate() {
            let weight = self.mul(scale, self.mul(root, inv));
            for (v, col) in out.iter_mut().zip(cols) {
                *v = self.add(*v, self.mul(weight, col[i]));
            }
        }
        Ok(out)
    }
}

#[test]
fn lagrange_matches_inverse_fft_and_horner() {
    let f = Field::select(&[0x15; 32]).unwrap();
    let z = f.encode(19);
    for n in [2, 4, 16, 128, 512] {
        let mut cols: [Vec<_>; 5] = std::array::from_fn(|j| {
            (0..n)
                .map(|i| f.encode((i * i + j * i + 13 * j + 1) as u128))
                .collect()
        });
        let direct = f.evaluate_rows(&cols, z).unwrap();
        assert!(f.evaluate_rows(&cols, f.one).is_err());
        for (col, expected) in cols.iter_mut().zip(direct) {
            f.fft(col, true);
            let v = col.iter().rev().fold(ZERO, |a, &b| f.add(f.mul(a, z), b));
            assert_eq!(v, expected);
        }
    }
}
