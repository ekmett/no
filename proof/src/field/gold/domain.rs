//! Trace interpolation and fourfold extension in EarlyGeometry order.
use super::{cyclic::twiddles, root, E, G, SHIFT};
#[cfg(test)]
use super::{
    cyclic::{params, Params},
    request::Public,
};
use winterfell::math::{
    fft::{self, fft_inputs::FftInputs},
    ExtensionOf, FieldElement,
};

pub(super) struct Domain {
    n: usize,
    inverse: Vec<G>,
    trace: Vec<G>,
    powers: Vec<[G; 4]>,
}

impl Domain {
    pub(super) fn new(n: usize) -> Self {
        // Interleave the four cosets in the protocol's exact root order.
        // Their offsets and twiddles are shared by all 35 trace columns.
        let w = root(4 * n);
        let offsets: [G; 4] = std::array::from_fn(|j| SHIFT * w.exp(j as u64));
        let mut powers = Vec::with_capacity(n);
        let mut row = [G::ONE; 4];
        for _ in 0..n {
            powers.push(row);
            for (x, y) in row.iter_mut().zip(offsets) {
                *x *= y;
            }
        }
        Self {
            n,
            inverse: twiddles(root(n).inv(), n),
            trace: twiddles(root(n), n),
            powers,
        }
    }

    pub(super) fn extend(&self, mut column: Vec<G>) -> Vec<G> {
        assert_eq!(column.len(), self.n);
        fft::interpolate_poly(&mut column, &self.inverse);
        // At row 4i+j evaluate the polynomial on (SHIFT*w^j)*(w^4)^i.
        // Four n-point transforms avoid padding every column with 3n zeros.
        let mut rows: Vec<_> = self
            .powers
            .iter()
            .zip(column)
            .map(|(powers, x)| powers.map(|y| x * y))
            .collect();
        rows.fft_in_place(&self.trace);
        rows.permute();
        rows.into_flattened()
    }

    pub(super) fn mask(&self, mut coefficients: Vec<E>) -> Vec<E> {
        assert_eq!(coefficients.len(), 2 * self.n);
        let mut power = G::ONE;
        for x in &mut coefficients {
            *x = x.mul_base(power);
            power *= SHIFT;
        }
        coefficients.resize(4 * self.n, E::ZERO);
        fft::evaluate_poly(&mut coefficients, &twiddles(root(4 * self.n), 4 * self.n));
        coefficients
    }

    // Stream the four cosets separately. No materialized 4n x 37 table.
    #[cfg(test)]
    pub(super) fn visit(&self, p: &Public, mut visit: impl FnMut(usize, &Params)) {
        let n = self.n;
        let mut polys: [Vec<G>; 37] = std::array::from_fn(|_| Vec::with_capacity(n));
        for i in 0..n {
            for (col, x) in polys.iter_mut().zip(params(p, n, i)) {
                col.push(x);
            }
        }
        for col in &mut polys {
            fft::interpolate_poly(col, &self.inverse);
        }
        let mut values = vec![[G::ZERO; 37]; n];
        let mut work = vec![G::ZERO; n];
        let mut offset = SHIFT;
        for phase in 0..4 {
            for (j, poly) in polys.iter().enumerate() {
                let mut power = G::ONE;
                for (x, &a) in work.iter_mut().zip(poly) {
                    *x = a * power;
                    power *= offset;
                }
                fft::evaluate_poly(&mut work, &self.trace);
                for (row, &x) in values.iter_mut().zip(&work) {
                    row[j] = x;
                }
            }
            for (i, row) in values.iter().enumerate() {
                visit(4 * i + phase, row);
            }
            offset *= root(4 * n);
        }
    }
}

#[test]
fn interleaved_cosets_match_zero_padded_fft() {
    for n in [256, 512, 4096] {
        let d = Domain::new(n);
        let mut column: Vec<_> = (0..n)
            .map(|i| G::new((i as u64).wrapping_mul(0x9e3779b97f4a7c15)))
            .collect();
        let actual = d.extend(column.clone());
        fft::interpolate_poly(&mut column, &d.inverse);
        let mut power = G::ONE;
        for x in &mut column {
            *x *= power;
            power *= SHIFT;
        }
        column.resize(4 * n, G::ZERO);
        fft::evaluate_poly(&mut column, &twiddles(root(4 * n), 4 * n));
        assert_eq!(actual, column);
    }
}
