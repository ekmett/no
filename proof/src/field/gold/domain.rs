//! Trace interpolation and fourfold extension in EarlyGeometry order.
use super::{cyclic::twiddles, root, E, G, SHIFT};
#[cfg(test)]
use super::{
    cyclic::{params, Params},
    request::Public,
};
use winterfell::math::{fft, ExtensionOf, FieldElement};

pub(super) struct Domain {
    n: usize,
    inverse: Vec<G>,
    #[cfg(test)]
    trace: Vec<G>,
    outer: Vec<G>,
}

impl Domain {
    pub(super) fn new(n: usize) -> Self {
        Self {
            n,
            inverse: twiddles(root(n).inv(), n),
            #[cfg(test)]
            trace: twiddles(root(n), n),
            outer: twiddles(root(4 * n), 4 * n),
        }
    }

    pub(super) fn extend(&self, mut column: Vec<G>) -> Vec<G> {
        fft::interpolate_poly(&mut column, &self.inverse);
        let mut power = G::ONE;
        for x in &mut column {
            *x *= power;
            power *= SHIFT;
        }
        column.resize(4 * self.n, G::ZERO);
        fft::evaluate_poly(&mut column, &self.outer);
        column
    }

    pub(super) fn mask(&self, mut coefficients: Vec<E>) -> Vec<E> {
        assert_eq!(coefficients.len(), 2 * self.n);
        let mut power = G::ONE;
        for x in &mut coefficients {
            *x = x.mul_base(power);
            power *= SHIFT;
        }
        coefficients.resize(4 * self.n, E::ZERO);
        fft::evaluate_poly(&mut coefficients, &self.outer);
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
