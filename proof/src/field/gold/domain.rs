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

// Natural twiddles for the forward butterflies. Both the four trace
// lanes and the cubic public column start in bit-reversed order.
pub(super) struct Forward(Vec<G>);

impl Forward {
    pub(super) fn new(n: usize) -> Self {
        let g = root(n);
        let mut powers = Vec::with_capacity(n / 2);
        let mut power = G::ONE;
        for _ in 0..n / 2 {
            powers.push(power);
            power *= g;
        }
        Self(powers)
    }

    pub(super) fn evaluate<F: FieldElement<BaseField = G>, T>(&self, rows: &mut [T])
    where
        [T]: FftInputs<F>,
    {
        let n = rows.len();
        assert_eq!(n, 2 * self.0.len());
        // A butterfly span of length m uses every (n/m)-th power.
        let mut half = 1;
        while half < n {
            let stride = n / (2 * half);
            for chunk in rows.chunks_exact_mut(2 * half) {
                chunk.butterfly(0, half);
                for (j, &tw) in self.0.iter().step_by(stride).enumerate().skip(1) {
                    chunk.butterfly_twiddle(tw, j, half);
                }
            }
            half *= 2;
        }
    }
}

pub(super) struct Domain {
    n: usize,
    inverse: Vec<G>,
    forward: Forward,
    powers: Vec<[G; 4]>,
}

impl Domain {
    pub(super) fn new(n: usize) -> Self {
        // Interleave the four cosets in the protocol's exact root order.
        // Their offsets and twiddles are shared by all 35 trace columns.
        let w = root(4 * n);
        let offsets: [G; 4] = std::array::from_fn(|j| SHIFT * w.exp(j as u64));
        // Interpolation leaves the coefficients in bit-reversed order.
        // Include its normalization in the coset factors at those indices.
        let mut powers = vec![[G::ZERO; 4]; n];
        let mut row = [G::new(n as u64).inv(); 4];
        for i in 0..n {
            powers[fft::permute_index(n, i)] = row;
            for (x, y) in row.iter_mut().zip(offsets) {
                *x *= y;
            }
        }
        let g = root(n);
        Self {
            n,
            inverse: twiddles(g.inv(), n),
            forward: Forward::new(n),
            powers,
        }
    }

    // Montgomery factors in the order consumed by the batched butterflies.
    #[cfg(all(feature = "bench", feature = "experimental-gold"))]
    pub(super) fn tables(&self) -> Vec<u64> {
        (0..self.n / 2)
            .map(|i| self.inverse[fft::permute_index(self.n / 2, i)])
            .chain(self.forward.0.iter().copied())
            .chain(self.powers.iter().flatten().copied())
            .map(|x| x.inner())
            .collect()
    }

    pub(super) fn extend(&self, mut column: Vec<G>) -> Vec<G> {
        assert_eq!(column.len(), self.n);
        column.fft_in_place(&self.inverse);
        // At row 4i+j evaluate the polynomial on (SHIFT*w^j)*(w^4)^i.
        // Four n-point transforms avoid padding every column with 3n zeros.
        let mut rows: Vec<_> = self
            .powers
            .iter()
            .zip(column)
            .map(|(powers, x)| powers.map(|y| x * y))
            .collect();
        self.forward.evaluate(&mut rows);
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
        let trace = twiddles(root(n), n);
        let mut offset = SHIFT;
        for phase in 0..4 {
            for (j, poly) in polys.iter().enumerate() {
                let mut power = G::ONE;
                for (x, &a) in work.iter_mut().zip(poly) {
                    *x = a * power;
                    power *= offset;
                }
                fft::evaluate_poly(&mut work, &trace);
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

#[test]
fn monomials_keep_natural_row_order() {
    for n in [256, 8192] {
        let d = Domain::new(n);
        for degree in [0, 1, n - 1] {
            let step = root(n).exp(degree as u64);
            let column = std::iter::successors(Some(G::ONE), |&x| Some(x * step))
                .take(n)
                .collect();
            let mut expected = SHIFT.exp(degree as u64);
            let step = root(4 * n).exp(degree as u64);
            for value in d.extend(column) {
                assert_eq!(value, expected);
                expected *= step;
            }
        }
    }
}
