//! Evaluate the public contribution at authenticated rows.
use super::{
    super::{
        cyclic::{byte, twiddles},
        domain::Forward,
        request::{Public, B, C},
    },
    root, ExtensionOf, FieldElement, Mix, Params, Row, E, G, HELP, SHIFT,
};
use winterfell::math::{
    batch_inversion,
    fft::{self, fft_inputs::FftInputs},
};

// L_j(offset * omega^k) = L_0(offset * omega^(k-j)) on each coset.
// Prefix sums of L_0 therefore give every contiguous selector, including
// the next live selector across the last-to-first row boundary.
fn lagrange(n: usize, offset: G, xn: G) -> Vec<G> {
    let omega = root(n);
    let mut x = offset;
    let mut denominators = Vec::with_capacity(n);
    for _ in 0..n {
        denominators.push(x - G::ONE);
        x *= omega;
    }
    let mut basis = batch_inversion(&denominators);
    let scale = (xn - G::ONE) * G::new(n as u64).inv();
    for value in &mut basis {
        *value *= scale;
    }
    basis
}

// For a coset's Lagrange basis L, the 28-bit quotient polynomial
// A(k) = sum_j 2^j L(k-j) advances by a shift and one subtraction.
// A 29-bit carry block adds one more term, at a public row offset.
fn quotient_weights(basis: &[G]) -> Vec<G> {
    let n = basis.len();
    let mut a = (0..28)
        .rev()
        .fold(G::ZERO, |v, j| v + v + basis[(n - j) % n]);
    let mut out = Vec::with_capacity(n);
    out.push(a);
    for k in 1..n {
        a = basis[k] + a + a - G::new(C) * basis[(k + n - 28) % n];
        out.push(a);
    }
    out
}

impl Mix {
    // The last 24 residuals all subtract byte * coefficient. Linearity
    // lets us interpolate their two weighted sums before extension. On
    // each coset x^n is constant, so just one cubic FFT remains there.
    pub(super) fn visit_public<I: Iterator<Item = usize>>(
        &self,
        n: usize,
        p: &Public,
        points: impl Fn(usize) -> I,
        mut visit: impl FnMut(usize, &Params, E),
    ) {
        let mut a = vec![E::ZERO; n];
        let mut b = vec![E::ZERO; n];
        for (i, row) in p.coeff.iter().enumerate() {
            for (&digit, &(alpha, beta)) in row.as_flattened().iter().zip(&self.digits) {
                if digit != 0 {
                    a[i] += alpha.mul_base(G::from(digit));
                    b[i] += beta.mul_base(G::from(digit));
                }
            }
        }
        // Keep the unnormalized inverse transforms in bit-reversed order.
        // The four forward passes can consume those coefficients directly.
        let inverse = twiddles(root(n).inv(), n);
        a.fft_in_place(&inverse);
        b.fft_in_place(&inverse);
        drop(inverse);
        let normalize = G::new(n as u64).inv();

        let bytes = p.coeff.len();
        let live = bytes.max(HELP);
        let forward = Forward::new(n);
        let mut values = vec![E::ZERO; n];
        let mut offset = SHIFT;
        for phase in 0..4 {
            let xn = offset.exp(n as u64);
            // Apply the inverse length and coset shift in one pass. The
            // exponent is i, while the storage position is its reversal.
            let mut power = (xn - G::ONE).inv() * normalize;
            for i in 0..n {
                let j = fft::permute_index(n, i);
                values[j] = (a[j] + b[j].mul_base(xn)).mul_base(power);
                power *= offset;
            }
            forward.evaluate(&mut values);

            let basis = lagrange(n, offset, xn);
            let quotient = quotient_weights(&basis);
            let mut prefix = Vec::with_capacity(n + 1);
            prefix.push(G::ZERO);
            for (k, &x) in basis.iter().enumerate() {
                prefix.push(prefix[k] + x);
            }
            let selector = |k: usize, len: usize| {
                let end = k + 1;
                if end >= len {
                    prefix[end] - prefix[end - len]
                } else {
                    prefix[end] + G::ONE - prefix[end + n - len]
                }
            };
            for i in points(phase) {
                let k = i / 4;
                let mut s = [G::ZERO; 37];
                s[..5].copy_from_slice(&[
                    selector(k, bytes),
                    selector(k, HELP),
                    basis[k],
                    selector(k, live),
                    selector((k + 1) % n, live),
                ]);
                let mut left = G::ZERO;
                for (j, &q) in p.q.iter().enumerate() {
                    let right = if j == 7 {
                        G::ZERO
                    } else {
                        let index = (k + n - (28 + 29 * j)) % n;
                        quotient[index] + G::new(C) * basis[(index + n - 28) % n]
                    };
                    s[5 + j] = left - G::from(q) * quotient[k] - G::new(B) * right;
                    left = right;
                }
                visit(i, &s, values[k]);
            }
            offset *= root(4 * n);
        }
    }

    pub(super) fn at_public(&self, i: usize, u: Row, v: Row, s: &Params, digit: E, mask: E) -> E {
        self.at(i, u, v, s, mask) - digit.mul_base(byte(&u))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{bias, Domain};
    use super::*;

    fn compare(n: usize, bytes: usize, sparse: bool) {
        let p = Public {
            q: [1, 3, 5, 7, 11, 0, u32::MAX, 17],
            y: [[u32::MAX; 8]; 3],
            coeff: (0..bytes)
                .map(|i| {
                    std::array::from_fn(|c| {
                        if sparse && c != i % 3 {
                            [0; 8]
                        } else {
                            std::array::from_fn(|j| {
                                ((i * 24 + c * 8 + j + 1) as u32).wrapping_mul(0x9e3779b9)
                            })
                        }
                    })
                })
                .collect(),
        };
        let mix = Mix::new(n, [42; 32], blake3::hash(b"helper"), None, bias(&p)).unwrap();
        // Arbitrary off-domain rows, without any witness relations.
        let u = std::array::from_fn(|i| G::new(31 * i as u64 + 1));
        let v = std::array::from_fn(|i| G::new(37 * i as u64 + 2));
        let mask = E::new(G::ONE, G::new(2), G::new(3));
        let mut expected = vec![([G::ZERO; 13], E::ZERO, E::ZERO); 4 * n];
        Domain::new(n).visit(&p, |i, s| {
            let factors = &mix.factors[i % 4];
            let digit = factors[factors.len() - mix.digits.len()..]
                .iter()
                .zip(&s[13..])
                .fold(E::ZERO, |acc, (a, &d)| acc + a.mul_base(d));
            expected[i] = (s[..13].try_into().unwrap(), mix.at(i, u, v, s, mask), digit);
        });
        let mut checked = 0;
        mix.visit_public(
            n,
            &p,
            |phase| (phase..4 * n).step_by(4),
            |i, s, digit| {
                assert_eq!(i, 4 * (checked % n) + checked / n);
                assert_eq!(expected[i].2, digit, "coefficient at {i}");
                assert_eq!(expected[i].0, s[..13], "selectors or corrections at {i}");
                assert_eq!(
                    expected[i].1,
                    mix.at_public(i, u, v, s, digit, mask),
                    "mix at {i}"
                );
                checked += 1;
            },
        );
        assert_eq!(checked, 4 * n);
    }

    #[test]
    fn every_coset_point() {
        for bytes in [0, 1, HELP - 1, HELP, HELP + 1, 255] {
            compare(256, bytes, false);
        }
        compare(1024, 731, true);
    }

    #[test]
    #[ignore = "exhaustive direct FFT comparison at the maximum trace size"]
    fn large_sparse_public_columns() {
        compare(1 << 18, 3 * (1 << 16) + 17, true);
    }
}
