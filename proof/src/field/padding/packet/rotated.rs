//! On the spare roots the trace includes ZR. Open R only through a
//! separate rotated column U(x)=R(lambda*x) committed before u.
use super::{horner, Element as F, Field, Hasher, Opening, Shape, Table, ZERO};
use std::io::Read;

pub(super) fn rotation(f: &Field, size: usize, shift: F) -> Result<F, String> {
    let h = f.pow(shift, size as u128);
    let order = if f.add(h, f.one) == ZERO {
        4 * size
    } else {
        2 * size
    };
    let lambda = f.generator(order);
    let other = f.pow(f.mul(shift, lambda), size as u128);
    if lambda == ZERO || other == h || other == f.one {
        return Err("invalid auxiliary coset".into());
    }
    Ok(lambda)
}

// Z has exactly the active roots. Compute Z(u) in O(active).
fn vanishing(f: &Field, g: F, active: usize, x: F) -> F {
    let mut root = f.one;
    let mut z = f.one;
    for _ in 0..active {
        z = f.mul(z, f.sub(x, root));
        root = f.mul(root, g);
    }
    z
}

// On the spare roots, Z(g x)/Z(x) = (g x - 1)/(g^(1-a) x - 1).
fn reserve_values(f: &Field, g: F, active: usize, h: usize) -> Result<Vec<F>, String> {
    let first = f.pow(g, active as u128);
    let mut inv = Vec::with_capacity(h - 1);
    let mut xi = g;
    for _ in 1..h {
        inv.push(f.sub(xi, f.one));
        xi = f.mul(xi, g);
    }
    f.invert_all(&mut inv)?;
    let mut z = Vec::with_capacity(h);
    let mut current = vanishing(f, g, active, first);
    z.push(current);
    xi = first;
    for d in inv {
        xi = f.mul(xi, g);
        current = f.mul(current, f.mul(f.sub(xi, f.one), d));
        z.push(current);
    }
    Ok(z)
}

pub(super) struct Reserve {
    lambda: F,
    polynomials: [Vec<F>; 3],
}

impl Reserve {
    pub(super) fn prepare(
        f: &Field,
        s: &Shape,
        shift: F,
        trace: &mut Table,
        aux: &mut [Vec<F>],
        rng: &mut impl Read,
    ) -> Result<Self, String> {
        let n = s.size() / 4;
        let lambda = rotation(f, s.size(), shift)?;
        let z = reserve_values(f, f.generator(n), s.active, s.reserved)?;
        let mut polynomials: [Vec<F>; 3] = std::array::from_fn(|_| Vec::with_capacity(n));
        for ((col, r), rotated) in trace[..3].iter_mut().zip(&mut polynomials).zip(aux) {
            for _ in 0..s.reserved {
                r.push(f.random(rng)?);
            }
            let mut evals = r.clone();
            evals.resize(n, ZERO);
            f.fft(&mut evals, false);
            for ((x, &v), &weight) in col[s.active..].iter_mut().zip(&evals[s.active..]).zip(&z) {
                *x = f.add(*x, f.mul(v, weight));
            }
            rotated.clone_from(r);
            rotated.resize(n, ZERO);
            f.extend_coefficients(rotated, f.mul(lambda, shift));
        }
        Ok(Self {
            lambda,
            polynomials,
        })
    }
    pub(super) fn claims(self, f: &Field, u: F) -> (F, [F; 3]) {
        (self.lambda, self.polynomials.map(|v| horner(f, &v, u)))
    }
}

pub(super) struct Rotation {
    r: [F; 3],
    pub(super) at: F,
    weights: [[F; 3]; 3],
}

impl Rotation {
    // All eight claims precede the first weight. The original binding
    // determines u. Its extension binds both the base and extra weights.
    pub(super) fn bind(
        f: &Field,
        opening: &mut Opening,
        lambda: F,
        r: [F; 3],
        size: usize,
        shift: F,
    ) -> Result<Self, String> {
        let u = opening.point;
        let at = f.mul(u, f.inverse(lambda));
        if f.pow(at, size as u128) == f.pow(shift, size as u128) {
            return Err("outside point in auxiliary coset".into());
        }
        let mut h = Hasher::new();
        h.update(b"No/gold/rotated-columns/v3");
        h.update(opening.table.as_bytes());
        for value in [u, lambda].into_iter().chain(opening.claim).chain(r) {
            h.update(&f.bytes(value));
        }
        opening.table = h.finalize();
        let mut weights = [[ZERO; 3]; 3];
        for (j, row) in weights.iter_mut().enumerate() {
            for (k, value) in row.iter_mut().enumerate() {
                *value = super::Sampler::Gold.draw(f, h.clone().update(&[j as u8, k as u8]))?;
            }
        }
        Ok(Self { r, at, weights })
    }

    pub(super) fn mix(&self, f: &Field, aux: &[F], inv: F, xn: F, high: F) -> F {
        let mut sum = ZERO;
        for ((&y, r), [a, b, c]) in aux.iter().zip(self.r).zip(self.weights) {
            let divided = f.mul(f.sub(y, r), inv);
            let factor = f.add(f.mul(b, xn), f.mul(c, high));
            sum = f.add(sum, f.add(f.mul(a, divided), f.mul(y, factor)));
        }
        sum
    }

    // Correct only the outgoing request, after FRI has used the raw claims.
    pub(super) fn reduce(&self, f: &Field, s: &Shape, opening: &mut Opening) {
        let z = vanishing(f, f.generator(s.size() / 4), s.active, opening.point);
        for (x, r) in opening.claim.iter_mut().zip(self.r) {
            *x = f.sub(*x, f.mul(z, r));
        }
    }
}

#[test]
fn direct_reserve() -> Result<(), String> {
    let f = &Field::select(&[41; 32])?;
    for active in [0, 1, 7, 133, 591, 2050] {
        let h = (active + 2049usize).next_power_of_two() - active;
        let g = f.generator(active + h);
        let z = reserve_values(f, g, active, h)?;
        for i in [0, 1, h / 2, h - 1] {
            assert_eq!(
                z[i],
                vanishing(f, g, active, f.pow(g, (active + i) as u128))
            );
        }
    }
    Ok(())
}

#[test]
fn separate_cosets() -> Result<(), String> {
    let f = &Field::select(&[41; 32])?;
    let size = 1 << 14;
    // Exercise both scale orders, including the fallback when shift^S=-1.
    for (shift, order) in [
        (f.generator(2 * size), 4 * size),
        (f.generator(4 * size), 2 * size),
    ] {
        let lambda = rotation(f, size, shift)?;
        assert_eq!(lambda, f.generator(order));
        let mut opening = Opening {
            table: blake3::hash(b"committed pair"),
            point: f.mul(shift, lambda),
            claim: [ZERO; 5],
        };
        assert!(Rotation::bind(f, &mut opening, lambda, [ZERO; 3], size, shift).is_err());
    }
    Ok(())
}
