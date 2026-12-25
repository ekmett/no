//! Out-of-domain evaluations tying each trace column to its ordered rows.
//! The reference prover evaluates coefficients. The tape prover transposes
//! interpolation through the affine definitions. The full-opening verifier
//! always interpolates the original committed wires.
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
}

pub struct Projection<'a> {
    pub wires: &'a [Element],
    pub gates: &'a mut dyn Iterator<Item = (&'a str, &'a [usize])>,
}

// The three data columns are linear gathers of one wire vector. The
// selector coordinates are public constants. No witness data is needed
// to construct this transposed map.
struct Pullback {
    weights: Vec<[Element; 3]>,
    selectors: [Element; 2],
}

impl Pullback {
    fn evaluate(&self, field: &Field, wires: &[Element]) -> [Element; 5] {
        let mut out = [ZERO, ZERO, ZERO, self.selectors[0], self.selectors[1]];
        for (coeffs, &x) in self.weights.iter().zip(wires) {
            for (o, &c) in out[..3].iter_mut().zip(coeffs) {
                if c != ZERO {
                    *o = field.add(*o, field.mul(c, x));
                }
            }
        }
        out
    }
}

impl Projection<'_> {
    pub(super) fn evaluate(
        self,
        field: &Field,
        n: usize,
        z: Element,
    ) -> Result<[Element; 5], String> {
        let map = field.pullback(n, z, self.wires.len(), self.gates)?;
        Ok(map.evaluate(field, self.wires))
    }
}

impl Field {
    // For roots w_i of X^n - 1, L_i(z) = (w_i/n) ∏_{j≠i}(z-w_j).
    // Save prefixes of the active rows only. Fold all padding factors
    // into the initial suffix, then stream weights in reverse row order.
    // The optional Winterfell binary also builds this field module.
    #[cfg_attr(feature = "comparison", allow(dead_code))]
    pub(crate) fn reverse_lagrange(
        &self,
        n: usize,
        used: usize,
        z: Element,
    ) -> impl Iterator<Item = Element> + '_ {
        debug_assert!(used <= n);
        let step = self.generator(n);
        let back = self.pow(step, (n - 1) as u128);
        let mut root = self.one;
        let mut prefix = Vec::with_capacity(used);
        let mut left = self.inverse_size(n);
        for _ in 0..used {
            prefix.push(left);
            left = self.mul(left, self.sub(z, root));
            root = self.mul(root, step);
        }
        let mut right = self.one;
        let mut pad = root;
        for _ in used..n {
            right = self.mul(right, self.sub(z, pad));
            pad = self.mul(pad, step);
        }
        prefix.into_iter().rev().map(move |left| {
            root = self.mul(root, back);
            let w = self.mul(root, self.mul(left, right));
            right = self.mul(right, self.sub(z, root));
            w
        })
    }

    fn lagrange(&self, n: usize, z: Element) -> Result<Vec<Element>, String> {
        // Include n in the same batch to use one inversion in total.
        let mut diff = Vec::with_capacity(n + 1);
        diff.push(self.encode(n as u128));
        diff.extend(self.points(n, self.one).map(|w| self.sub(z, w)));
        self.invert_all(&mut diff)?;
        let scale = self.mul(self.sub(self.pow(z, n as u128), self.one), diff[0]);
        for (i, root) in self.points(n, self.one).enumerate() {
            diff[i] = self.mul(scale, self.mul(root, diff[i + 1]));
        }
        diff.pop();
        Ok(diff)
    }

    fn pullback<'a>(
        &self,
        n: usize,
        z: Element,
        width: usize,
        gates: impl Iterator<Item = (&'a str, &'a [usize])>,
    ) -> Result<Pullback, String> {
        let mut result = Pullback {
            weights: vec![[ZERO; 3]; width],
            selectors: [ZERO; 2],
        };
        let weights = self.lagrange(n, z)?;
        let mut used = 0usize;
        for (op, ids) in gates {
            let (left, right, out, selector) = match (op, ids) {
                ("eq", [x, y]) => (*x, None, *y, 0),
                ("add", [x, y, z]) => (*x, Some(*y), *z, 0),
                ("mul", [x, y, z]) => (*x, Some(*y), *z, 1),
                ("ne" | "lt" | "le", [_, _]) => continue,
                _ => return Err("invalid projection gate".into()),
            };
            let &w = weights.get(used).ok_or("wrong public trace length")?;
            used += 1;
            for (j, idx) in [Some(left), right, Some(out)].into_iter().enumerate() {
                if let Some(i) = idx {
                    let slot = result.weights.get_mut(i).ok_or("invalid projection wire")?;
                    slot[j] = self.add(slot[j], w);
                }
            }
            result.selectors[selector] = self.add(result.selectors[selector], w);
        }
        if used == 0 || used.next_power_of_two().max(2) != n {
            return Err("wrong public trace length".into());
        }
        Ok(result)
    }
    #[cfg(test)]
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
fn reverse_weights_are_the_active_lagrange_basis() {
    let f = Field::select(&[0x17; 32]).unwrap();
    let z = f.encode(19);
    for n in [2, 8, 128] {
        let direct = f.lagrange(n, z).unwrap();
        for used in [1, n - 1, n] {
            let actual = f.reverse_lagrange(n, used, z);
            assert!(actual.eq(direct[..used].iter().rev().copied()));
            // The product form remains defined even on the trace. It must
            // select the corresponding active row or zero in padding.
            for (i, x) in f.points(n, f.one).enumerate() {
                let weights = f.reverse_lagrange(n, used, x);
                let expected = (0..used).rev().map(|j| if i == j { f.one } else { ZERO });
                assert!(weights.eq(expected));
            }
        }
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

#[test]
fn transpose_accumulates_aliases_and_omits_comparisons() {
    let f = Field::select(&[7; 32]).unwrap();
    let z = f.encode(53);
    let gates: [(&str, &[usize]); 7] = [
        ("eq", &[1, 1]),
        ("mul", &[0, 0, 1]),
        ("le", &[2, 1]),
        ("add", &[0, 1, 0]),
        ("ne", &[2, 1]),
        ("add", &[0, 0, 2]),
        ("mul", &[1, 2, 0]),
    ];
    let map = f.pullback(8, z, 4, gates.into_iter()).unwrap();
    let weights = f.lagrange(8, z).unwrap();
    assert_eq!(
        map.weights[0][0],
        f.add(weights[1], f.add(weights[2], weights[3]))
    );
    assert_eq!(map.weights[3], [ZERO; 3]);
    assert!(f.pullback(4, z, 4, gates.into_iter()).is_err());
    assert!(f.pullback(16, z, 4, gates.into_iter()).is_err());
    assert!(f.pullback(8, z, 2, gates.into_iter()).is_err());
    for i in 0..8 {
        let wires = [f.encode(i), f.encode(i + 1), f.encode(3 * i), f.encode(7)];
        let (dense, _) = f.trace_rows(gates.into_iter(), |i| wires[i], 0).unwrap();
        assert_eq!(
            map.evaluate(&f, &wires),
            f.evaluate_rows(&dense, z).unwrap()
        );
    }
}
