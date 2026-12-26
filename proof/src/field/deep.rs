//! Out-of-domain evaluations tying each trace column to its ordered rows.
//! The reference prover evaluates coefficients. The tape prover transposes
//! interpolation through the affine definitions. The full-opening verifier
//! always interpolates the original committed wires.
use super::{fold::Sampler, Element, Field, ZERO};
#[cfg(test)]
use crate::plan::Gate;
use crate::plan::Row;

impl Field {
    pub(super) fn generator(&self, size: usize) -> Element {
        debug_assert!(size.is_power_of_two());
        let mut g = self.root;
        for _ in size.ilog2()..128 {
            g = self.mul(g, g);
        }
        g
    }

    pub(super) fn query_domain(&self, size: usize) -> QueryDomain<'_> {
        let mut powers = Vec::with_capacity(size.ilog2() as usize + 1);
        powers.push(self.generator(size));
        for bit in 0..size.ilog2() as usize {
            powers.push(self.mul(powers[bit], powers[bit]));
        }
        QueryDomain {
            field: self,
            powers,
        }
    }

    pub(super) fn outside_point(
        &self,
        sampler: Sampler,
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
            let z = sampler.draw(self, h.clone().update(&counter.to_le_bytes()))?;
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

// Powers of the verifier's public domain generator, local to this field
// and claim. The same table supports all fold layers and the composition.
pub(super) struct QueryDomain<'a> {
    field: &'a Field,
    powers: Vec<Element>,
}

impl QueryDomain<'_> {
    /// Visit shift * g^i at nondecreasing indices 0 <= i <= n.
    /// Keep only g^(2^b) for this domain. An index gap costs one
    /// multiplication per set bit, including none for a repeated index.
    pub(super) fn ordered_points(
        &self,
        n: usize,
        shift: Element,
    ) -> impl FnMut(usize) -> Result<Element, String> + '_ {
        debug_assert!(n.is_power_of_two());
        // Halving the domain squares its generator. Drop one power per fold.
        let powers = &self.powers[self.powers.len() - (n.ilog2() as usize + 1)..];
        let mut previous = 0;
        let mut point = shift;
        move |i| {
            if i < previous || i > n {
                return Err("invalid ordered domain index".into());
            }
            let mut gap = i - previous;
            while gap != 0 {
                point = self.field.mul(point, powers[gap.trailing_zeros() as usize]);
                gap &= gap - 1;
            }
            previous = i;
            Ok(point)
        }
    }
}

// Owning the visitor releases compact words and live slots before FRI.
type Visit<'a> = dyn FnOnce(&mut dyn FnMut([Element; 5])) -> Result<(), String> + 'a;

pub(crate) enum Projection<'a> {
    #[cfg(test)]
    Reverse(
        &'a crate::opening::PreparedReplies<'a>,
        &'a mut Option<crate::opening::ReplyBatch>,
    ),
    Dense {
        wires: &'a [Element],
        rows: &'a mut dyn Iterator<Item = Row>,
    },
    Stream {
        visit: Box<Visit<'a>>,
        used: usize,
    },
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
        match self {
            Self::Dense { wires, rows } => {
                let map = field.pullback(n, z, wires.len(), rows)?;
                Ok(map.evaluate(field, wires))
            }
            Self::Stream { visit, used } => field.interpolate(n, z, used, visit),
            #[cfg(test)]
            Self::Reverse(prepared, batch) => {
                let reply = prepared.reply(n, z)?;
                let openings = reply.openings(field);
                *batch = Some(reply);
                Ok(openings)
            }
        }
    }
}

impl Field {
    // For roots w_i of X^n - 1, L_i(z) = (w_i/n) ∏_{j≠i}(z-w_j).
    // Save prefixes of the active rows only. Fold all padding factors
    // into the initial suffix, then stream weights in reverse row order.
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
        #[cfg(test)]
        let lifetime = crate::tape::pressure::hold(&prefix);
        prefix.into_iter().rev().map(move |left| {
            #[cfg(test)]
            let _ = &lifetime;
            root = self.mul(root, back);
            let w = self.mul(root, self.mul(left, right));
            right = self.mul(right, self.sub(z, root));
            w
        })
    }

    // The compact verifier consumes exact row projections in forward order.
    // Weight i is ((z^n - 1)/n) * root_i / (z - root_i), including when
    // n accounts for zero padding. Bound inversion scratch independently
    // of the number of wires and avoid storing any projected column.
    // Interpolation is provisional until the visitor has completed every
    // check. Neither the challenge nor a projection error can affect which
    // integer gates the visitor checks or which words it hashes.
    fn interpolate(
        &self,
        n: usize,
        z: Element,
        used: usize,
        visit: impl FnOnce(&mut dyn FnMut([Element; 5])) -> Result<(), String>,
    ) -> Result<[Element; 5], String> {
        const BATCH: usize = 64;
        if used.next_power_of_two().max(2) != n {
            return Err("wrong public trace length".into());
        }
        let mut out = [ZERO; 5];
        let scale = self.mul(
            self.sub(self.pow(z, n as u128), self.one),
            self.inverse_size(n),
        );
        let step = self.generator(n);
        let mut root = self.one;
        let mut diff = Vec::with_capacity(used.min(BATCH));
        let mut i = 0;
        let mut error = None;
        visit(&mut |row| {
            if error.is_some() {
                return;
            }
            if i == used {
                error = Some("extra projected row".to_owned());
                return;
            }
            if i % BATCH == 0 {
                diff.clear();
                let mut x = root;
                for _ in 0..(used - i).min(BATCH) {
                    diff.push(self.sub(z, x));
                    x = self.mul(x, step);
                }
                if let Err(e) = self.invert_all(&mut diff) {
                    error = Some(e);
                    return;
                }
            }
            let weight = self.mul(self.mul(scale, root), diff[i % BATCH]);
            for (o, value) in out.iter_mut().zip(row) {
                *o = self.add(*o, self.mul(weight, value));
            }
            root = self.mul(root, step);
            i += 1;
        })?;
        if let Some(error) = error {
            return Err(error);
        }
        if i != used {
            return Err("missing projected row".into());
        }
        Ok(out)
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

    fn pullback(
        &self,
        n: usize,
        z: Element,
        width: usize,
        rows: impl Iterator<Item = Row>,
    ) -> Result<Pullback, String> {
        let mut result = Pullback {
            weights: vec![[ZERO; 3]; width],
            selectors: [ZERO; 2],
        };
        let weights = self.lagrange(n, z)?;
        let mut used = 0usize;
        for row in rows {
            let &w = weights.get(used).ok_or("wrong public trace length")?;
            used += 1;
            for (j, idx) in row.data.into_iter().enumerate() {
                if let Some(i) = idx {
                    let slot = result.weights.get_mut(i).ok_or("invalid projection wire")?;
                    slot[j] = self.add(slot[j], w);
                }
            }
            result.selectors[row.selector] = self.add(result.selectors[row.selector], w);
        }
        if used.next_power_of_two().max(2) != n {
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
    let gates = [
        Gate::Eq([1, 1]),
        Gate::Mul([0, 0, 1]),
        Gate::Le([2, 1]),
        Gate::Add([0, 1, 0]),
        Gate::Ne([2, 1]),
        Gate::Add([0, 0, 2]),
        Gate::Mul([1, 2, 0]),
    ];
    let rows = || gates.iter().filter_map(|g| g.row());
    let map = f.pullback(8, z, 4, rows()).unwrap();
    let weights = f.lagrange(8, z).unwrap();
    assert_eq!(
        map.weights[0][0],
        f.add(weights[1], f.add(weights[2], weights[3]))
    );
    assert_eq!(map.weights[3], [ZERO; 3]);
    assert!(f.pullback(4, z, 4, rows()).is_err());
    assert!(f.pullback(16, z, 4, rows()).is_err());
    assert!(f.pullback(8, z, 2, rows()).is_err());
    for i in 0..8 {
        let wires = [f.encode(i), f.encode(i + 1), f.encode(3 * i), f.encode(7)];
        let (dense, _) = f.trace_rows(&gates, |i| wires[i], 0).unwrap();
        assert_eq!(
            map.evaluate(&f, &wires),
            f.evaluate_rows(&dense, z).unwrap()
        );
    }
}

#[test]
fn streamed_rows_match_interpolation_across_batch_boundaries() {
    let f = Field::select(&[42; 32]).unwrap();
    let z = f.encode(31);
    let rows = |used: usize| {
        (0..used).map(|i| std::array::from_fn::<_, 5, _>(|j| f.encode(((j + 1) * (i + 2)) as u128)))
    };
    for used in [0usize, 1, 63, 64, 65, 128, 173, 511] {
        let n = used.next_power_of_two().max(2);
        let mut cols: [Vec<_>; 5] = std::array::from_fn(|_| vec![ZERO; n]);
        for (i, row) in rows(used).enumerate() {
            for (col, x) in cols.iter_mut().zip(row) {
                col[i] = x;
            }
        }
        let expected = f.evaluate_rows(&cols, z).unwrap();
        let stream = |count| {
            f.interpolate(n, z, used, |push| {
                rows(count).for_each(push);
                Ok(())
            })
        };
        assert_eq!(stream(used).unwrap(), expected);
        assert!(stream(used + 1).is_err());
        if used > 0 {
            assert!(stream(used - 1).is_err());
        }
    }
}

#[test]
fn a_weight_error_cannot_interrupt_an_exact_walk() {
    let f = Field::select(&[12; 32]).unwrap();
    let mut visited = 0;
    // Deliberately outside the caller's precondition. The first batch
    // has a zero denominator, but the late exact failure still wins.
    let error = f
        .interpolate(128, f.one, 65, |push| {
            for _ in 0..65 {
                push([ZERO; 5]);
                visited += 1;
            }
            Err("last gate".into())
        })
        .unwrap_err();
    assert_eq!(visited, 65);
    assert_eq!(error, "last gate");
}

#[test]
fn ordered_points_agree_with_direct_evaluation() {
    for seed in [7, 42] {
        let f = Field::select(&[seed; 32]).unwrap();
        for log in 2..=17 {
            let domain = f.query_domain(1 << log);
            let shift = f.coset_shift(1 << log);
            let inv_shift = f.inverse(shift);
            for layer in (1..=log).rev() {
                let n = 1usize << layer;
                let g = f.generator(n);
                // Include a dense interval, sparse gaps, repeated positions
                // and the closed endpoint on every folded domain.
                let mut indices = vec![0, 0, n / 2 - 1, n / 2, n / 2 + 1, n - 1, n, n];
                indices.extend(0..n.min(32));
                indices.extend((0..32).map(|i| (i * i * 29 + 1) % n));
                indices.sort_unstable();
                let direct = |i| f.mul(shift, f.pow(g, i as u128));
                let mut point = domain.ordered_points(n, shift);
                for &i in &indices {
                    assert_eq!(point(i).unwrap(), direct(i));
                }
                assert!(point(n - 1).is_err());
                assert!(point(n + 1).is_err());
                assert_eq!(point(n).unwrap(), shift);
                let mut inverse = domain.ordered_points(n, inv_shift);
                for &i in indices.iter().rev() {
                    assert_eq!(f.mul(inverse(n - i).unwrap(), direct(i)), f.one);
                }
                assert_eq!(domain.ordered_points(n, shift)(n).unwrap(), shift);
            }
        }
    }
}
