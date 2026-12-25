//! Necessary interval images of the original integer relations. Every
//! omitted endpoint means unknown, including those discarded by size.
use super::*;
use crate::number::Digits;

fn limbs(p: &Pool, x: Word) -> usize {
    match p.digits(x) {
        Digits::Inline(a) => a.len() * 2,
        Digits::Pooled(a) => a.len(),
    }
}

impl Domain {
    pub(in crate::solver) fn limb_limit<'a>(
        p: &Pool,
        values: impl Iterator<Item = Word>,
        roots: impl Iterator<Item = &'a Self>,
    ) -> usize {
        let seeds = roots.flat_map(|d| [d.low, d.high]).flatten();
        // Enough room for the product of any two initial magnitudes.
        // Successive squarings cannot double the bit count indefinitely.
        2 * values
            .chain(seeds)
            .chain([zero()])
            .map(|x| limbs(p, x))
            .max()
            .unwrap()
    }

    pub(in crate::solver) fn limit(&mut self, p: &Pool, n: usize) {
        self.low = self.low.filter(|&x| limbs(p, x) <= n);
        self.high = self.high.filter(|&x| limbs(p, x) <= n);
    }

    pub(in crate::solver) fn fits(p: &Pool, n: Word, limit: usize) -> bool {
        limbs(p, n) <= limit
    }

    // A term a*x²+b*x is also x*(a*x+b). Keep both this enclosure
    // and the global extremum implied by (2*a*x+b)² ≥ 0.
    pub(in crate::solver) fn polynomial(&self, p: &mut Pool, a: Word, b: Word) -> Self {
        let mut scale = Self::point(b);
        if a != zero() {
            let ax = Self::product(p, self, &Self::point(a), None);
            scale = Self::sum(p, &ax, &scale);
        }
        let mut image = Self::product(p, self, &scale, None);
        if a != zero() {
            let mut square = b;
            p.mul(&mut square, b);
            let mut width = if p.negative(a) { negate(p, a) } else { a };
            p.mul(&mut width, Word::small(4));
            let cap = p.divide(square, width).unwrap().0;
            if p.negative(a) {
                image.upper(p, cap);
            } else {
                let lo = negate(p, cap);
                image.lower(p, lo);
            }
        }
        image
    }

    // The upper discriminant gives one enclosing interval, and the
    // lower one cuts out the interval where the square is too small.
    pub(in crate::solver) fn restrict_polynomial(
        &mut self,
        p: &mut Pool,
        mut a: Word,
        mut b: Word,
        mut target: Self,
    ) -> Result<Option<(Word, Word)>, ()> {
        if target.empty(p) {
            return Err(());
        }
        if a == zero() {
            self.factor(p, &target, &Self::point(b))?;
            return Ok(None);
        }
        if p.negative(a) {
            a = negate(p, a);
            b = negate(p, b);
            target = target.negated_bounds(p);
        }
        let center = negate(p, b);
        let mut step = a;
        p.mul(&mut step, Word::small(2));
        let mut square = b;
        p.mul(&mut square, b);
        let disc = |p: &mut Pool, mut n: Word| {
            p.mul(&mut n, a);
            p.mul(&mut n, Word::small(4));
            p.add(&mut n, square);
            n
        };
        if let Some(high) = target.high {
            let d = disc(p, high);
            let (l, h) = Self::centered(p, center, d, step).ok_or(())?;
            self.lower(p, l);
            self.upper(p, h);
        }
        let Some(low) = target.low else {
            return Ok(None);
        };
        let mut d = disc(p, low);
        p.sub(&mut d, one());
        Ok(Self::centered(p, center, d, step).filter(|&(l, h)| !p.less(h, l)))
    }

    pub(in crate::solver) fn exchange(
        p: &mut Pool,
        op: &str,
        x: &Domain,
        y: &Domain,
    ) -> [Domain; 2] {
        let (mut a, mut b) = (Self::default(), Self::default());
        for (rev, d, other, hint) in [(false, x, y, &mut a), (true, y, x, &mut b)] {
            let bound = if op == "!=" {
                other
                    .endpoints()
                    .filter(|(a, b)| a == b && d.allows(p, *a))
                    .map(|(a, _)| a)
            } else if matches!(op, "<" | "<=") != rev {
                other.high
            } else {
                other.low
            };
            if let Some(n) = bound {
                hint.compare(p, op, rev, n);
            }
        }
        [a, b]
    }

    pub(in crate::solver) fn sum(p: &mut Pool, x: &Self, y: &Self) -> Self {
        let mut add = |x: Option<Word>, y: Option<Word>| {
            let mut z = x?;
            p.add(&mut z, y?);
            Some(z)
        };
        Self {
            low: add(x.low, y.low),
            high: add(x.high, y.high),
            ..Self::default()
        }
    }

    // z = x+y implies both x = z-y and y = z-x.
    pub(in crate::solver) fn addition(p: &mut Pool, x: &Self, y: &Self, z: &Self) -> [Self; 3] {
        let nx = x.negated_bounds(p);
        let ny = y.negated_bounds(p);
        [
            Self::sum(p, z, &ny),
            Self::sum(p, z, &nx),
            Self::sum(p, x, y),
        ]
    }

    // Upper endpoint in the nonnegative quadrant. A missing endpoint
    // is harmless if the other side is known to be at most zero.
    fn quadrant(p: &mut Pool, a: Option<Word>, b: Option<Word>) -> Option<Word> {
        if [a, b].into_iter().flatten().any(|n| !p.less(zero(), n)) {
            return Some(zero());
        }
        let mut n = a?;
        p.mul(&mut n, b?);
        Some(n)
    }

    // ScalarBounds.upper. Opposite signs put the maximum nearest zero.
    // Otherwise the two same-sign quadrants give the upper enclosure.
    fn product_high(p: &mut Pool, x: &Self, y: &Self, nx: &Self, ny: &Self) -> Option<Word> {
        for (a, b) in [(x, y), (y, x)] {
            if let (Some(mut l), Some(h)) = (a.low, b.high) {
                if !p.negative(l) && !p.less(zero(), h) {
                    p.mul(&mut l, h);
                    return Some(l);
                }
            }
        }
        let a = Self::quadrant(p, x.high, y.high)?;
        let b = Self::quadrant(p, nx.high, ny.high)?;
        Some(if p.less(a, b) { b } else { a })
    }

    pub(in crate::solver) fn product(
        p: &mut Pool,
        x: &Self,
        y: &Self,
        relative: Option<View>,
    ) -> Self {
        let nx = x.negated_bounds(p);
        let ny = y.negated_bounds(p);
        let mut d = Self {
            low: Self::product_high(p, &nx, y, x, &ny).map(|h| negate(p, h)),
            high: Self::product_high(p, x, y, &nx, &ny),
            ..Self::default()
        };
        if let Some(f) = relative {
            // In either orientation the discriminant u² ± 4z is
            // nonnegative, even with no individual factor bounds.
            let (_, delta) = f.discriminant(p, zero());
            let cap = p.divide(delta, Word::small(4)).unwrap().0;
            if f.reflected {
                d.upper(p, cap);
            } else {
                let lo = negate(p, cap);
                d.lower(p, lo);
            }
        }
        d
    }
}
