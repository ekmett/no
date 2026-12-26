//! Closed integer intervals with holes. Intersect constraints at the
//! representative, regardless of whether a value fits in a machine word.
//! Only the width of a finite search window needs to fit in an index.
#[path = "integer_domain/arithmetic.rs"]
mod arithmetic;

use super::{
    affine::{negate, View},
    one, zero, ComparisonError, Pool, RankedRuns, Word,
};

/// A free untyped input defaults to a nonnegative enumeration. A computed
/// value can be negative. Neither convention is evidence about a variable.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Origin {
    #[default]
    Input,
    Computed,
    Signed,
}

#[derive(Default, Clone, PartialEq, Eq)]
pub(crate) struct Domain {
    low: Option<Word>,
    high: Option<Word>,
    excluded: Vec<Word>,
    origin: Origin,
}

const MAX_OFFSET: usize = 100_000;

pub(crate) struct Window {
    pub base: Word,
    pub high: usize,
    pub excluded: Vec<usize>,
}

// Prepay one pass per binary sort level and one for deduplication.
// No comparison sort runs first and reports its cost after the fact.
fn order_cost(n: usize) -> usize {
    if n < 2 {
        return 0;
    }
    n.saturating_mul((n - 1).ilog2() as usize + 2)
}

impl Domain {
    #[cfg(all(test, feature = "bench"))]
    pub(super) fn same_restrictions(&self, other: &Self) -> bool {
        self.origin == other.origin
            && self.low == other.low
            && self.high == other.high
            && self.excluded.iter().all(|n| other.excluded.contains(n))
            && other.excluded.iter().all(|n| self.excluded.contains(n))
    }

    pub(super) fn point(x: Word) -> Self {
        Self {
            low: Some(x),
            high: Some(x),
            ..Self::default()
        }
    }

    // Intersect explicit bounds with a congruence class. Err proves
    // emptiness. None leaves the choice open.
    pub(super) fn unique_residue(
        &self,
        p: &mut Pool,
        origin: Word,
        divisor: Word,
    ) -> Result<Option<Word>, ()> {
        let (Some(lo), Some(hi)) = (self.low, self.high) else {
            return Ok(None);
        };
        let mut shift = origin;
        p.sub(&mut shift, lo);
        // Euclidean remainders lie in [0, |divisor|) for either sign.
        let Some((_, delta)) = p.divide(shift, divisor) else {
            return Ok(None);
        };
        let mut at = lo;
        p.add(&mut at, delta);
        if p.less(hi, at) {
            return Err(());
        }
        let period = if p.negative(divisor) {
            let mut n = zero();
            p.sub(&mut n, divisor);
            n
        } else {
            divisor
        };
        // Two surviving points settle the question. Keep those
        // first probes cheap and index holes only on a third visit.
        let mut linear = 2;
        let mut index = None;
        let mut excluded = |x: Word| {
            if linear > 0 {
                linear -= 1;
                return self.excluded.contains(&x);
            }
            index
                .get_or_insert_with(|| {
                    let mut holes = std::collections::HashSet::with_capacity(self.excluded.len());
                    for run in self.excluded.chunk_by(|a, b| a == b) {
                        holes.insert(&run[0]);
                    }
                    holes
                })
                .contains(&x)
        };

        // Every visit now consumes a distinct hole or a survivor.
        let mut found = None;
        loop {
            if !excluded(at) && found.replace(at).is_some() {
                return Ok(None);
            }
            p.add(&mut at, period);
            if p.less(hi, at) {
                return found.map(Some).ok_or(());
            }
        }
    }

    pub(super) fn extent(&self) -> (Option<Word>, Option<Word>, usize) {
        (self.low, self.high, self.excluded.len())
    }

    // Each of these facts can become known only once.
    pub(super) fn progress(&self, p: &Pool) -> [bool; 5] {
        [
            self.bounded_below(),
            self.bounded_above(),
            self.low.is_some_and(|x| !p.negative(x)),
            self.high.is_some_and(|x| !p.less(zero(), x)),
            !self.allows(p, zero()),
        ]
    }

    // AffineView.View.square_iff bounds |2*x-u| by the integer square
    // root of the largest discriminant. Reflection swaps endpoint roles.
    pub(super) fn quadratic(&mut self, p: &mut Pool, out: &Domain, other: View) -> Result<(), ()> {
        let high = if other.reflected { out.low } else { out.high };
        let Some(h) = high else {
            return Ok(());
        };
        let (u, d) = other.discriminant(p, h);
        let (lo, hi) = Self::centered(p, u, d, Word::small(2)).ok_or(())?;
        self.lower(p, lo);
        self.upper(p, hi);
        Ok(())
    }

    // For t = 2*x-u, the opposite endpoint requires t² ≥ D. Its
    // forbidden interval therefore uses the same inversion at D-1.
    pub(super) fn quadratic_gap(&self, p: &mut Pool, other: View) -> Option<(Word, Word)> {
        let low = if other.reflected { self.high } else { self.low }?;
        let (u, mut d) = other.discriminant(p, low);
        p.sub(&mut d, one());
        let (lo, hi) = Self::centered(p, u, d, Word::small(2))?;
        (!p.less(hi, lo)).then_some((lo, hi))
    }

    fn centered(p: &mut Pool, u: Word, d: Word, step: Word) -> Option<(Word, Word)> {
        let cap = p.floor_square_root(d)?;
        let mut hi = u;
        p.add(&mut hi, cap);
        let upper = p.divide(hi, step).unwrap().0;
        let mut lo = cap;
        p.sub(&mut lo, u);
        let lower = p.divide(lo, step).unwrap().0;
        Some((negate(p, lower), upper))
    }

    pub(super) fn ranked(&self, p: &mut Pool, gaps: Vec<(Word, Word)>) -> Option<RankedRuns> {
        let points = self.excluded.iter().map(|&x| (x, x));
        RankedRuns::excluding(p, self.endpoints()?, gaps.into_iter().chain(points))
            .filter(|r| r.len() <= MAX_OFFSET + 1)
    }

    // Restrict x given z=x*y. These cases follow ScalarBounds.inverse_ok.
    // The original equation checks divisibility and every remaining hole.
    pub(crate) fn factor(&mut self, p: &mut Pool, out: &Domain, other: &Domain) -> Result<(), ()> {
        if out.allows(p, zero()) && other.allows(p, zero()) {
            return Ok(());
        }
        // From here y cannot be zero. With either sign possible,
        // |x| ≤ |z|. With a fixed sign use the appropriate quotient.
        let positive = other.low.is_some_and(|x| !p.negative(x));
        let negative = other.high.is_some_and(|x| !p.less(zero(), x));
        match (positive, negative) {
            (true, true) => return Err(()),
            (false, false) => {
                if let Some((lo, hi)) = out.endpoints() {
                    let l = negate(p, lo);
                    self.symmetric(p, if p.less(l, hi) { hi } else { l });
                }
            }
            (true, false) => self.quotient(p, out, other),
            (false, true) => {
                // Replace y,z by -y,-z. The quotient x stays unchanged.
                let out = out.negated_bounds(p);
                let other = other.negated_bounds(p);
                self.quotient(p, &out, &other);
            }
        }
        Ok(())
    }

    fn symmetric(&mut self, p: &mut Pool, cap: Word) {
        let low = negate(p, cap);
        self.lower(p, low);
        self.upper(p, cap);
    }

    pub(super) fn negated_bounds(&self, p: &mut Pool) -> Self {
        Self {
            low: self.high.map(|x| negate(p, x)),
            high: self.low.map(|x| negate(p, x)),
            ..Self::default()
        }
    }

    // Given x*y ≤ h with y > 0, the largest x uses the least divisor
    // if h ≥ 0 and the greatest divisor otherwise. With no upper bound
    // on y a negative quotient is still at most -1.
    fn quotient(&mut self, p: &mut Pool, out: &Domain, other: &Domain) {
        let upper = |p: &mut Pool, h| {
            let divisor = if p.negative(h) {
                let Some(y) = other.high else {
                    return negate(p, one());
                };
                y
            } else {
                other.low.filter(|&y| p.less(zero(), y)).unwrap_or_else(one)
            };
            p.divide(h, divisor).unwrap().0
        };
        if let Some(hi) = out.high {
            let x = upper(p, hi);
            self.upper(p, x);
        }
        if let Some(lo) = out.low {
            let h = negate(p, lo);
            let x = upper(p, h);
            let low = negate(p, x);
            self.lower(p, low);
        }
    }

    pub fn defaults_to_zero(&self) -> bool {
        self.origin == Origin::Input && self.low.is_none()
    }

    pub(super) fn image_low(&self, p: &mut Pool, view: View) -> Option<Word> {
        let v = if view.reflected { self.high } else { self.low };
        v.map(|n| view.eval(p, n))
    }

    // Intersect self with the image of source under an exact change of
    // coordinates. Only explicit facts move, never an enumeration default.
    pub(super) fn intersect_bounds(&mut self, p: &mut Pool, view: View, source: &Self) {
        let high = if view.reflected {
            source.low
        } else {
            source.high
        };
        if let Some(y) = source.image_low(p, view) {
            self.lower(p, y);
        }
        if let Some(x) = high {
            let y = view.eval(p, x);
            self.upper(p, y);
        }
    }

    pub(super) fn constrains_image(&self) -> bool {
        self.low.is_some() || self.high.is_some() || !self.excluded.is_empty()
    }

    pub(super) fn intersect_image(&mut self, p: &mut Pool, view: View, source: &Self) {
        self.intersect_bounds(p, view, source);
        for &x in &source.excluded {
            self.excluded.push(view.eval(p, x));
        }
    }

    pub fn signed(&mut self) {
        self.origin = Origin::Signed;
    }
    pub fn computed(&mut self) {
        if self.origin == Origin::Input {
            self.origin = Origin::Computed;
        }
    }
    pub fn signed_roots(&self, p: &Pool) -> bool {
        self.origin == Origin::Signed || self.low.is_some_and(|l| p.negative(l))
    }
    pub fn bounded_below(&self) -> bool {
        self.low.is_some()
    }
    pub fn bounded_above(&self) -> bool {
        self.high.is_some()
    }
    pub fn lower(&mut self, p: &Pool, v: Word) {
        if self.low.is_none_or(|old| p.less(old, v)) {
            self.low = Some(v);
        }
    }
    pub fn upper(&mut self, p: &Pool, v: Word) {
        if self.high.is_none_or(|old| p.less(v, old)) {
            self.high = Some(v);
        }
    }
    // Drop holes on a temporary hull only. The original window
    // retains its exact exclusions and still tests every live goal.
    pub(super) fn retain_bounds(&mut self) {
        self.excluded.clear();
    }

    pub fn exclude(&mut self, values: &[Word]) {
        self.excluded.extend_from_slice(values);
    }
    pub fn compare(&mut self, p: &mut Pool, op: &str, reversed: bool, mut n: Word) {
        let strict = matches!(op, "<" | ">");
        if op == "!=" {
            self.excluded.push(n);
        } else if matches!(op, "<" | "<=") != reversed {
            if strict {
                p.sub(&mut n, one());
            }
            self.upper(p, n);
        } else {
            if strict {
                p.add(&mut n, one());
            }
            self.lower(p, n);
        }
    }
    // Cut for 2*x ⋈ n. The Euclidean remainder is zero or one, even
    // for n < 0. An odd value can never exclude an integer root.
    pub(super) fn compare_twice(
        &mut self,
        p: &mut Pool,
        op: &str,
        reversed: bool,
        n: Word,
    ) -> bool {
        let (q, r) = p.divide(n, Word::small(2)).unwrap();
        if r == zero() {
            self.compare(p, op, reversed, q);
        } else if op == "!=" {
            return false;
        } else if matches!(op, "<" | "<=") != reversed {
            self.upper(p, q);
        } else {
            self.compare(p, ">", false, q);
        }
        true
    }

    pub(super) fn limits(&self) -> (Option<Word>, Option<Word>) {
        (self.low, self.high)
    }

    // Pull back a whole gap after its two ports become the same root.
    pub(super) fn intersect_twice(&mut self, p: &mut Pool, view: View, gap: &Self) {
        let mut bounds = Self::default();
        bounds.intersect_bounds(p, view, gap);
        if let Some(lo) = bounds.low {
            self.compare_twice(p, ">=", false, lo);
        }
        if let Some(hi) = bounds.high {
            self.compare_twice(p, "<=", false, hi);
        }
        for &hole in &gap.excluded {
            let n = view.eval(p, hole);
            self.compare_twice(p, "!=", false, n);
        }
    }

    pub(super) fn window_cost(&self) -> usize {
        self.excluded
            .len()
            .saturating_add(order_cost(self.excluded.len()))
    }

    // For x-y in [lo,hi], all possible y lie in [x-hi,x-lo].
    // For x+y they lie in [lo-x,hi-x]. Reject x if this entire
    // translated interval occurs among the peer's explicit holes.
    pub(super) fn exclude_band(
        &mut self,
        p: &mut Pool,
        peer: &Self,
        band: &Self,
        plus: bool,
        left: &mut usize,
    ) -> Option<()> {
        if peer.excluded.is_empty() {
            return Some(());
        }
        let Some((lo, hi)) = band.endpoints() else {
            return Some(());
        };
        // A zero width is possible when two half-bands meet after relabeling.
        *left = left.checked_sub(1)?;
        let Some(width) = distance(p, lo, hi).filter(|&n| n < peer.excluded.len()) else {
            return Some(());
        };
        *left = left.checked_sub(peer.window_cost())?;
        let mut points = peer.excluded.clone();
        points.sort_unstable_by(|&a, &b| {
            if a == b {
                std::cmp::Ordering::Equal
            } else if p.less(a, b) {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        });
        points.dedup();
        for run in points.windows(width + 1) {
            *left = left.checked_sub(1)?;
            if distance(p, run[0], run[width]) == Some(width) {
                *left = left.checked_sub(1)?;
                let mut x = if plus { lo } else { hi };
                if plus {
                    p.sub(&mut x, run[0]);
                } else {
                    p.add(&mut x, run[0]);
                }
                self.excluded.push(x);
            }
        }
        Some(())
    }

    // x+y in sum and x-y in difference. Intersecting the three
    // intervals for y gives the necessary and sufficient bounds on x.
    // Keep exclusions on x. The original tests still check the others.
    pub(super) fn project_pair(
        &mut self,
        p: &mut Pool,
        peer: &Self,
        sum: &Self,
        difference: &Self,
    ) {
        let negative = peer.negated_bounds(p);
        for image in [Self::sum(p, sum, &negative), Self::sum(p, difference, peer)] {
            if let Some(lo) = image.low {
                self.lower(p, lo);
            }
            if let Some(hi) = image.high {
                self.upper(p, hi);
            }
        }
        let twice = Self::sum(p, sum, difference);
        if let Some(lo) = twice.low {
            self.compare_twice(p, ">=", false, lo);
        }
        if let Some(hi) = twice.high {
            self.compare_twice(p, "<=", false, hi);
        }
    }
    // Explicit endpoints only. A missing lower bound carries no fact.
    pub fn endpoints(&self) -> Option<(Word, Word)> {
        Some((self.low?, self.high?))
    }
    pub fn empty(&self, p: &Pool) -> bool {
        matches!((self.low, self.high), (Some(l), Some(h)) if p.less(h, l))
    }
    pub fn allows(&self, p: &Pool, x: Word) -> bool {
        self.low.is_none_or(|l| !p.less(x, l))
            && self.high.is_none_or(|h| !p.less(h, x))
            && !self.excluded.contains(&x)
    }

    // Bit v-1 is allows(v) for 1 <= v <= size. A bound outside the
    // index range clips by sign. Such a hole can never name a bit.
    pub(super) fn support_mask(&self, p: &Pool, size: usize) -> u64 {
        debug_assert!((1..=64).contains(&size));
        let index = |x: Word| {
            x.index_value()
                .unwrap_or_else(|| if p.negative(x) { 0 } else { usize::MAX })
        };
        let lo = self.low.map_or(1, index).max(1);
        let hi = self.high.map_or(size, index).min(size);
        self.interval_mask(1, lo, hi)
    }

    // Offset zero denotes base, which need not be 1. Require actual
    // finite endpoints here: clipping a wider domain could lose answers.
    pub(super) fn exact_mask(&self, base: usize) -> Option<u64> {
        let (lo, hi) = self.endpoints()?;
        let (lo, hi) = (lo.index_value()?, hi.index_value()?);
        (lo >= base && hi <= base.saturating_add(63)).then(|| self.interval_mask(base, lo, hi))
    }

    fn interval_mask(&self, base: usize, lo: usize, hi: usize) -> u64 {
        if lo > hi {
            return 0;
        }
        let mut mask = (u64::MAX << (lo - base)) & (u64::MAX >> (63 - (hi - base)));
        for &x in &self.excluded {
            if let Some(v) = x.index_value().filter(|v| (lo..=hi).contains(v)) {
                mask &= !(1u64 << (v - base));
            }
        }
        mask
    }

    // Price a finite class without sorting its exclusions or expanding
    // the candidate list. Explicit endpoints are essential: a default
    // zero floor is not evidence. Repeated and exterior holes can only
    // make the optimistic lower bound smaller.
    pub(super) fn compact_holes(&self, p: &mut Pool, limit: usize) -> Option<usize> {
        if self.excluded.is_empty() {
            return None;
        }
        let (lo, hi) = self.endpoints()?;
        let mark = p.mark();
        let high = distance(p, lo, hi);
        p.rewind(mark);
        let high = high?;
        if high >= 64 || (high + 1).saturating_sub(self.excluded.len()) >= limit {
            return None;
        }
        let mask = if let Some(mask) = lo.index_value().and_then(|base| self.exact_mask(base)) {
            mask
        } else {
            // Only after the full signed membership test does subtraction
            // modulo 64 give the exact offset, including across zero.
            let base = p.residue64(lo);
            let mut mask = u64::MAX >> (63 - high);
            for &x in &self.excluded {
                if !p.less(x, lo) && !p.less(hi, x) {
                    let offset = p.residue64(x).wrapping_sub(base) & 63;
                    mask &= !(1u64 << offset);
                }
            }
            mask
        };
        let n = mask.count_ones() as usize;
        (n <= high && n < limit).then_some(n)
    }

    fn window_span(&self, p: &mut Pool) -> Option<(Word, usize)> {
        let low = self
            .low
            .or_else(|| (self.origin == Origin::Input).then(zero))?;
        let high = self.high?;
        let high = distance(p, low, high)?;
        if high > MAX_OFFSET {
            return None;
        }
        Some((low, high))
    }

    // Share the ordinary window's admission bound. A sparse support
    // alone cannot resolve an otherwise suspended enumeration.
    pub(super) fn ranked_window(&self, p: &mut Pool) -> Option<RankedRuns> {
        self.window_span(p)?;
        self.ranked(p, vec![])
    }

    // x is an allowed candidate iff x = base + i for an included offset i.
    // A uniform translation thus preserves branch order and address shape.
    pub fn window(&self, p: &mut Pool) -> Option<Window> {
        let (low, high) = self.window_span(p)?;
        let mut excluded: Vec<_> = self
            .excluded
            .iter()
            .filter_map(|&v| distance(p, low, v).filter(|&i| i <= high))
            .collect();
        excluded.sort_unstable();
        excluded.dedup();
        Some(Window {
            base: low,
            high,
            excluded,
        })
    }
    pub fn defer_square(&self) -> bool {
        self.origin == Origin::Computed && !self.bounded_below()
    }
}

// Small inputs, including permutations, use machine subtraction directly.
pub(super) fn distance(p: &mut Pool, base: Word, mut end: Word) -> Option<usize> {
    if let (Some(l), Some(h)) = (base.index_value(), end.index_value()) {
        return h.checked_sub(l);
    }
    p.sub(&mut end, base);
    end.index_value()
}

impl Window {
    // Intersect in the wire's own direction. Rebasing the lower
    // endpoint must also rebase every previously excluded offset.
    pub(super) fn restrict(
        &mut self,
        p: &mut Pool,
        view: View,
        root: &Domain,
        left: &mut usize,
    ) -> Result<(), ComparisonError> {
        let mut d = Domain::default();
        d.intersect_bounds(p, view, root);
        let mut top = self.base;
        p.add(&mut top, Word::small(self.high));
        d.lower(p, self.base);
        d.upper(p, top);
        if d.empty(p) {
            return Err(ComparisonError::Impossible);
        }
        // A nonempty intersection fits the original finite span.
        let mut next = d.window(p).expect("intersection exceeds original window");
        let shift = distance(p, self.base, next.base).expect("invalid window shift");
        let n = root.excluded.len() + self.excluded.len();
        *left = left.checked_sub(n).ok_or(ComparisonError::Exhausted)?;
        next.excluded.extend(root.excluded.iter().filter_map(|&v| {
            let x = view.eval(p, v);
            distance(p, next.base, x).filter(|&i| i <= next.high)
        }));
        let merging = !next.excluded.is_empty();
        next.excluded.extend(
            self.excluded
                .iter()
                .filter_map(|x| x.checked_sub(shift).filter(|&y| y <= next.high)),
        );
        if merging {
            *left = left
                .checked_sub(order_cost(next.excluded.len()))
                .ok_or(ComparisonError::Exhausted)?;
            next.excluded.sort_unstable();
            next.excluded.dedup();
        }
        if next.len() == 0 {
            return Err(ComparisonError::Impossible);
        }
        *self = next;
        Ok(())
    }
    pub fn len(&self) -> usize {
        self.high + 1 - self.excluded.len()
    }
    pub fn offsets(&self) -> Vec<usize> {
        let mut values = Vec::with_capacity(self.len());
        let mut next = 0;
        for &hole in &self.excluded {
            values.extend(next..hole);
            next = hole + 1;
        }
        values.extend(next..=self.high);
        values
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_holes_ignore_aliasing_low_bits_and_duplicates() {
        let p = &mut Pool::new();
        for low in ["0", "-31", &"9".repeat(95), &format!("-{}", "9".repeat(95))] {
            let lo = p.integer(low);
            let points: Vec<_> = (0..=128)
                .map(|i| {
                    let mut x = lo;
                    p.add(&mut x, Word::small(i));
                    x
                })
                .collect();
            let mut d = Domain {
                low: Some(lo),
                high: Some(points[63]),
                ..Domain::default()
            };
            // Every exterior point aliases an interior one modulo 64.
            d.exclude(&points[64..128]);
            d.exclude(&points[1..64]);
            d.exclude(&points[1..64]);
            assert_eq!(d.compact_holes(p, 2), Some(1));
            assert!(d.allows(p, lo));
            d.exclude(&[lo]);
            assert_eq!(d.compact_holes(p, 1), Some(0));
            d.high = Some(points[128]);
            assert!(d.allows(p, points[128]));
            assert_eq!(d.compact_holes(p, 1), None);
            d.low = None;
            assert_eq!(d.compact_holes(p, 1), None);
        }
    }

    #[test]
    fn permutation_bits_match_signed_membership() {
        let mut p = Pool::new();
        let negative = p.integer(&format!("-{}", "9".repeat(100)));
        let huge = p.integer(&"9".repeat(100));
        let wide = Word::from_limbs([1, 1, 0, 0]).unwrap();
        let limits = [
            None,
            Some(negative),
            Some(zero()),
            Some(one()),
            Some(Word::small(2)),
            Some(Word::small(63)),
            Some(Word::small(64)),
            Some(Word::small(65)),
            Some(Word::small(usize::MAX)),
            Some(wide),
            Some(huge),
        ];
        for low in limits {
            for high in limits {
                let mut d = Domain {
                    low,
                    high,
                    ..Domain::default()
                };
                for holes in [
                    &[][..],
                    &[negative, zero(), huge, wide, Word::small(63), one(), one()],
                    &[Word::small(64), Word::small(64)],
                ] {
                    d.exclude(holes);
                    for size in [1, 2, 32, 63, 64] {
                        let mut expected = 0;
                        for v in 1..=size {
                            if d.allows(&p, Word::small(v)) {
                                expected |= 1u64 << (v - 1);
                            }
                        }
                        assert_eq!(d.support_mask(&p, size), expected);
                    }
                    for base in [0, 1, 2, usize::MAX - 63] {
                        if let Some(mask) = d.exact_mask(base) {
                            for i in 0..64 {
                                assert_eq!(
                                    mask & (1u64 << i) != 0,
                                    d.allows(&p, Word::small(base + i))
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn band_work_tracks_holes_and_interruption_preserves_the_window() {
        let mut p = Pool::new();
        let peer = Domain {
            excluded: (0..128).map(|i| Word::small((i * 37) % 128)).collect(),
            ..Domain::default()
        };
        let mut band = Domain {
            low: Some(zero()),
            high: Some(p.integer(&"9".repeat(120))),
            ..Domain::default()
        };
        let mut cuts = Domain::default();
        let mut small = peer.excluded.len() / 2;
        // The band is wider than the entire support, even before deduplication.
        assert!(cuts
            .exclude_band(&mut p, &peer, &band, false, &mut small)
            .is_some());
        assert!(cuts.excluded.is_empty());
        band.high = Some(one());
        assert!(cuts
            .exclude_band(&mut p, &peer, &band, false, &mut small)
            .is_none());
        assert!(cuts.excluded.is_empty());
        let mut plenty = 8192;
        cuts.exclude_band(&mut p, &peer, &band, false, &mut plenty)
            .unwrap();
        let mut w = Window {
            base: zero(),
            high: 128,
            excluded: vec![1, 23],
        };
        let prior = w.offsets();
        let view = View::translation(zero());
        assert!(matches!(
            w.restrict(&mut p, view, &cuts, &mut 0),
            Err(ComparisonError::Exhausted)
        ));
        assert_eq!(w.offsets(), prior);
        assert!(w.restrict(&mut p, view, &cuts, &mut plenty).is_ok());
        assert_eq!(w.offsets(), [0, 128]);
    }

    #[test]
    fn signed_pair_projection_matches_integer_fibers() {
        let mut p = Pool::new();
        let word = |i: i32| p.integer(&i.to_string());
        let values: Vec<_> = (-9..=9).map(word).collect();
        let value = |x: i32| values[(x + 9) as usize];
        let mut intervals = Vec::new();
        for lo in [None, Some(-2), Some(0), Some(1)] {
            for hi in [None, Some(-1), Some(0), Some(2)] {
                let d = Domain {
                    low: lo.map(value),
                    high: hi.map(value),
                    ..Default::default()
                };
                if !d.empty(&p) {
                    intervals.push(d);
                }
            }
        }
        for y in &intervals {
            for sum in &intervals {
                for delta in &intervals {
                    let mut x = Domain::default();
                    x.exclude(&[value(1)]);
                    x.project_pair(&mut p, y, sum, delta);
                    for a in -3..=3 {
                        // Each finite endpoint of the remaining y interval
                        // lies in [-5,5], even with a missing opposite bound.
                        let supported = a != 1
                            && (-5..=5).any(|b| {
                                y.allows(&p, value(b))
                                    && sum.allows(&p, value(a + b))
                                    && delta.allows(&p, value(a - b))
                            });
                        assert_eq!(x.allows(&p, value(a)), supported);
                    }
                }
            }
        }
    }

    #[test]
    fn mirrored_comparisons_preserve_the_original_offset_sequence() {
        let mut p = Pool::new();
        for origin in [
            "0".to_string(),
            "7".repeat(95),
            format!("-{}", "8".repeat(95)),
        ] {
            let shift = p.integer(&origin);
            let mut base = shift;
            p.sub(&mut base, Word::small(6));
            for slope in [1, -1] {
                let sign = p.integer(&slope.to_string());
                let view = View::unit(&mut p, sign, shift).unwrap();
                for bound in -16..=16 {
                    let k = p.integer(&bound.to_string());
                    for reversed in [false, true] {
                        for op in ["<", "<=", ">", ">=", "!="] {
                            let mut root = Domain::default();
                            root.compare_twice(&mut p, op, reversed, k);
                            let mut window = Window {
                                base,
                                high: 12,
                                excluded: vec![1, 5, 10],
                            };
                            let mut want = window.offsets();
                            want.retain(|&i| {
                                let v = 2 * slope * (i as i32 - 6);
                                let (x, y) = if reversed { (bound, v) } else { (v, bound) };
                                match op {
                                    "<" => x < y,
                                    "<=" => x <= y,
                                    ">" => x > y,
                                    ">=" => x >= y,
                                    _ => x != y,
                                }
                            });
                            if window.restrict(&mut p, view, &root, &mut 1000).is_err() {
                                assert!(want.is_empty());
                            } else {
                                let start = distance(&mut p, base, window.base).unwrap();
                                let got: Vec<_> =
                                    window.offsets().into_iter().map(|i| start + i).collect();
                                assert_eq!(got, want);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn signed_polynomial_bands_are_exact() {
        let p = &mut Pool::new();
        let values: Vec<_> = (-8..=8).map(|x| p.integer(&x.to_string())).collect();
        let word = |x: i32| values[(x + 8) as usize];
        // Beyond this range every nonconstant term has magnitude > 4.
        for a in -3..=3 {
            for b in -3..=3 {
                if a == 0 && b == 0 {
                    continue;
                }
                for lo in -4..=4 {
                    for hi in lo..=4 {
                        let mut d = Domain::default();
                        let mut out = Domain::default();
                        out.lower(p, word(lo));
                        out.upper(p, word(hi));
                        let truth: Vec<_> = (-8..=8)
                            .filter(|&x| (lo..=hi).contains(&(a * x * x + b * x)))
                            .map(word)
                            .collect();
                        match d.restrict_polynomial(p, word(a), word(b), out) {
                            Err(()) => assert!(truth.is_empty()),
                            Ok(cut) => {
                                let runs = d.ranked(p, cut.into_iter().collect()).unwrap();
                                assert_eq!(runs.len(), truth.len());
                                for (i, &x) in truth.iter().enumerate() {
                                    assert!(runs.select(p, i) == x);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Each satisfying assignment survives inversion, including when a
    // bound is absent, crosses zero or excludes zero in its interior.
    #[test]
    fn product_bounds_preserve_every_witness() {
        let p = &mut Pool::new();
        let mut endpoints = vec![None];
        endpoints.extend((-2..=2).map(|x| Some(p.integer(&x.to_string()))));
        let mut domains = Vec::new();
        for &low in &endpoints {
            for &high in &endpoints {
                let mut d = Domain {
                    low,
                    high,
                    ..Domain::default()
                };
                if !d.empty(p) {
                    domains.push(d.clone());
                    d.exclude(&[zero()]);
                    domains.push(d);
                }
            }
        }
        let witnesses: Vec<_> = (-4..=4)
            .flat_map(|x| (-4..=4).map(move |y| [x, y, x * y]))
            .map(|row| row.map(|v| p.integer(&v.to_string())))
            .collect();
        for out in &domains {
            for sibling in &domains {
                let mut d = Domain::default();
                let ok = d.factor(p, out, sibling).is_ok();
                let image = Domain::product(p, out, sibling, None);
                for &[x, y, z] in &witnesses {
                    if out.allows(p, x) && sibling.allows(p, y) {
                        assert!(image.allows(p, z));
                    }
                    if sibling.allows(p, y) && out.allows(p, z) {
                        assert!(ok && d.allows(p, x));
                    }
                }
            }
        }
    }

    #[test]
    fn progression_preserves_all_overlaps_and_holes() {
        let p = &mut Pool::new();
        for lo in [-6i32, 0, 5] {
            for n in 1..=7 {
                let span = (lo..lo + n)
                    .map(|x| p.integer(&x.to_string()))
                    .collect::<Vec<_>>();
                for mask in 0..1 << n {
                    let mut d = Domain::default();
                    d.lower(p, span[0]);
                    d.upper(p, *span.last().unwrap());
                    for (i, &v) in span.iter().enumerate() {
                        if mask & (1 << i) != 0 {
                            d.exclude(&[v, v]);
                        }
                    }
                    for k in [-4i32, -3, -2, 2, 3, 4] {
                        let step = p.integer(&k.to_string());
                        for a in [-2, 0, 1] {
                            let origin = p.integer(&a.to_string());
                            let truth = span
                                .iter()
                                .copied()
                                .enumerate()
                                .filter_map(|(i, v)| {
                                    (mask & (1 << i) == 0 && (lo + i as i32 - a) % k == 0)
                                        .then_some(v)
                                })
                                .collect::<Vec<_>>();
                            let expected = match truth.as_slice() {
                                [] => Err(()),
                                [v] => Ok(Some(*v)),
                                _ => Ok(None),
                            };
                            assert!(
                                d.unique_residue(p, origin, step) == expected,
                                "lo={lo} n={n} holes={mask} residue={a} step={k}"
                            );
                        }
                    }
                }
            }
        }
        // A default enumeration starting point cannot prove uniqueness.
        let mut open = Domain::default();
        open.upper(p, one());
        assert!(matches!(
            open.unique_residue(p, zero(), Word::small(3)),
            Ok(None)
        ));
    }
}
