//! Closed integer intervals with holes. Intersect constraints at the
//! representative, regardless of whether a value fits in a machine word.
//! Only the width of a finite search window needs to fit in an index.
use super::{affine::View, one, zero, Pool, Word};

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

pub(crate) struct Window {
    pub base: Word,
    pub high: usize,
    pub excluded: Vec<usize>,
}

impl Domain {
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
        let mut first = lo;
        p.add(&mut first, delta);
        if p.less(hi, first) {
            return Err(());
        }
        let period = if p.negative(divisor) {
            let mut n = zero();
            p.sub(&mut n, divisor);
            n
        } else {
            divisor
        };
        let mut second = first;
        p.add(&mut second, period);
        if p.less(hi, second) {
            return if self.excluded.contains(&first) {
                Err(())
            } else {
                Ok(Some(first))
            };
        }
        if !self.excluded.contains(&first) && !self.excluded.contains(&second) {
            return Ok(None);
        }
        // Each further visit either crosses a distinct hole or finds
        // one of the first two survivors. The span can be arbitrarily wide.
        let holes = self
            .excluded
            .iter()
            .collect::<std::collections::HashSet<_>>();
        let mut at = first;
        let mut found = None;
        while !p.less(hi, at) {
            if !holes.contains(&at) && found.replace(at).is_some() {
                return Ok(None);
            }
            p.add(&mut at, period);
        }
        found.map(Some).ok_or(())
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
    pub(super) fn intersect_image(&mut self, p: &mut Pool, view: View, source: &Self) {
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

    // x is an allowed candidate iff x = base + i for an included offset i.
    // A uniform translation thus preserves branch order and address shape.
    pub fn window(&self, p: &mut Pool) -> Option<Window> {
        let low = self
            .low
            .or_else(|| (self.origin == Origin::Input).then(zero))?;
        let high = self.high?;
        let high = distance(p, low, high)?;
        if high > 100_000 {
            return None;
        }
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
fn distance(p: &mut Pool, base: Word, mut end: Word) -> Option<usize> {
    if let (Some(l), Some(h)) = (base.index_value(), end.index_value()) {
        return h.checked_sub(l);
    }
    p.sub(&mut end, base);
    end.index_value()
}

impl Window {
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
