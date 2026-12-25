//! Exact bounds for signed variables. The lower and upper bounds are
//! independently optional. Translation by k changes the base by k, leaving
//! the offsets (and hence the shape of the search tree) unchanged.
use super::{one, Domain, Pool, Word};

#[derive(Default)]
pub(super) struct IntegerDomain {
    low: Option<Word>,
    high: Option<Word>,
    excluded: Vec<Word>,
}

impl IntegerDomain {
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
    pub fn compare(&mut self, p: &mut Pool, op: &str, reversed: bool, mut n: Word) {
        let strict = matches!(op, "<" | ">");
        if matches!(op, "!=" | "neq") {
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

    // A shared natural argument or a permutation can further restrict
    // the same representative. The absent upper endpoint is not a word.
    pub fn intersect(&mut self, p: &Pool, d: &Domain) {
        if let Some(low) = d.low {
            self.lower(p, Word::small(low));
        }
        if d.high != usize::MAX {
            self.upper(p, Word::small(d.high));
        }
        self.excluded
            .extend(d.excluded.iter().copied().map(Word::small));
    }
    pub fn empty(&self, p: &Pool) -> bool {
        matches!((self.low, self.high), (Some(l), Some(h)) if p.less(h, l))
    }
    pub fn allows(&self, p: &Pool, x: Word) -> bool {
        self.low.is_none_or(|l| !p.less(x, l))
            && self.high.is_none_or(|h| !p.less(h, x))
            && !self.excluded.contains(&x)
    }

    // x belongs to this finite interval iff x = base + i for an allowed
    // index i. Convert only differences to indices, never the endpoints.
    pub fn offsets(&self, p: &mut Pool) -> Option<(Word, Domain)> {
        let base = self.low?;
        let mut span = self.high?;
        p.sub(&mut span, base);
        let high = span.index_value()?;
        let mut excluded = Vec::new();
        for &n in &self.excluded {
            let mut offset = n;
            p.sub(&mut offset, base);
            if let Some(i) = offset.index_value() {
                excluded.push(i);
            }
        }
        Some((
            base,
            Domain {
                low: Some(0),
                high,
                excluded,
            },
        ))
    }
}
