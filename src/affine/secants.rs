//! For a fixed factor r-u, observations of (r-u)*(s-v) are affine in v.
//! Bound the common slope using upper and lower endpoints of different
//! observations. A group of n offsets needs no list of all n² pairs.
use super::*;

#[derive(Clone, Copy)]
struct Column {
    offset: Word,
    low: Option<Word>,
    high: Option<Word>,
}

#[derive(Clone, Copy)]
struct Point {
    x: Word,
    y: Word,
}

// Increasing abscissas. True iff the third point is on or above
// the extension of the first segment. Discard temporary wide products.
fn above(p: &mut Pool, a: Point, b: Point, c: Point) -> bool {
    let mark = p.mark();
    let mut dx = b.x;
    let mut dy = b.y;
    let mut x = c.x;
    let mut y = c.y;
    p.sub(&mut dx, a.x);
    p.sub(&mut dy, a.y);
    p.sub(&mut x, a.x);
    p.sub(&mut y, a.y);
    p.mul(&mut dx, y);
    p.mul(&mut dy, x);
    let answer = !p.less(dx, dy);
    p.rewind(mark);
    answer
}

#[derive(Default)]
struct Hull(Vec<Point>);

impl Hull {
    fn push(&mut self, p: &mut Pool, q: Point) {
        while let [.., a, b] = self.0.as_slice() {
            if !above(p, *a, *b, q) {
                break;
            }
            self.0.pop();
        }
        self.0.push(q);
    }

    // The upper hull has decreasing slopes. At a query to its right
    // the extended segments have decreasing heights. The first one
    // below the query starts at a minimum-slope tangent point.
    fn slope(&self, p: &mut Pool, q: Point) -> Option<Word> {
        let mut l = 0;
        let mut r = self.0.len().checked_sub(1)?;
        while l < r {
            let i = l + (r - l) / 2;
            if above(p, self.0[i], self.0[i + 1], q) {
                r = i;
            } else {
                l = i + 1;
            }
        }
        let mut dx = q.x;
        let mut dy = q.y;
        p.sub(&mut dx, self.0[l].x);
        p.sub(&mut dy, self.0[l].y);
        Some(p.divide(dy, dx).unwrap().0)
    }
}

fn compare(p: &Pool, a: Word, b: Word) -> std::cmp::Ordering {
    if a == b {
        std::cmp::Ordering::Equal
    } else if p.less(a, b) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Greater
    }
}

fn constrain(p: &mut Pool, d: &mut Domain, zero_at: Word, cols: &mut Vec<Column>) {
    if cols.len() < 2 {
        return;
    }
    cols.sort_unstable_by(|a, b| compare(p, a.offset, b.offset));
    cols.dedup_by(|a, b| {
        if a.offset != b.offset {
            return false;
        }
        if let Some(lo) = a.low {
            if b.low.is_none_or(|n| p.less(n, lo)) {
                b.low = Some(lo);
            }
        }
        if let Some(hi) = a.high {
            if b.high.is_none_or(|n| p.less(hi, n)) {
                b.high = Some(hi);
            }
        }
        true
    });
    // L(v) ≤ (r-u)*(s-v), (r-u)*(s-w) ≤ H(w) and v<w imply
    // u-r ≤ floor((H(w)-L(v))/(w-v)). Reverse offsets for r-u.
    for reverse in [false, true] {
        let mut hull = Hull::default();
        if reverse {
            cols.reverse();
        }
        for col in cols.iter() {
            let x = if reverse {
                negate(p, col.offset)
            } else {
                col.offset
            };
            if let Some(y) = col.high {
                if let Some(k) = hull.slope(p, Point { x, y }) {
                    let mut n = zero_at;
                    if reverse {
                        p.add(&mut n, k);
                        d.upper(p, n);
                    } else {
                        p.sub(&mut n, k);
                        d.lower(p, n);
                    }
                }
            }
            if let Some(y) = col.low {
                hull.push(p, Point { x, y });
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Secants(Vec<((Id, Id, Word), Column)>);

impl Secants {
    // Reuse the signed keys from the scan for equivalent occurrences.
    // Each direction names the anchored root, its peer and its zero.
    pub(super) fn observe(
        &mut self,
        p: &mut Pool,
        [a, b]: [(Id, Word); 2],
        reflected: bool,
        out: &Domain,
    ) {
        let (mut low, mut high) = out.limits();
        if low.is_none() && high.is_none() {
            return;
        }
        if reflected {
            (low, high) = (high.map(|n| negate(p, n)), low.map(|n| negate(p, n)));
        }
        for ((root, anchor), (peer, offset)) in [(a, b), (b, a)] {
            self.0
                .push(((root, peer, anchor), Column { offset, low, high }));
            if a == b {
                break;
            }
        }
    }

    pub(super) fn apply(mut self, p: &mut Pool, roots: &mut Domains) -> Result<(), ()> {
        if !self.0.iter().any(|(_, c)| c.low.is_some())
            || !self.0.iter().any(|(_, c)| c.high.is_some())
        {
            return Ok(());
        }
        self.0.sort_unstable_by(|((r, s, u), _), ((a, b, v), _)| {
            (r, s).cmp(&(a, b)).then_with(|| compare(p, *u, *v))
        });
        let mut cols = vec![];
        for group in self.0.chunk_by(|a, b| a.0 == b.0) {
            if group.len() < 2 {
                continue;
            }
            let ((root, _, anchor), _) = group[0];
            cols.clear();
            cols.extend(group.iter().map(|&(_, c)| c));
            let d = roots.entry(root).or_default();
            constrain(p, d, anchor, &mut cols);
            if d.empty(p) {
                return Err(());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tangent_bounds_match_all_pairs() {
        let p = &mut Pool::new();
        let endpoints = [
            (None, None),
            (None, Some(-4)),
            (Some(-1), None),
            (Some(5), None),
            (Some(-2), Some(3)),
            (Some(-2), Some(-2)),
            (Some(1), Some(1)),
            (Some(4), Some(6)),
        ];
        let offsets = [-5i32, -2, 1, 6];
        for mut code in 0..endpoints.len().pow(4) {
            let mut cols = vec![];
            let mut lo = None;
            let mut hi = None;
            let mut points = vec![];
            let mut word = |v: i32| p.integer(&v.to_string());
            for x in offsets {
                let (l, h) = endpoints[code % endpoints.len()];
                code /= endpoints.len();
                // Supply lower and upper separately, including duplicates.
                for (low, high) in [(l, None), (None, h), (l, h)] {
                    cols.push(Column {
                        offset: word(x),
                        low: low.map(&mut word),
                        high: high.map(&mut word),
                    });
                }
                points.push((x, l, h));
                for &(y, a, b) in &points {
                    if y == x {
                        continue;
                    }
                    if let (Some(left), Some(right)) = (a, h) {
                        let n = 3 - (right - left).div_euclid(x - y);
                        lo = Some(lo.map_or(n, |m: i32| m.max(n)));
                    }
                    if let (Some(left), Some(right)) = (b, l) {
                        let n = 3 + (left - right).div_euclid(x - y);
                        hi = Some(hi.map_or(n, |m: i32| m.min(n)));
                    }
                }
            }
            let expected = (lo.map(&mut word), hi.map(&mut word));
            cols.reverse();
            let mut d = Domain::default();
            constrain(p, &mut d, Word::small(3), &mut cols);
            assert!(d.limits() == expected, "{points:?}");
        }
    }

    #[test]
    fn both_anchor_directions() {
        // Write x = r-u. With x*(s+5) = 24, x*(s-1) = 0 and
        // (x-2)*(s+5) = 12, subtraction fixes x = 4 and s = 1.
        let p = &mut Pool::new();
        let u = p.integer(&"9".repeat(90));
        let mut shifted = u;
        p.add(&mut shifted, Word::small(2));
        let mut expected = u;
        p.add(&mut expected, Word::small(4));
        let a = (0, u);
        let b = (1, p.integer("-5"));
        let neg = Domain::point(p.integer("-24"));
        for conflict in [false, true] {
            let mut facts = Secants::default();
            facts.observe(p, [b, a], true, &neg);
            facts.observe(p, [(0, shifted), b], false, &Domain::point(Word::small(12)));
            let mut low = Domain::default();
            low.lower(p, zero());
            let mut high = Domain::default();
            high.upper(p, zero());
            facts.observe(p, [a, (1, one())], false, &low);
            facts.observe(p, [(1, one()), a], false, &high);
            // Same numerical offset on another peer gives no bound.
            facts.observe(p, [a, (2, one())], false, &Domain::point(Word::small(8)));
            let mut roots = Domains::new();
            if conflict {
                roots.insert(0, Domain::point(u));
            }
            assert_eq!(facts.apply(p, &mut roots).is_err(), conflict);
            if !conflict {
                assert!(roots[&0].endpoints() == Some((expected, expected)));
                assert!(roots[&1].endpoints() == Some((one(), one())));
                assert!(!roots.contains_key(&2));
            }
        }
    }
}
