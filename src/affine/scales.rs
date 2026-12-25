//! On suspension only, transport exact equations across two-root
//! linear rows. The signed forest stays unchanged. No scaled edge
//! merges coordinates or gives a rank to a rational preimage.
use super::*;

struct Edge {
    slots: [Id; 2],
    scale: [Word; 2],
    constant: Word,
}

impl Edge {
    fn from_row(row: Row) -> Option<Self> {
        let [(x, a), (y, b)] = row.terms[..] else {
            return None;
        };
        if a.square != zero() || b.square != zero() {
            return None;
        }
        // Row::simplify already removed zero coefficients.
        Some(Self {
            slots: [x, y],
            scale: [a.linear, b.linear],
            constant: row.constant,
        })
    }
}

// denominator * value = slope * seed + offset, denominator > 0.
#[derive(Clone, Copy)]
struct Observation {
    slope: Word,
    offset: Word,
    denominator: Word,
}

fn product(p: &mut Pool, mut a: Word, b: Word) -> Word {
    if a == one() {
        return b;
    }
    if b != one() {
        p.mul(&mut a, b);
    }
    a
}

fn exact(p: &mut Pool, numerator: Word, denominator: Word) -> Option<Word> {
    if denominator == one() {
        return Some(numerator);
    }
    let (q, r) = p.divide(numerator, denominator)?;
    (r == zero()).then_some(q)
}

impl Observation {
    fn seed() -> Self {
        Self {
            slope: one(),
            offset: zero(),
            denominator: one(),
        }
    }

    // u*x+v*y+c = 0. Eliminate x and normalize the denominator sign.
    fn follow(self, p: &mut Pool, source: Id, edge: &Edge) -> (Id, Self, [Word; 2]) {
        let i = usize::from(edge.slots[0] != source);
        let mut u = edge.scale[i];
        let mut v = edge.scale[1 - i];
        let mut c = edge.constant;
        if p.negative(v) {
            v = negate(p, v);
        } else {
            u = negate(p, u);
            c = negate(p, c);
        }
        let mut offset = product(p, u, self.offset);
        let delta = product(p, c, self.denominator);
        p.add(&mut offset, delta);
        // Only the new factor can introduce a common divisor.
        // The row has a unit on one side after coalescing its
        // ports. Both cases are ScaledObservation.divisor_ok.
        let pair = if v == one() {
            [self.denominator, u]
        } else {
            [self.slope, v]
        };
        (
            edge.slots[1 - i],
            Self {
                slope: product(p, u, self.slope),
                offset,
                denominator: product(p, v, self.denominator),
            },
            pair,
        )
    }

    fn fits(self, p: &Pool, limit: usize) -> bool {
        [self.slope, self.offset, self.denominator]
            .iter()
            .all(|&n| Domain::fits(p, n, limit))
    }

    // A common divisor of slope and denominator must also divide
    // the offset for any integral row. Each Euclidean step costs fuel.
    fn bounded(
        mut self,
        p: &mut Pool,
        [mut d, mut b]: [Word; 2],
        limit: usize,
        left: &mut usize,
    ) -> Result<Option<Self>, ()> {
        while b != zero() && b != one() && d != one() {
            if *left == 0 {
                return Ok(None);
            }
            *left -= 1;
            let (_, r) = p.divide(d, b).unwrap();
            d = b;
            b = r;
        }
        if b == zero() && d != one() {
            if p.negative(d) {
                d = negate(p, d);
            }
            self.offset = exact(p, self.offset, d).ok_or(())?;
            self.slope = exact(p, self.slope, d).unwrap();
            self.denominator = exact(p, self.denominator, d).unwrap();
        }
        Ok(self.fits(p, limit).then_some(self))
    }

    // Parallel observations either agree for every seed, disagree for
    // every seed, or give exactly one integral candidate.
    fn meet(self, p: &mut Pool, other: Self) -> Result<Option<Word>, ()> {
        let mut a = product(p, self.slope, other.denominator);
        let b = product(p, other.slope, self.denominator);
        p.sub(&mut a, b);
        let mut c = product(p, other.offset, self.denominator);
        let d = product(p, self.offset, other.denominator);
        p.sub(&mut c, d);
        if a == zero() {
            return (c == zero()).then_some(None).ok_or(());
        }
        exact(p, c, a).map(Some).ok_or(())
    }

    fn value(self, p: &mut Pool, seed: Word) -> Option<Word> {
        let mut n = product(p, self.slope, seed);
        p.add(&mut n, self.offset);
        exact(p, n, self.denominator)
    }
}

impl Projection {
    pub(in crate::solver) fn scaled_assignments(
        &self,
        s: &State,
        p: &mut Pool,
        equations: &[Equation],
        limit: usize,
        left: &mut usize,
    ) -> Result<Vec<(Id, Word)>, ()> {
        *left = left.saturating_sub(equations.len());
        if *left == 0 {
            return Ok(vec![]);
        }
        let mut forced = Vec::new();
        let edges: Vec<_> = equations
            .iter()
            .filter_map(|e| Edge::from_row(self.definition(s, p, e)?))
            .collect();
        let mut readers = Incidence::index(&edges, |e| e.slots, |i| i);
        let mut seen = vec![false; edges.len()];
        let mut values = BTreeMap::new();
        let mut order = Vec::new();
        // Only a first visit installs an observation. A second route
        // to that root tests the seed, without scheduling another read.
        for edge in &edges {
            let seed = edge.slots[0];
            if !readers.contains_key(&seed) {
                continue;
            }
            values.clear();
            order.clear();
            order.push(seed);
            values.insert(seed, Observation::seed());
            let mut unique = None;
            let mut head = 0;
            while head < order.len() {
                let x = order[head];
                head += 1;
                let view = values[&x];
                let indices = readers.remove(&x).unwrap();
                *left = left.saturating_sub(1 + indices.len());
                if *left == 0 {
                    return Ok(vec![]);
                }
                for k in indices {
                    if seen[k] {
                        continue;
                    }
                    seen[k] = true;
                    let (y, next, pair) = view.follow(p, x, &edges[k]);
                    if let Some(&prior) = values.get(&y) {
                        if let Some(t) = prior.meet(p, next)? {
                            if unique.replace(t).is_some_and(|old| old != t) {
                                return Err(());
                            }
                        }
                    } else if let Some(next) = next.bounded(p, pair, limit, left)? {
                        // An over-limit edge supplies no information.
                        // The target may still have another supplier.
                        values.insert(y, next);
                        order.push(y);
                    }
                }
            }
            let Some(t) = unique else { continue };
            // Recheck every quotient before publishing any equalities.
            // Letting just the seed wake the original gates can take
            // one pass over the entire component per equation.
            *left = left.saturating_sub(values.len());
            if *left == 0 {
                return Ok(vec![]);
            }
            for (&id, view) in &values {
                let value = view.value(p, t).ok_or(())?;
                if self.roots.get(&id).is_some_and(|d| !d.allows(p, value)) {
                    return Err(());
                }
                forced.push((id, value));
            }
        }
        Ok(forced)
    }
}
