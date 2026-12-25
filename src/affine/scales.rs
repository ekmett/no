//! On suspension only, transport exact equations across two-root
//! linear rows. The signed forest stays unchanged. No scaled edge
//! merges coordinates or gives a rank to a rational preimage.
use super::*;
use crate::solver::progression::{self, Line, Solutions};

type Observed = BTreeMap<Id, Observation>;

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
        pair: [Word; 2],
        limit: usize,
        left: &mut usize,
    ) -> Result<Option<Self>, ()> {
        let Some((mut d, ())) = progression::reduce(p, pair, [(), ()], left, |_, _, _, _| Some(()))
        else {
            return Ok(None);
        };
        if d != one() {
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

    // d*x = a*(stride*k + origin) + b. The seed progression
    // includes every divisibility guard, so both quotients are exact.
    fn project(self, p: &mut Pool, seed: Line, limit: usize) -> Option<Line> {
        let slope = product(p, self.slope, seed.step);
        let line = Line {
            origin: self.value(p, seed.origin)?,
            step: exact(p, slope, self.denominator)?,
        };
        fits(line, p, limit).then_some(line)
    }

    fn value(self, p: &mut Pool, seed: Word) -> Option<Word> {
        let n = affine(p, self.slope, self.offset, seed);
        exact(p, n, self.denominator)
    }
}

fn affine(p: &mut Pool, a: Word, b: Word, x: Word) -> Word {
    let mut value = product(p, a, x);
    p.add(&mut value, b);
    value
}

fn fits(line: Line, p: &Pool, limit: usize) -> bool {
    Domain::fits(p, line.step, limit) && Domain::fits(p, line.origin, limit)
}

impl Projection {
    // No cycle fixed the seed. Intersect the integer preimages of the
    // retained observations, including those at interior vertices.
    fn constrain(
        &self,
        p: &mut Pool,
        values: &Observed,
        limit: usize,
        work: &mut usize,
    ) -> Result<Option<Word>, ()> {
        let Some(rest) = work.checked_sub(2 * values.len()) else {
            return Ok(None);
        };
        *work = rest;
        let mut seed = Line {
            step: one(),
            origin: zero(),
        };
        // All legal seeds are seed(k). A successful solve gives the
        // *old parameter* k = next(j) satisfying the additional guard.
        for &f in values.values() {
            if f.denominator == one() {
                continue;
            }
            let a = product(p, f.slope, seed.step);
            let b = affine(p, f.slope, f.offset, seed.origin);
            let Some(solved) = progression::solve(p, [a, b, f.denominator, zero()], limit, work)
            else {
                return Ok(None);
            };
            let Solutions::Family([next, _]) = solved else {
                return Err(());
            };
            seed = Line {
                origin: affine(p, seed.step, seed.origin, next.origin),
                step: product(p, seed.step, next.step),
            };
            if !fits(seed, p, limit) {
                return Ok(None);
            }
        }
        // Any observed coordinate with one surviving integer determines
        // the parameter uniquely. Allow for holes at every later readback.
        let mut point = None;
        for (id, &f) in values {
            let Some(d) = self.roots.get(id) else {
                continue;
            };
            let Some(rest) = work.checked_sub(d.extent().2) else {
                return Ok(None);
            };
            *work = rest;
            if point.is_some() || d.endpoints().is_none() {
                continue;
            }
            let Some(line) = f.project(p, seed, limit) else {
                return Ok(None);
            };
            if let Some(mut x) = d.unique_residue(p, line.origin, line.step)? {
                p.sub(&mut x, line.origin);
                let Some(k) = exact(p, x, line.step) else {
                    return Ok(None);
                };
                if !Domain::fits(p, k, limit) {
                    return Ok(None);
                }
                let t = affine(p, seed.step, seed.origin, k);
                if !Domain::fits(p, t, limit) {
                    return Ok(None);
                }
                point = Some(t);
            }
        }
        Ok(point)
    }

    fn read_all(
        &self,
        p: &mut Pool,
        t: Word,
        values: &Observed,
        left: &mut usize,
        forced: &mut Vec<(Id, Word)>,
        limit: Option<usize>,
    ) -> Result<(), ()> {
        *left = left.saturating_sub(values.len());
        if *left == 0 {
            return Ok(());
        }
        let old = forced.len();
        for (&id, view) in values {
            let value = view.value(p, t).ok_or(())?;
            if limit.is_some_and(|width| !Domain::fits(p, value, width)) {
                forced.truncate(old);
                return Ok(());
            }
            if self.roots.get(&id).is_some_and(|d| !d.allows(p, value)) {
                return Err(());
            }
            forced.push((id, value));
        }
        Ok(())
    }

    pub(in crate::solver) fn scaled_assignments(
        &self,
        s: &State,
        p: &mut Pool,
        equations: &[Equation],
        limit: usize,
        left: &mut usize,
        no_axes: bool,
    ) -> Result<Vec<(Id, Word)>, ()> {
        *left = left.saturating_sub(equations.len());
        if *left == 0 {
            return Ok(vec![]);
        }
        let mut forced = Vec::new();
        let mut pending = Vec::new();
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
            let mut guarded = false;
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
                        guarded |= next.denominator != one();
                        values.insert(y, next);
                        order.push(y);
                    }
                }
            }
            // Recheck every quotient before publishing any assignments.
            if let Some(t) = unique {
                self.read_all(p, t, &values, left, &mut forced, None)?;
            } else if no_axes && guarded && forced.is_empty() {
                pending.push(std::mem::take(&mut values));
            }
        }
        // Keep the original forced equations and every existing finite
        // decoder choice ahead of optional congruence work.
        if forced.is_empty() {
            for values in pending {
                // Two visits per stored view and the same allowance
                // again for Euclidean steps and explicit exclusions.
                let cap = left.saturating_sub(1).min(4 * values.len());
                let mark = p.mark();
                let mut work = cap;
                let found = self.constrain(p, &values, limit, &mut work);
                *left -= cap - work;
                let old = forced.len();
                if let Some(t) = found? {
                    self.read_all(p, t, &values, left, &mut forced, Some(limit))?;
                }
                if forced.len() == old {
                    p.rewind(mark);
                }
            }
        }
        Ok(forced)
    }
}

#[test]
fn translated_summands_need_joint_congruences() {
    use crate::scalar::Sort;

    let row = |op, ports| Equation {
        op,
        sort: Sort::Int,
        ports,
    };
    let extra_work = |shift, redundant| {
        let p = &mut Pool::new();
        let mut s = State::default();
        // Allocate z first so it seeds both observations. Coalescing
        // x and its alias gives z = 2*x + shift, while z = 4*y.
        let [z, x, y, alias] = std::array::from_fn(|_| s.push(Term::Free));
        let delta = s.push(Term::Num(Word::small(shift)));
        let four = s.push(Term::Num(Word::small(4)));
        let mut equations = vec![
            row(Op::Add, [x, delta, alias]),
            row(Op::Add, [x, alias, z]),
            row(Op::Mul, [four, y, z]),
        ];
        if redundant {
            let translated = s.push(Term::Free);
            let reflected = s.push(Term::Free);
            equations.push(row(Op::Add, [alias, four, translated]));
            equations.push(row(Op::Sub, [four, translated, reflected]));
        }
        let proj = Projection::collect(&s, p, &Domains::new(), &equations).unwrap();
        let mut measure = |budget, no_axes| {
            let mut left = budget;
            let result = proj.scaled_assignments(&s, p, &equations, 16, &mut left, no_axes);
            assert!(left > 0);
            match &result {
                Err(()) => assert_eq!(shift, 1),
                Ok(values) => assert!(values.is_empty()),
            }
            (budget - left, result.is_err())
        };
        // Subtract each graph's own traversal cost. Only z, x and y
        // survive as representatives. Neither case forces a seed.
        let (traversal, _) = measure(64, false);
        let cap = 4 * 3;
        // A cheaper contradiction may succeed even under tight fuel.
        for spare in 1..=cap {
            measure(traversal + spare, true);
        }
        let (spent, rejected) = measure(64, true);
        assert_eq!(rejected, shift == 1);
        assert!(spent <= traversal + cap);
        spent.saturating_sub(traversal)
    };
    for shift in [1, 2] {
        assert!(extra_work(shift, true) <= extra_work(shift, false));
    }
}
