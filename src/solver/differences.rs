//! Compare any two completions of the marked fields. Each additional
//! slot difference is a coefficient times the difference at one free
//! input. A second read with a different coefficient pins that input.
use super::*;

#[derive(Clone)]
struct Delta {
    root: Option<Id>,
    coefficient: Coeff,
    // The original slot when the missing input is set to zero.
    bias: Domain,
}

impl Delta {
    fn variable() -> Self {
        Self {
            root: None,
            coefficient: Coeff::constant(one()),
            bias: Domain::point(zero()),
        }
    }

    // Unknown values in the two completions agree at each marked
    // slot. A multiplier must also have a usable coefficient form.
    fn multiplier(
        s: &State,
        p: &mut Pool,
        projection: &affine::Projection,
        seeds: &Seeds,
        id: Id,
    ) -> Option<Self> {
        if let Term::Num(n) = s.heap[id] {
            return Some(Self {
                root: None,
                coefficient: Coeff::constant(n),
                bias: Domain::point(n),
            });
        }
        let (root, view, _) = projection.coordinate(p, id);
        let &(pivot, axis) = seeds.get(&root)?;
        let origin = pivot.inverse(p).eval(p, zero());
        let c = view.eval(p, origin);
        let slope = if view.reflected == pivot.reflected {
            one()
        } else {
            negate(p, one())
        };
        let coefficient = Coeff([c, slope, zero()]);
        let first = axis.runs.select(p, 0);
        let last = axis.runs.select(p, axis.runs.len() - 1);
        let mut lo = coefficient.eval(p, first);
        let mut hi = coefficient.eval(p, last);
        if p.less(hi, lo) {
            std::mem::swap(&mut lo, &mut hi);
        }
        let mut bias = Domain::default();
        bias.lower(p, lo);
        bias.upper(p, hi);
        Some(Self {
            root: Some(root),
            coefficient,
            bias,
        })
    }

    fn apply(self, p: &mut Pool, op: Op, other: Self, limit: usize) -> Option<Self> {
        if self.root.is_some() && other.root.is_some() && self.root != other.root {
            return None;
        }
        if !self.coefficient.fits(p, limit) || !other.coefficient.fits(p, limit) {
            return None;
        }
        let coefficient = self.coefficient.apply(p, op, other.coefficient)?;
        let bias = magnitude::image(p, op, &self.bias, &other.bias);
        if !magnitude::covers(p, &bias, limit) {
            return None;
        }
        if !coefficient.fits(p, limit) || coefficient.0[2] != zero() {
            return None;
        }
        let root = if coefficient.0[1] == zero() {
            None
        } else {
            self.root.or(other.root)
        };
        Some(Self {
            root,
            coefficient,
            bias,
        })
    }
}

impl singular::Probes {
    pub(super) fn shared(
        &mut self,
        s: &State,
        p: &mut Pool,
        projection: &affine::Projection,
        known: &[bool],
        seeds: &Seeds,
        left: &mut usize,
    ) -> Option<(Id, BTreeMap<Id, Domain>)> {
        *left = left.saturating_sub(s.heap.len() + self.rules.len());
        if *left == 0 {
            return None;
        }
        let mut outputs = vec![false; s.heap.len()];
        for rule in &self.rules {
            if let Relation::Define(e) = rule {
                outputs[e.ports[2]] = true;
            }
        }
        let mut free = (0..s.heap.len())
            .filter(|&id| !known[id] && !outputs[id] && matches!(s.heap[id], Term::Free));
        let input = free.next()?;
        if free.next().is_some() {
            return None;
        }
        let fixed = |id: Id| known[id] || matches!(s.heap[id], Term::Num(_));
        let mut supplied = BTreeMap::new();
        let mut attempted = HashSet::new();
        for (id, ready) in known.iter().enumerate() {
            if *ready {
                if let Some(k) = Delta::multiplier(s, p, projection, seeds, id) {
                    if !magnitude::covers(p, &k.bias, self.limit) {
                        return None;
                    }
                    supplied.insert(id, k);
                }
            }
        }
        let mut values = BTreeMap::new();
        values.insert(input, Delta::variable());
        let mut order = vec![input];
        let mut head = 0;
        while head < order.len() {
            let current = order[head];
            head += 1;
            for ix in 0..self.readers.get(&current)?.len() {
                *left = left.checked_sub(1)?;
                let Relation::Define(e) = self.rules[self.readers[&current][ix]] else {
                    continue;
                };
                let [x, y, _] = e.ports;
                let marked = |id: Id| {
                    if let Term::Num(n) = s.heap[id] {
                        Some(Delta {
                            root: None,
                            coefficient: Coeff::constant(n),
                            bias: Domain::point(n),
                        })
                    } else {
                        supplied.get(&id).cloned()
                    }
                };
                let read = |id: Id| {
                    if fixed(id) {
                        Some(Delta {
                            root: None,
                            coefficient: Coeff::constant(zero()),
                            bias: marked(id)?.bias,
                        })
                    } else {
                        values.get(&id).cloned()
                    }
                };
                let mut readings = e.ports.map(read);
                if e.op == Op::Mul {
                    // One factor must agree. Use its actual signed
                    // multiplier and the other factor's difference.
                    if fixed(x) {
                        readings[0] = marked(x);
                    } else if fixed(y) {
                        readings[1] = marked(y);
                    } else {
                        continue;
                    }
                }
                let Some((slot, a, op, b)) = singular::orient(e, readings) else {
                    continue;
                };
                let Some(next) = a.apply(p, op, b, self.limit) else {
                    continue;
                };
                let Some(prior) = read(slot) else {
                    if !fixed(slot) {
                        values.insert(slot, next);
                        order.push(slot);
                    }
                    continue;
                };
                let Some(delta) = next.apply(p, Op::Sub, prior, self.limit) else {
                    continue;
                };
                if delta.coefficient.0[1] == zero() {
                    if delta.coefficient.0[0] == zero() {
                        continue;
                    }
                } else if let Some(at) = delta.coefficient.linear_zero(p) {
                    let (_, axis) = seeds.get(&delta.root?)?;
                    if axis.runs.rank(p, at).is_some()
                        && (!attempted.insert((axis.root, at))
                            || !self.singular(s, p, axis.root, at, input, left))
                    {
                        continue;
                    }
                }
                // The difference of slopes is a nonzero integer on
                // every completion. Its quotient cannot exceed the
                // largest absolute difference of constant terms.
                let (lo, hi) = delta.bias.endpoints()?;
                let neg = negate(p, lo);
                let radius = if p.less(hi, neg) { neg } else { hi };
                let mut range = Domain::default();
                let low = negate(p, radius);
                range.lower(p, low);
                range.upper(p, radius);
                let mut ranges: BTreeMap<_, _> =
                    supplied.into_iter().map(|(i, v)| (i, v.bias)).collect();
                ranges.insert(input, range);
                return Some((input, ranges));
            }
        }
        None
    }
}
