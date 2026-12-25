//! Compare any two completions of the marked fields. Each additional
//! slot difference is a coefficient times the difference at one free
//! input. A second read with a different coefficient pins that input.
use super::*;
use std::collections::HashMap;

#[derive(Clone)]
struct Delta {
    root: Option<Id>,
    coefficient: Coeff,
    // The original slot when the missing input is set to zero.
    bias: Domain,
}

impl Delta {
    fn variable(origin: Word) -> Self {
        Self {
            root: None,
            coefficient: Coeff::constant(one()),
            bias: Domain::point(origin),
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

    // Recover a producer already expressed in one of the actual
    // pivot slots. The position in the remaining finite axes can
    // differ from its position in the original ownership table.
    fn producer(
        p: &mut Pool,
        projection: &affine::Projection,
        seeds: &Seeds,
        src: &Sources,
        id: Id,
        limit: usize,
    ) -> Option<Self> {
        let (owner, form) = src.cells[id]?.local()?;
        let Owner::Axis(i) = owner else {
            return None;
        };
        let pivot = src.pivots[i];
        let root = projection.coordinate(p, pivot).0;
        let (_, axis) = seeds.get(&root)?;
        if axis.root != pivot {
            return None;
        }
        let coefficient = form.raw(p);
        if !coefficient.fits(p, limit) {
            return None;
        }
        let mut span = Domain::default();
        let lo = axis.runs.select(p, 0);
        let hi = axis.runs.select(p, axis.runs.len() - 1);
        span.lower(p, lo);
        span.upper(p, hi);
        let [c, b, a] = coefficient.0;
        let image = span.polynomial(p, a, b);
        let mut bias = Domain::sum(p, &image, &Domain::point(c));
        // Expanding a translated square at zero may lose the
        // cancellation between its large terms. Intersect with the
        // same image on [0, hi-lo], without visiting individual ranks.
        if a != zero() && lo != zero() {
            let shifted = coefficient.shift(p, lo);
            let mut width = hi;
            p.sub(&mut width, lo);
            if shifted.fits(p, limit) && Domain::fits(p, width, limit) {
                let mut translated = Domain::default();
                translated.lower(p, zero());
                translated.upper(p, width);
                let [offset, linear, square] = shifted.0;
                let terms = translated.polynomial(p, square, linear);
                let bound = Domain::sum(p, &terms, &Domain::point(offset));
                if let Some((l, h)) = bound.endpoints() {
                    bias.lower(p, l);
                    bias.upper(p, h);
                }
            }
        }
        magnitude::covers(p, &bias, limit).then_some(Self {
            root: (a != zero() || b != zero()).then_some(root),
            coefficient,
            bias,
        })
    }

    fn separate(&self, other: &Self) -> bool {
        self.root.is_some() && other.root.is_some() && self.root != other.root
    }

    fn apply(self, p: &mut Pool, op: Op, other: Self, limit: usize) -> Option<Self> {
        if self.separate(&other) {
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
        if !coefficient.fits(p, limit) {
            return None;
        }
        let root = if coefficient.0[1] == zero() && coefficient.0[2] == zero() {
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

type Identifications = HashMap<(Id, Id, [progression::Line; 2]), bool>;
struct Pair<'a> {
    input: Id,
    r: &'a Axis,
    t: &'a Axis,
    next: Delta,
    prior: Delta,
}
impl Pair<'_> {
    fn screen(
        self,
        probes: &mut singular::Probes<'_>,
        s: &State,
        p: &mut Pool,
        cache: &mut Identifications,
        left: &mut usize,
    ) -> Option<Domain> {
        let bias = magnitude::image(p, Op::Sub, &self.next.bias, &self.prior.bias);
        if !magnitude::covers(p, &bias, probes.limit) {
            return None;
        }
        // Equal slopes would also require equal constant terms.
        if !bias.allows(p, zero()) {
            return Some(bias);
        }
        let [b, a, q] = self.next.coefficient.0;
        let [d, c, h] = self.prior.coefficient.0;
        if q != zero() || h != zero() {
            return None;
        }
        let progression::Solutions::Family(lines) =
            progression::solve(p, [a, b, c, d], probes.limit, left)?
        else {
            return Some(bias);
        };
        let key = (self.r.root, self.t.root, lines);
        let accepted = cache.entry(key).or_insert_with(|| {
            let mark = p.mark();
            let common = progression::overlap(p, &self.r.runs, &self.t.runs, lines, left);
            let answer = match common {
                Some(progression::Intersection::Empty) => true,
                Some(progression::Intersection::At(k)) => {
                    let chosen = if a == c || a == negate(p, c) {
                        Some(lines)
                    } else {
                        progression::centered(p, lines, k, probes.limit)
                    };
                    chosen.is_some_and(|maps| {
                        probes.paired(s, p, [self.r.root, self.t.root, self.input], maps, left)
                    })
                }
                None => false,
            };
            p.rewind(mark);
            answer
        });
        (*accepted).then_some(bias)
    }
}

pub(super) struct Inputs<'a> {
    pub state: &'a State,
    pub projection: &'a affine::Projection,
    pub equations: &'a [Equation],
    pub known: &'a [bool],
    pub seeds: &'a Seeds<'a>,
}

impl Inputs<'_> {
    // A shifted caller may contribute a large constant to both sides
    // of a product. Retry at their common affine zero, if there is one.
    fn origin(&self, p: &mut Pool, input: Id, limit: usize, left: &mut usize) -> Option<Word> {
        *left = left.saturating_sub(self.equations.len());
        if *left == 0 {
            return None;
        }
        let (root, pivot, _) = self.projection.coordinate(p, input);
        let mut trial = None;
        for eq in self.equations {
            if eq.op != Op::Mul {
                continue;
            }
            for &id in &eq.ports[..2] {
                if !self.state.free(id) || self.known[id] {
                    continue;
                }
                let (r, v, _) = self.projection.coordinate(p, id);
                if r != root {
                    continue;
                }
                let zero_at = v.inverse(p).eval(p, zero());
                let x = pivot.eval(p, zero_at);
                if x == zero()
                    || !Domain::fits(p, x, limit)
                    || trial.replace(x).is_some_and(|prior| prior != x)
                {
                    return None;
                }
            }
        }
        trial
    }
}

impl singular::Probes<'_> {
    pub(super) fn shared(
        &mut self,
        p: &mut Pool,
        inputs: Inputs<'_>,
        left: &mut usize,
    ) -> Option<Id> {
        let mark = p.mark();
        let (id, ranges) = self.observe(p, &inputs, zero(), left)?;
        if magnitude::envelope(inputs.state, p, inputs.equations, ranges, self.limit, left) {
            return Some(id);
        }
        p.rewind(mark);
        let center = inputs.origin(p, id, self.limit, left)?;
        let (original, ranges) = self.observe(p, &inputs, center, left)?;
        (original == id
            && magnitude::envelope(inputs.state, p, inputs.equations, ranges, self.limit, left))
        .then_some(id)
    }

    fn observe(
        &mut self,
        p: &mut Pool,
        inputs: &Inputs<'_>,
        center: Word,
        left: &mut usize,
    ) -> Option<(Id, BTreeMap<Id, Domain>)> {
        let Inputs {
            state: s,
            projection,
            known,
            seeds,
            ..
        } = *inputs;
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
        let mut derived = BTreeMap::new();
        let mut attempted = HashMap::new();
        for (id, ready) in known.iter().enumerate() {
            if *ready {
                if let Some(k) = Delta::multiplier(s, p, projection, seeds, id) {
                    if !magnitude::covers(p, &k.bias, self.limit) {
                        return None;
                    }
                    supplied.insert(id, k);
                } else if let Some(k) =
                    Delta::producer(p, projection, seeds, self.sources, id, self.limit)
                {
                    derived.insert(id, k);
                }
            }
        }
        let mut values = BTreeMap::new();
        values.insert(input, Delta::variable(center));
        let mut order = vec![input];
        let mut head = 0;
        let mut pairs = Vec::new();
        let mut seen = HashSet::new();
        let mut winner = None;
        'walk: while head < order.len() {
            let current = order[head];
            head += 1;
            for ix in 0..self.readers.get(&current)?.len() {
                *left = left.checked_sub(1)?;
                let index = self.readers[&current][ix];
                let Relation::Define(e) = self.rules[index] else {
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
                        supplied.get(&id).or_else(|| derived.get(&id)).cloned()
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
                // In an additive row with all three terms available,
                // put contributions from a common pivot on the same side.
                if e.op != Op::Mul {
                    if let [Some(a), Some(b), Some(c)] = &readings {
                        if a.separate(b) {
                            if !a.separate(c) {
                                readings[1] = None;
                            } else if !b.separate(c) {
                                readings[0] = None;
                            }
                        }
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
                if next.separate(&prior) {
                    if seen.insert(index) {
                        pairs.push(Pair {
                            r: seeds.get(&next.root?)?.1,
                            t: seeds.get(&prior.root?)?.1,
                            input,
                            next,
                            prior,
                        });
                    }
                    continue;
                }
                let Some(delta) = next.apply(p, Op::Sub, prior, self.limit) else {
                    continue;
                };
                let [c, b, a] = delta.coefficient.0;
                if a == zero() && b == zero() {
                    if c == zero() {
                        continue;
                    }
                } else {
                    let (_, axis) = seeds.get(&delta.root?)?;
                    let mut zeros = Restrictions::default();
                    if a == zero() {
                        if let Some(at) = delta.coefficient.linear_zero(p) {
                            zeros.holes.push((at, at));
                        }
                    } else if zeros.require(p, "!=", delta.coefficient).is_err() {
                        continue;
                    }
                    if zeros.holes.iter().any(|&(at, _)| {
                        axis.runs.rank(p, at).is_some()
                            && !*attempted
                                .entry((axis.root, at))
                                .or_insert_with(|| self.singular(s, p, axis.root, at, input, left))
                    }) {
                        continue;
                    }
                }
                winner = Some(delta.bias);
                break 'walk;
            }
        }
        // Preserve the one-pivot choices first. Only one candidate per
        // actual equation is retained, regardless of the number of ranks.
        if winner.is_none() {
            let mut cache = HashMap::new();
            for pair in pairs {
                *left = left.checked_sub(1)?;
                if let Some(bound) = pair.screen(self, s, p, &mut cache, left) {
                    winner = Some(bound);
                    break;
                }
            }
        }
        // The difference of slopes is a nonzero integer on
        // every completion. Its quotient cannot exceed the
        // largest absolute difference of constant terms.
        let (lo, hi) = winner?.endpoints()?;
        let neg = negate(p, lo);
        let radius = if p.less(hi, neg) { neg } else { hi };
        let mut range = Domain::default();
        let (mut lo, mut hi) = (center, center);
        p.sub(&mut lo, radius);
        p.add(&mut hi, radius);
        range.lower(p, lo);
        range.upper(p, hi);
        let mut ranges: BTreeMap<_, _> = supplied.into_iter().map(|(i, v)| (i, v.bias)).collect();
        ranges.insert(input, range);
        Some((input, ranges))
    }
}
