//! Keep a common expansion coordinate for a univariate producer graph.
//! The first public coordinate determines order, regardless of which
//! original wire became the representative of each affine class.
use super::*;

// A legal origin t must make both f(t) and f′(t) fit. The
// quadratic coefficient is invariant. The joint conditions are
// ordinary integer bands with at most one removed middle apiece.
struct Origins {
    width: usize,
    mask: Word,
    classes: BTreeMap<Id, (Word, Word)>,
}

impl Origins {
    fn new(s: &State, p: &mut Pool, projection: &affine::Projection, width: usize) -> Option<Self> {
        let mut classes = BTreeMap::new();
        for (id, t) in s.heap.iter().enumerate() {
            if !matches!(t, Term::Free) {
                continue;
            }
            let (r, v, _) = projection.coordinate(p, id);
            let z = v.inverse(p).eval(p, zero());
            let (lo, hi) = classes.entry(r).or_insert((z, z));
            if p.less(z, *lo) {
                *lo = z;
            }
            if p.less(*hi, z) {
                *hi = z;
            }
        }
        for &(lo, mut hi) in classes.values() {
            p.sub(&mut hi, lo);
            if !Domain::fits(p, hi, width) {
                return None;
            }
        }
        Some(Self {
            width,
            classes,
            mask: p.limb_mask(width),
        })
    }

    fn space(&self, p: &mut Pool) -> Restrictions {
        let mut space = Restrictions::default();
        let low = negate(p, self.mask);
        space.bounds.lower(p, low);
        space.bounds.upper(p, self.mask);
        space
    }

    fn restrict(&self, p: &mut Pool, id: Id, f: Coeff, space: &mut Restrictions) -> Option<()> {
        let [c, b, a] = f.0;
        if !Domain::fits(p, a, self.width) {
            return None;
        }
        // Each class member has magnitude |f(t) − z| for its own zero z.
        // The intervals around the two extreme zeros overlap. Their union
        // therefore suffices without privileging a union-find winner.
        let &(low, high) = self.classes.get(&id)?;
        let mut twice = a;
        p.add(&mut twice, a);
        for (bias, slope, square, mut lo, mut hi) in
            [(c, b, a, low, high), (b, twice, zero(), zero(), zero())]
        {
            p.sub(&mut lo, self.mask);
            p.sub(&mut lo, bias);
            p.add(&mut hi, self.mask);
            p.sub(&mut hi, bias);
            let mut range = Domain::default();
            range.lower(p, lo);
            range.upper(p, hi);
            space.holes.extend(
                space
                    .bounds
                    .restrict_polynomial(p, square, slope, range)
                    .ok()?,
            );
        }
        Some(())
    }

    // A zero of either affine operand often makes the first large
    // product vanish. Accept the shortcut only after checking its
    // effect on every producer with the same coefficient limit.
    fn common(
        &self,
        p: &mut Pool,
        known: &BTreeMap<Id, Form>,
        trial: Option<Word>,
    ) -> Option<Word> {
        if let Some(t) = trial {
            if known.iter().all(|(&id, &form)| {
                let f = form.raw(p);
                self.store(p, id, f, t).is_some()
            }) {
                return Some(t);
            }
        }
        let mut common = self.space(p);
        for (&id, &form) in known {
            let f = form.raw(p);
            self.restrict(p, id, f, &mut common)?;
        }
        common.origin(p)
    }

    fn store(&self, p: &mut Pool, id: Id, f: Coeff, origin: Word) -> Option<Form> {
        if !Domain::fits(p, origin, self.width) {
            return None;
        }
        let mut coefficients = f.shift(p, origin);
        let value = coefficients.0[0];
        let &(lo, hi) = self.classes.get(&id)?;
        let output = if Domain::fits(p, value, self.width) {
            zero()
        } else if p.negative(value) {
            lo
        } else {
            hi
        };
        p.sub(&mut coefficients.0[0], output);
        coefficients.fits(p, self.width).then_some(Form {
            coefficients,
            origin,
            output,
        })
    }
}

impl Restrictions {
    // Origin intervals may be arbitrarily wide. Find one surviving
    // integer without counting the ranks or enumerating the gaps.
    fn origin(self, p: &mut Pool) -> Option<Word> {
        RankedRuns::first_excluding(p, self.bounds.endpoints()?, self.holes.into_iter())
    }
}

// Read every wire by its original ID, composing the signed affine
// offset after looking up its root. Only a producer with both inputs
// available can determine a further root. Wake its listeners once.
pub(super) fn expressions(
    s: &State,
    p: &mut Pool,
    projection: &affine::Projection,
    facts: &Constraints,
    pivot: Id,
    left: &mut usize,
) -> Option<Vec<Option<Form>>> {
    let limit = Domain::limb_limit(
        p,
        s.heap
            .iter()
            .filter_map(|t| if let Term::Num(v) = t { Some(*v) } else { None }),
        facts.bounds.values(),
    );
    let (r, v, _) = projection.coordinate(p, pivot);
    let inv = v.inverse(p);
    let seed = Form::direct(Coeff([zero(), one(), zero()])).view(p, inv);
    if !Domain::fits(p, seed.output, limit) {
        return None;
    }
    let mut known = BTreeMap::from([(r, seed)]);
    let mut origins = None;
    let mut trial = None;
    let read = |p: &mut Pool, i, values: &BTreeMap<Id, Form>| match s.heap[i] {
        Term::Num(n) => Some(Form::direct(Coeff::constant(n))),
        Term::Free => {
            let (r, v, _) = projection.coordinate(p, i);
            Some(values.get(&r)?.view(p, v))
        }
        _ => None,
    };
    let mut pending = Incidence::new(
        &facts.equations,
        |e| e.ports,
        |id| projection.coordinate(p, id).0,
    );
    while let Some(e) = pending.pop() {
        *left = left.checked_sub(1)?;
        let [x, y, z] = e.ports;
        if !s.free(z) {
            continue;
        }
        let (root, v, _) = projection.coordinate(p, z);
        if known.contains_key(&root) {
            continue;
        }
        let (Some(a), Some(b)) = (read(p, x, &known), read(p, y, &known)) else {
            continue;
        };
        let inv = v.inverse(p);
        let (a, b) = (a.raw(p), b.raw(p));
        let f = Form::direct(a.apply(p, e.op, b)?).view(p, inv).raw(p);
        let result = if f.fits(p, limit) {
            Form::direct(f)
        } else {
            // Keep a bounded local representation until all common
            // origin constraints are known. No later step multiplies
            // an oversized coefficient retained by an earlier producer.
            if origins.is_none() {
                origins = Some(Origins::new(s, p, projection, limit)?);
                if e.op == Op::Mul {
                    trial = a.linear_zero(p).or_else(|| b.linear_zero(p));
                }
            }
            let policy = origins.as_ref()?;
            if let Some(form) = trial.and_then(|t| policy.store(p, root, f, t)) {
                form
            } else {
                trial = None;
                let mut local = policy.space(p);
                policy.restrict(p, root, f, &mut local)?;
                let center = local.origin(p)?;
                policy.store(p, root, f, center)?
            }
        };
        known.insert(root, result);
        pending.wake(root);
    }
    if let Some(policy) = origins {
        let center = policy.common(p, &known, trial)?;
        for (&id, form) in &mut known {
            let f = form.raw(p);
            *form = policy.store(p, id, f, center)?;
        }
    }
    Some((0..s.heap.len()).map(|i| read(p, i, &known)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn common_origin() {
        let p = &mut Pool::new();
        let width = 16;
        let m = p.limb_mask(width);
        let mut over = m;
        p.add(&mut over, one());
        assert!(Domain::fits(p, m, width) && !Domain::fits(p, over, width));
        let policy = Origins {
            width,
            mask: m,
            classes: BTreeMap::from([
                (0, (zero(), zero())),
                (1, (zero(), zero())),
                (2, (zero(), one())),
            ]),
        };
        // M*(x−1)² and M*(x+1)² each have exactly one admissible
        // center, but no common one. Check the derivative cap too.
        let minus = negate(p, one());
        let mut twice = m;
        p.add(&mut twice, m);
        let neg = negate(p, twice);
        let left = policy.store(p, 0, Coeff([m, twice, m]), minus).unwrap();
        let right = policy.store(p, 1, Coeff([m, neg, m]), one()).unwrap();
        let mut graph = BTreeMap::from([(0, left)]);
        assert!(policy.common(p, &graph, Some(one())) == Some(minus));
        graph.insert(1, right);
        assert!(policy.common(p, &graph, Some(minus)).is_none());
        // One translated output exactly rescues the constant term.
        let f = Coeff::constant(over);
        assert!(policy.store(p, 0, f, zero()).is_none());
        let saved = policy.store(p, 2, f, zero()).unwrap();
        assert!(saved.eval(p, m) == over);
        // A very wide domain with a central gap has a first
        // surviving integer even when the width has no usize rank.
        let mut space = policy.space(p);
        space.bounds.lower(p, minus);
        space.holes.extend([(zero(), one()), (minus, zero())]);
        assert!(space.origin(p) == Some(Word::small(2)));
    }
}
