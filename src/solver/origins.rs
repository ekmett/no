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
    fn new(coordinates: &[Option<(Id, affine::View)>], p: &mut Pool, width: usize) -> Option<Self> {
        let mut classes = BTreeMap::new();
        for &(r, v) in coordinates.iter().flatten() {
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

// Every binding keeps the source of its variation, even after
// numerical cancellation. Only genuinely closed producers are fixed.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Owner {
    Fixed,
    Axis(usize),
}

impl Owner {
    fn join(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Fixed, x) | (x, Self::Fixed) => Some(x),
            (x, y) if x == y => Some(x),
            _ => None,
        }
    }
}

// A deferred result is determined by earlier bindings, but has no
// local quadratic form. An unbound input has no binding at all.
#[derive(Clone, Copy)]
pub(super) enum Binding {
    Local(Owner, Form),
    Deferred,
}

impl Binding {
    pub(super) fn local(self) -> Option<(Owner, Form)> {
        match self {
            Self::Local(owner, form) => Some((owner, form)),
            Self::Deferred => None,
        }
    }

    fn pair(self, other: Self) -> Option<(Owner, Form, Form)> {
        let (l, x) = self.local()?;
        let (r, y) = other.local()?;
        Some((l.join(r)?, x, y))
    }
}

// A candidate supplies a coordinate, never a replacement for the
// equation that produced it. Normalize the result before comparing
// candidates: two quadratic inputs may have an affine difference.
enum Proposal {
    Local(Owner, Coeff, Option<Word>),
    Higher(Owner),
    Deferred(bool),
}

impl Proposal {
    fn make(p: &mut Pool, limit: usize, op: Op, v: affine::View, l: Binding, r: Binding) -> Self {
        let Some((owner, a, b)) = l.pair(r) else {
            return Self::Deferred(l.local().is_some() && r.local().is_some());
        };
        let (a, b) = (a.raw(p), b.raw(p));
        let Some(value) = a.apply(p, op, b) else {
            return Self::Higher(owner);
        };
        let inv = v.inverse(p);
        let f = Form::direct(value).view(p, inv).raw(p);
        let trial = if op == Op::Mul && !f.fits(p, limit) {
            a.linear_zero(p).or_else(|| b.linear_zero(p))
        } else {
            None
        };
        Self::Local(owner, f, trial)
    }

    fn grade(&self) -> usize {
        match self {
            Self::Local(_, Coeff([_, b, a]), _) => {
                if *a != zero() {
                    2
                } else {
                    usize::from(*b != zero())
                }
            }
            _ => 3,
        }
    }
}

// Drain compulsory dependencies first. Keep only the lowest-degree
// ready writer of each disputed class, breaking ties in wake order.
// Each improvement enters a strictly earlier queue, so the first
// entry removed for a class always has its final ready proposal.
#[derive(Default)]
struct Ready {
    best: BTreeMap<Id, Proposal>,
    queues: [std::collections::VecDeque<Id>; 4],
}

impl Ready {
    fn offer(&mut self, id: Id, proposal: Proposal) -> bool {
        let grade = proposal.grade();
        if self.best.get(&id).is_some_and(|old| old.grade() <= grade) {
            return false;
        }
        self.best.insert(id, proposal);
        self.queues[grade].push_back(id);
        true
    }

    fn pop(&mut self) -> Option<(Id, Proposal)> {
        while let Some(id) = self.queues.iter_mut().find_map(|q| q.pop_front()) {
            if let Some(proposal) = self.best.remove(&id) {
                return Some((id, proposal));
            }
        }
        None
    }
}

pub(super) struct Components {
    pub pivots: Vec<Id>,
    // Trailing axes without a displayed pivot must have exactly one legal rank.
    pub private: usize,
    pub cells: Vec<Option<Binding>>,
    pub gates: Vec<Option<Owner>>,
    // Only ordinary discovery may leave coupled gates to search.
    // Higher degrees permit only refutation by other restrictions.
    pub refute_only: bool,
    pub residual: Option<usize>,
    pub mixed: bool,
}

// A source input may be linked to a later slot. Follow it on its
// first encounter only. A repeated link has no coordinate of its own.
fn original(s: &State, mut id: Id, seen: &mut [bool], left: &mut usize) -> Option<Id> {
    while let Term::Link(next) = s.heap[id] {
        if seen[id] {
            break;
        }
        *left = left.checked_sub(1)?;
        seen[id] = true;
        id = next;
    }
    Some(id)
}

// Once every ordinary input has fired, a closed dependency cycle
// may still need a starting coordinate. Traverse the remaining reads
// in original slot order. Process tree starts in reverse so that a
// cycle has a chance to fill earlier downstream temporaries first.
// This proposes coordinates only. Every defining equation remains a
// restriction, including those that produce a proposed coordinate.
fn stalled(
    s: &State,
    coordinates: &[Option<(Id, affine::View)>],
    cells: &[Option<Binding>],
    pending: &Incidence<'_, Equation>,
    left: &mut usize,
) -> Option<Vec<Id>> {
    let mut seen = vec![false; coordinates.len()];
    let mut starts = Vec::new();
    let mut todo = Vec::new();
    for slot in 0..coordinates.len() {
        let id = original(s, slot, &mut seen, left)?;
        let Some((root, _)) = coordinates[id] else {
            continue;
        };
        if cells[root].is_some() || seen[root] {
            continue;
        }
        let mut active = false;
        seen[root] = true;
        todo.push(root);
        while let Some(from) = todo.pop() {
            *left = left.checked_sub(1)?;
            let Some(edges) = pending.readers.get(&from) else {
                continue;
            };
            for &j in edges {
                *left = left.checked_sub(1)?;
                let [x, y, z] = pending.rules[j].ports;
                let target = coordinates[z]?.0;
                // A two-input operation can only start from this
                // class if its other input is known or the same class.
                if cells[target].is_some()
                    || [x, y].iter().any(|&input| {
                        coordinates[input].is_some_and(|(r, _)| r != from && cells[r].is_none())
                    })
                {
                    continue;
                }
                active = true;
                if !seen[target] {
                    seen[target] = true;
                    todo.push(target);
                }
            }
        }
        if active {
            starts.push(id);
        }
    }
    Some(starts)
}

// First run the closed producers. Each still unassigned public
// occurrence starts a new axis only after all previous wakes drain.
// A later output can share a digit with distant earlier arguments.
pub(super) fn expressions(
    s: &State,
    p: &mut Pool,
    projection: &affine::Projection,
    order: Order<'_>,
    gates: &[Relation],
    left: &mut usize,
) -> Option<Components> {
    let (equations, limit) = match order {
        Order::Public(_, facts) => (
            &facts.equations[..],
            Domain::limb_limit(
                p,
                s.heap
                    .iter()
                    .filter_map(|t| if let Term::Num(v) = t { Some(*v) } else { None }),
                facts.bounds.values(),
            ),
        ),
        Order::Discovery(equations, limit) | Order::Crossings(equations, limit) => {
            (equations, limit)
        }
    };
    // Cache addresses once. A literal keeps its own slot even if a
    // different literal has the same integer value.
    let mut cells = Vec::with_capacity(s.heap.len());
    let mut coordinates = Vec::with_capacity(s.heap.len());
    let mut open = 0usize;
    let mut refute_only = false;
    let mut residual = None;
    let mut mixed = false;
    for (id, t) in s.heap.iter().enumerate() {
        // Account for each public field before any early refutation.
        // Discovery already paid for the whole heap on entry.
        if matches!(order, Order::Public(..)) && matches!(t, Term::Free) {
            *left = left.checked_sub(1)?;
        }
        coordinates.push(matches!(t, Term::Free).then(|| {
            let (r, v, _) = projection.coordinate(p, id);
            open += usize::from(id == r);
            (r, v)
        }));
        cells.push(if let Term::Num(n) = t {
            Some(Binding::Local(
                Owner::Fixed,
                Form::direct(Coeff::constant(*n)),
            ))
        } else {
            None
        });
    }
    let root = |i: Id| coordinates[i].map_or(i, |(r, _)| r);
    let read = |p: &mut Pool, i: Id, cells: &[Option<Binding>]| {
        let cell = cells[root(i)]?;
        if let (Binding::Local(owner, form), Some((r, v))) = (cell, coordinates[i]) {
            if i != r {
                return Some(Binding::Local(owner, form.view(p, v)));
            }
        }
        Some(cell)
    };
    let mut origins = None;
    let mut trials: BTreeMap<Owner, Option<Word>> = BTreeMap::new();
    // A rule reading its own output class cannot establish a new
    // binding. It remains an obligation, as do closed destinations.
    let producers: Vec<_> = equations
        .iter()
        .copied()
        .filter(|e| {
            let [x, y, z] = e.ports;
            coordinates[z].is_some_and(|(r, _)| root(x) != r && root(y) != r)
        })
        .collect();
    let mut pending = Incidence::new(&producers, |e| [e.ports[0], e.ports[1]], root);
    let mut produced = vec![0u8; coordinates.len()];
    for e in &producers {
        let count = &mut produced[root(e.ports[2])];
        *count = count.saturating_add(1);
    }
    let mut pivots = Vec::new();
    // Public ordering starts at the first visible occurrence. Search
    // instead needs the original input addresses, including private
    // ones. A produced class normally follows its inputs.
    let live;
    let args = match order {
        Order::Public(args, _) => args,
        Order::Discovery(..) | Order::Crossings(..) => {
            live = coordinates
                .iter()
                .enumerate()
                .filter_map(|(id, slot)| {
                    let (r, _) = slot.as_ref()?;
                    (produced[*r] == 0).then_some(id)
                })
                .collect::<Vec<_>>();
            &live
        }
    };
    // A separate run after ordinary discovery stalls can give each
    // mixed output its own local restrictions. Use the first original
    // slot in its class for the actual pivot, even for a shifted output.
    let mut first = BTreeMap::new();
    if matches!(order, Order::Crossings(..)) {
        let mut seen = vec![false; coordinates.len()];
        for slot in 0..coordinates.len() {
            let id = original(s, slot, &mut seen, left)?;
            if let Some((r, _)) = coordinates[id] {
                first.entry(r).or_insert(id);
            }
        }
    }
    let mut seed = |p: &mut Pool, id: Id| {
        let (_, v) = coordinates[id]?;
        let inv = v.inverse(p);
        let form = Form::direct(Coeff([zero(), one(), zero()])).view(p, inv);
        if !Domain::fits(p, form.output, limit) {
            return None;
        }
        let k = pivots.len();
        pivots.push(id);
        Some(Binding::Local(Owner::Axis(k), form))
    };
    let mut ready = Ready::default();
    let mut cycles = None;
    let mut unseen = 0..coordinates.len();
    let mut private = 0;
    let mut seeds = args.iter().map(|&i| s.get(i)).filter(|&id| s.free(id));
    loop {
        loop {
            let (root, proposal) = if let Some(e) = pending.pop() {
                let [x, y, z] = e.ports;
                let (root, v) = coordinates[z]?;
                if cells[root].is_some() {
                    continue;
                }
                let mark = p.mark();
                let (Some(l), Some(r)) = (read(p, x, &cells), read(p, y, &cells)) else {
                    p.rewind(mark);
                    continue;
                };
                let proposal = Proposal::make(p, limit, e.op, v, l, r);
                if produced[root] > 1 {
                    if !ready.offer(root, proposal) {
                        p.rewind(mark);
                    }
                    continue;
                }
                (root, proposal)
            } else if let Some(pair) = ready.pop() {
                pair
            } else {
                break;
            };
            *left = left.checked_sub(1)?;
            open -= 1;
            pending.wake(root);
            let (owner, f, proposed) = match proposal {
                Proposal::Local(owner, f, proposed) => (owner, f, proposed),
                Proposal::Deferred(cross) => {
                    mixed |= cross;
                    cells[root] = Some(if let Some(&pivot) = first.get(&root) {
                        seed(p, pivot)?
                    } else {
                        Binding::Deferred
                    });
                    continue;
                }
                Proposal::Higher(owner) => {
                    if let Owner::Axis(i) = owner {
                        residual.get_or_insert(i);
                    }
                    refute_only = true;
                    cells[root] = Some(Binding::Deferred);
                    continue;
                }
            };
            let result = if f.fits(p, limit) {
                Form::direct(f)
            } else {
                if origins.is_none() {
                    origins = Some(Origins::new(&coordinates, p, limit)?);
                }
                let policy = origins.as_ref()?;
                let trial = trials.entry(owner).or_insert(proposed);
                if let Some(form) = trial.and_then(|t| policy.store(p, root, f, t)) {
                    form
                } else {
                    *trial = None;
                    let mut local = policy.space(p);
                    policy.restrict(p, root, f, &mut local)?;
                    let center = local.origin(p)?;
                    policy.store(p, root, f, center)?
                }
            };
            cells[root] = Some(Binding::Local(owner, result));
        }
        if open == 0 {
            break;
        }
        let pivot = if let Some(id) = seeds.find(|&id| cells[root(id)].is_none()) {
            id
        } else if matches!(order, Order::Public(..)) {
            // All visible slots are assigned. Start only unproduced
            // private sources, draining their wakes before proceeding.
            // Never use a hidden pivot to orient a public coordinate.
            let id = loop {
                let id = unseen.next()?;
                *left = left.checked_sub(1)?;
                if coordinates[id].is_some_and(|(r, _)| produced[r] == 0 && cells[r].is_none()) {
                    break id;
                }
            };
            private += 1;
            id
        } else {
            if cycles.is_none() {
                cycles = Some(stalled(s, &coordinates, &cells, &pending, left)?);
            }
            let id = cycles.as_mut()?.pop()?;
            if cells[root(id)].is_some() {
                continue;
            }
            id
        };
        let r = root(pivot);
        cells[r] = Some(seed(p, pivot)?);
        open -= 1;
        pending.wake(r);
    }

    // Revisit the original ports, including pre-bound outputs,
    // before any centering. Check every occurrence, even after a
    // cross-axis read. An unresolved port must still reject discovery.
    let mut owners = Vec::with_capacity(gates.len());
    for g in gates {
        let mut owner = Some(Owner::Fixed);
        for &port in g.ports() {
            let cell = cells[root(s.get(port))]?;
            owner = owner.and_then(|o| o.join(cell.local()?.0));
        }
        if owner.is_none() && matches!(order, Order::Public(..)) {
            refute_only = true;
        }
        owners.push(owner);
    }

    if let Some(policy) = origins {
        // Group the affected roots once. An unrelated large shift
        // must never constrain the origin of another axis.
        let mut parts = BTreeMap::new();
        for (id, slot) in cells.iter().enumerate() {
            let Some(Binding::Local(owner, form)) = *slot else {
                continue;
            };
            if coordinates[id].is_some() && trials.contains_key(&owner) {
                parts
                    .entry(owner)
                    .or_insert_with(BTreeMap::new)
                    .insert(id, form);
            }
        }
        for (owner, part) in parts {
            let center = policy.common(p, &part, trials[&owner])?;
            for (id, form) in part {
                let f = form.raw(p);
                cells[id] = Some(Binding::Local(owner, policy.store(p, id, f, center)?));
            }
        }
    }
    for (id, slot) in coordinates.iter().enumerate() {
        if slot.is_some() {
            cells[id] = Some(read(p, id, &cells)?);
        }
    }
    Some(Components {
        pivots,
        private,
        cells,
        gates: owners,
        refute_only,
        residual,
        mixed,
    })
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
        // Even a slope of one can require an origin. Converting
        // this view back to an uncentered offset would exceed M.
        let shifted = policy
            .store(p, 2, Coeff([over, one(), zero()]), minus)
            .unwrap();
        assert!(matches!(shifted.mapping(p), Mapping::Polynomial(_)));
        assert!(shifted.eval(p, zero()) == over);
        // A very wide domain with a central gap has a first
        // surviving integer even when the width has no usize rank.
        let mut space = policy.space(p);
        space.bounds.lower(p, minus);
        space.holes.extend([(zero(), one()), (minus, zero())]);
        assert!(space.origin(p) == Some(Word::small(2)));
    }
}
