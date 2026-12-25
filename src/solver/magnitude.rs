//! Bound residual arithmetic without expanding it into coefficients.
//! All original gates remain active, including checks on fixed outputs.
use super::*;

// A cold address repeats discovery. Bound the entire speculative
// replay before reading its first rank, even with a large step budget.
// Each trial pays for one seed read, all writes and all equations.
const REPLAY_LIMIT: usize = 16_384;

pub(super) struct Caps<'a> {
    limit: usize,
    seed: Id,
    pub required: Option<Vec<Id>>,
    values: BTreeMap<Id, Domain>,
    trial: Option<Vec<(Equation, Id)>>,
    certified: Option<&'a Sources>,
    needs_interior: bool,
}

impl<'a> Caps<'a> {
    pub(super) fn new(p: &mut Pool, axis: &Axis, limit: usize) -> Option<Self> {
        let mut seed = Domain::default();
        let lo = axis.runs.select(p, 0);
        let hi = axis.runs.select(p, axis.runs.len() - 1);
        seed.lower(p, lo);
        seed.upper(p, hi);
        let mut caps = Self {
            limit,
            seed: axis.root,
            required: None,
            values: BTreeMap::new(),
            trial: None,
            certified: None,
            needs_interior: false,
        };
        caps.store(p, axis.root, seed)?;
        Some(caps)
    }

    pub(super) fn record(&mut self, axis: &Axis, certified: Option<&'a Sources>) {
        self.certified = certified;
        if axis.runs.len() <= REPLAY_LIMIT {
            self.trial = Some(Vec::new());
        }
    }

    fn fits(&self, p: &Pool, d: &Domain) -> Option<()> {
        covers(p, d, self.limit).then_some(())
    }

    fn store(&mut self, p: &Pool, id: Id, d: Domain) -> Option<()> {
        self.fits(p, &d)?;
        self.values.insert(id, d);
        Some(())
    }

    fn read(&self, s: &State, id: Id) -> Option<Domain> {
        match s.heap[id] {
            Term::Num(v) => Some(Domain::point(v)),
            _ => self.values.get(&id).cloned(),
        }
    }

    fn forward(&self, s: &State, p: &mut Pool, eq: &Equation) -> Option<Domain> {
        let [x, y, _] = eq.ports;
        let a = self.read(s, x)?;
        let b = self.read(s, y)?;
        Some(image(p, eq.op, &a, &b))
    }

    fn assign(
        &mut self,
        s: &State,
        p: &mut Pool,
        eq: &Equation,
        target: Id,
        lower: Option<Word>,
    ) -> Option<()> {
        let [x, y, z] = eq.ports;
        let d = if target == z {
            self.forward(s, p, eq)?
        } else {
            let result = self.read(s, z)?;
            // A reverse product needs a certified nonzero divisor.
            // Repeated addition is the same inverse with divisor two.
            let mut peer = if x == y {
                Domain::point(Word::small(2))
            } else {
                self.read(s, if target == x { y } else { x })?
            };
            if eq.op == Op::Mul || x == y {
                peer.exclude(&[zero()]);
                let mut input = Domain::default();
                input.factor(p, &result, &peer).ok()?;
                if let Some(d) = lower {
                    self.needs_interior = true;
                    let (lo, hi) = result.endpoints()?;
                    let a = negate(p, lo);
                    let (radius, _) = p.divide(if p.less(hi, a) { a } else { hi }, d)?;
                    let low = negate(p, radius);
                    input.lower(p, low);
                    input.upper(p, radius);
                }
                // Rounding inward at a nonintegral quotient can cross
                // the endpoints. Only a magnitude bound is needed here.
                // Exact inversion in search still rejects that address.
                if input.empty(p) {
                    let (ceil, floor) = input.endpoints()?;
                    input = Domain::default();
                    input.lower(p, floor);
                    input.upper(p, ceil);
                }
                input
            } else if eq.op == Op::Add {
                let m = peer.negated_bounds(p);
                Domain::sum(p, &result, &m)
            } else if target == x {
                Domain::sum(p, &result, &peer)
            } else {
                let m = result.negated_bounds(p);
                Domain::sum(p, &peer, &m)
            }
        };
        self.store(p, target, d)?;
        if let Some(writes) = &mut self.trial {
            if writes.len() < REPLAY_LIMIT {
                writes.push((*eq, target));
            } else {
                self.trial = None;
            }
        }
        Some(())
    }

    fn audit<'b>(
        self,
        s: &State,
        axis: &'b Axis,
        p: &mut Pool,
        equations: &'b [Equation],
        left: &mut usize,
        trials: &mut Vec<Trial<'b>>,
    ) -> bool {
        *left = left.saturating_sub(equations.len());
        if axis.root != self.seed || *left == 0 {
            return false;
        }
        if let Some(required) = &self.required {
            if required.iter().any(|id| !self.values.contains_key(id)) {
                return false;
            }
        }
        // Read owners at the original ports, after transporting the
        // signed views. Centering never changes their pivot identity.
        let outside = |id: Id| {
            self.certified.as_ref().is_some_and(|src| {
                match src.cells[id].and_then(|cell| cell.local()).map(|p| p.0) {
                    Some(Owner::Fixed) => false,
                    Some(Owner::Axis(i)) => src.pivots[i] != self.seed,
                    None => true,
                }
            })
        };
        let mut active = 0;
        let mut exterior = 0;
        let mut boundary = None;
        for eq in equations {
            // An exterior row is still suspended until the common port
            // is bound. Once numeric, that port cannot be overwritten.
            if self.required.is_some()
                && eq
                    .ports
                    .iter()
                    .any(|i| s.free(*i) && !self.values.contains_key(i))
            {
                let [x, y, z] = eq.ports;
                let fixed = |id| matches!(s.heap[id], Term::Num(_));
                let zero_at = |id| matches!(s.heap[id],Term::Num(v) if v==zero());
                if eq.ports.iter().filter(|&&id| fixed(id)).count() >= 2
                    || eq.op == Op::Mul && (zero_at(x) || zero_at(y))
                    || eq.op == Op::Add && x == y && fixed(z)
                {
                    return false;
                }
                for id in eq.ports {
                    if self.values.contains_key(&id)
                        && boundary.replace(id).is_some_and(|old| old != id)
                    {
                        return false;
                    }
                }
                continue;
            }
            // A pre-bound output does not cap the actual computation.
            if self
                .forward(s, p, eq)
                .and_then(|d| self.fits(p, &d))
                .is_none()
            {
                return false;
            }
            if eq.ports.iter().any(|&i| i != self.seed && s.free(i)) {
                active += 1;
                exterior += usize::from(eq.ports.into_iter().any(outside));
            }
        }
        // Every new slot had a supplying equation, and a firing leaves
        // all three ports known. Thus equality means no extra equation
        // could write an intermediate first on an inconsistent branch.
        // The same argument applies outside an already checked
        // polynomial component. If every exterior equation owns an
        // exterior destination, none can write into that component.
        if !self.needs_interior && active == self.values.len() - 1
            || self.certified.is_some()
                && !outside(self.seed)
                && exterior == self.values.keys().filter(|&&id| outside(id)).count()
        {
            return true;
        }
        let Some(writes) = self.trial else {
            return false;
        };
        trials.push(Trial {
            axis,
            equations,
            writes,
            limit: self.limit,
        });
        true
    }
}

// Physical slots, including all private temporaries, belong to the
// same seed as the operands that supply them. Only literals may be
// shared by definitions. A comparison can still read across owners.
pub(super) enum Schedule<'a> {
    One(Caps<'a>),
    Separate {
        owner: Vec<Option<usize>>,
        parts: Vec<Caps<'a>>,
    },
}

fn owner(s: &State, ids: &[Option<usize>], e: &Equation, fresh: Option<Id>) -> Option<usize> {
    let mut found = None;
    for id in e.ports {
        if fresh == Some(id) || matches!(s.heap[id], Term::Num(_)) {
            continue;
        }
        let next = ids[id]?;
        if found.replace(next).is_some_and(|old| old != next) {
            return None;
        }
    }
    found
}

impl<'a> Schedule<'a> {
    pub(super) fn grouped(
        s: &State,
        p: &mut Pool,
        axes: &[Axis],
        limit: usize,
        certified: Option<&'a Sources>,
    ) -> Option<Self> {
        let mut owner = vec![None; s.heap.len()];
        let mut parts = Vec::with_capacity(axes.len());
        for axis in axes {
            if owner[axis.root].replace(parts.len()).is_some() {
                return None;
            }
            let mut part = Caps::new(p, axis, limit)?;
            part.record(axis, certified);
            parts.push(part);
        }
        Some(Self::Separate { owner, parts })
    }

    pub(super) fn divisor(&self, id: Id) -> Option<(usize, Form)> {
        let (i, part) = match self {
            Self::One(caps) => (0, caps),
            Self::Separate { owner, parts } => {
                let i = owner[id]?;
                (i, &parts[i])
            }
        };
        if id == part.seed {
            return None;
        }
        let src = part.certified?;
        let (Owner::Axis(k), form) = src.cells[id]?.local()? else {
            return None;
        };
        (src.pivots[k] == part.seed).then_some((i, form))
    }

    pub(super) fn local(&self) -> bool {
        matches!(self, Self::One(caps) if caps.required.is_some())
    }

    pub(super) fn assign(
        &mut self,
        s: &State,
        p: &mut Pool,
        e: &Equation,
        target: Id,
        lower: Option<Word>,
    ) -> Option<()> {
        let part = match self {
            Self::One(caps) => caps,
            Self::Separate { owner: ids, parts } => {
                let i = owner(s, ids, e, Some(target))?;
                if ids[target].replace(i).is_some() {
                    return None;
                }
                &mut parts[i]
            }
        };
        part.assign(s, p, e, target, lower)
    }

    pub(super) fn complete(
        self,
        s: &State,
        axes: &[Axis],
        p: &mut Pool,
        equations: &[Equation],
        left: &mut usize,
    ) -> bool {
        let mut trials = Vec::new();
        let mut groups;
        let valid = match self {
            Self::One(caps) => {
                matches!(axes, [axis] if caps.audit(s, axis, p, equations, left, &mut trials))
            }
            Self::Separate { owner: ids, parts } => {
                *left = left.saturating_sub(equations.len());
                if parts.len() != axes.len() || *left == 0 {
                    return false;
                }
                groups = vec![Vec::new(); parts.len()];
                // Inspect all original equations again. Even a pre-bound
                // destination must agree with both mutable input owners.
                for e in equations {
                    let Some(i) = owner(s, &ids, e, None) else {
                        return false;
                    };
                    groups[i].push(*e);
                }
                parts
                    .into_iter()
                    .zip(axes)
                    .zip(&groups)
                    .all(|((part, axis), eqs)| part.audit(s, axis, p, eqs, left, &mut trials))
            }
        };
        valid && compatible(s, p, trials, left)
    }
}

struct Trial<'a> {
    axis: &'a Axis,
    equations: &'a [Equation],
    writes: Vec<(Equation, Id)>,
    limit: usize,
}

// A complete assignment satisfying every defining equation forces
// any competing arithmetic prefix to agree, including inversions.
// Price only the components that need point checks. The cost is a
// sum over their individual ranks, independent of their product.
fn compatible(s: &State, p: &mut Pool, trials: Vec<Trial<'_>>, left: &mut usize) -> bool {
    let price = |t: &Trial<'_>| 1 + t.writes.len() + t.equations.len();
    let cost = trials.iter().fold(0usize, |n, t| {
        n.saturating_add(t.axis.runs.len().saturating_mul(price(t)))
    });
    if cost > REPLAY_LIMIT {
        return false;
    }
    let mut row = BTreeMap::new();
    trials.iter().all(|t| {
        (0..t.axis.runs.len()).all(|rank| {
            *left = left.saturating_sub(price(t));
            if *left == 0 {
                return false;
            }
            let mark = p.mark();
            row.insert(t.axis.root, t.axis.runs.select(p, rank));
            let ok = replay(s, p, &mut row, t.limit, &t.writes, t.equations).is_some();
            row.clear();
            p.rewind(mark);
            ok
        })
    })
}

// Replay the recorded transfers in order. A nonintegral inverse
// declines this certificate, leaving the original branch untouched.
fn replay(
    s: &State,
    p: &mut Pool,
    row: &mut BTreeMap<Id, Word>,
    limit: usize,
    writes: &[(Equation, Id)],
    equations: &[Equation],
) -> Option<()> {
    let read = |row: &BTreeMap<Id, Word>, i: Id| match s.heap[i] {
        Term::Num(n) => Some(n),
        _ => row.get(&i).copied(),
    };
    for &(e, target) in writes {
        let inputs = e.ports.map(|i| read(row, i));
        let value = if let Some((id, a, op, b)) = singular::orient(e, inputs) {
            (id == target).then_some(())?;
            op.eval(p, a, b)
        } else {
            let (divisor, result) = match (e.op, inputs) {
                (Op::Add, [None, None, Some(z)]) if e.ports[0] == e.ports[1] => (Word::small(2), z),
                (Op::Mul, [Some(n), None, Some(z)] | [None, Some(n), Some(z)]) => (n, z),
                _ => return None,
            };
            let (q, r) = p.divide(result, divisor)?;
            (r == zero()).then_some(())?;
            q
        };
        if !Domain::fits(p, value, limit) || row.insert(target, value).is_some() {
            return None;
        }
    }
    for e in equations {
        let [x, y, z] = e.ports.map(|i| read(row, i));
        if e.op.eval(p, x?, y?) != z? {
            return None;
        }
    }
    Some(())
}

// The same signed interval image bounds an original computation and
// the part of an affine expression independent of a missing input.
pub(super) fn image(p: &mut Pool, op: Op, a: &Domain, b: &Domain) -> Domain {
    match op {
        Op::Add => Domain::sum(p, a, b),
        Op::Sub => {
            let m = b.negated_bounds(p);
            Domain::sum(p, a, &m)
        }
        Op::Mul => Domain::product(p, a, b, None),
    }
}

pub(super) fn covers(p: &Pool, d: &Domain, limit: usize) -> bool {
    d.endpoints().is_some_and(|(lo, hi)| {
        !p.less(hi, lo) && Domain::fits(p, lo, limit) && Domain::fits(p, hi, limit)
    })
}

// Supply a reader only after every original writer has contributed.
// Joining the intervals covers whichever result a failed branch writes
// first. A cyclic or incomplete schedule yields no permission to split.
pub(super) fn envelope(
    s: &State,
    p: &mut Pool,
    equations: &[Equation],
    mut values: BTreeMap<Id, Domain>,
    limit: usize,
    left: &mut usize,
) -> bool {
    *left = left.saturating_sub(equations.len());
    if *left == 0 || values.values().any(|d| !covers(p, d, limit)) {
        return false;
    }
    let mut waiting = vec![0usize; s.heap.len()];
    for e in equations {
        waiting[e.ports[2]] += 1;
    }
    let mut queue = Incidence::new(equations, |e| [e.ports[0], e.ports[1]], |i| i);
    while let Some(e) = queue.pop() {
        *left = left.saturating_sub(1);
        if *left == 0 {
            return false;
        }
        let [x, y, z] = e.ports;
        if waiting[x] != 0 || waiting[y] != 0 {
            continue;
        }
        let input = |id: Id| {
            if let Term::Num(n) = s.heap[id] {
                Some(Domain::point(n))
            } else {
                values.get(&id).cloned()
            }
        };
        let (Some(a), Some(b)) = (input(x), input(y)) else {
            return false;
        };
        let mut d = image(p, e.op, &a, &b);
        if !covers(p, &d, limit) {
            return false;
        }
        if s.free(z) {
            if let Some(old) = values.get(&z) {
                let (lo, hi) = d.endpoints().unwrap();
                let (a, b) = old.endpoints().unwrap();
                d = Domain::default();
                d.lower(p, if p.less(a, lo) { a } else { lo });
                d.upper(p, if p.less(hi, b) { b } else { hi });
            }
            values.insert(z, d);
        }
        waiting[z] -= 1;
        if waiting[z] == 0 {
            queue.wake(z);
        }
    }
    waiting.iter().all(|n| *n == 0)
        && s.heap
            .iter()
            .enumerate()
            .all(|(i, t)| !matches!(t, Term::Free) || values.contains_key(&i))
}
