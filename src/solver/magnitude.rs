//! Bound residual arithmetic without expanding it into coefficients.
//! All original gates remain active, including checks on fixed outputs.
use super::*;

pub(super) struct Caps {
    limit: usize,
    pub seed: Id,
    pub required: Option<Vec<Id>>,
    values: BTreeMap<Id, Domain>,
}

impl Caps {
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
        };
        caps.store(p, axis.root, seed)?;
        Some(caps)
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

    pub(super) fn assign(
        &mut self,
        s: &State,
        p: &mut Pool,
        eq: &Equation,
        target: Id,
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
        self.store(p, target, d)
    }

    pub(super) fn complete(
        &self,
        s: &State,
        p: &mut Pool,
        equations: &[Equation],
        left: &mut usize,
    ) -> bool {
        *left = left.saturating_sub(equations.len());
        if *left == 0 {
            return false;
        }
        if let Some(required) = &self.required {
            if required.iter().any(|id| !self.values.contains_key(id)) {
                return false;
            }
        }
        let mut active = 0;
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
            }
        }
        // Every new slot had a supplying equation, and a firing leaves
        // all three ports known. Thus equality means no extra equation
        // could write an intermediate first on an inconsistent branch.
        active == self.values.len() - 1
    }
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
