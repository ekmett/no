//! Each varying component has a visible pivot. A private pivot must
//! be forced to one legal rank. The same producer sweep derives the
//! wires before original definitions and guards restrict each pivot.
use super::*;
use crate::scalar::Relation;
use affine::negate;
use origins::Owner;
use std::collections::BTreeSet;

#[path = "origins.rs"]
mod origins;

#[path = "magnitude.rs"]
mod magnitude;

#[path = "differences.rs"]
mod differences;
#[path = "zero.rs"]
mod singular;

// Coefficients of 1, r, r² in ascending order.
#[derive(Clone, Copy)]
struct Coeff([Word; 3]);

impl Coeff {
    fn constant(x: Word) -> Self {
        Self([x, zero(), zero()])
    }
    fn apply(mut self, p: &mut Pool, op: Op, y: Self) -> Option<Self> {
        if op == Op::Mul {
            let mut out = [zero(); 3];
            for (i, x) in self.0.into_iter().enumerate() {
                if x == zero() {
                    continue;
                }
                for (j, v) in y.0.into_iter().enumerate() {
                    if v == zero() {
                        continue;
                    }
                    let c = out.get_mut(i + j)?;
                    let mut n = x;
                    p.mul(&mut n, v);
                    p.add(c, n);
                }
            }
            return Some(Self(out));
        }
        for (x, z) in self.0.iter_mut().zip(y.0) {
            if op == Op::Add {
                p.add(x, z);
            } else {
                p.sub(x, z);
            }
        }
        Some(self)
    }

    fn shift(self, p: &mut Pool, at: Word) -> Self {
        if at == zero() {
            return self;
        }
        Self([self.eval(p, at), self.derivative(p, at), self.0[2]])
    }

    fn derivative(self, p: &mut Pool, x: Word) -> Word {
        let [_, b, mut v] = self.0;
        p.mul(&mut v, x);
        let y = v;
        p.add(&mut v, y);
        p.add(&mut v, b);
        v
    }

    fn linear_zero(self, p: &mut Pool) -> Option<Word> {
        let [c, b, a] = self.0;
        if a != zero() || b == zero() {
            return None;
        }
        let n = negate(p, c);
        let (x, r) = p.divide(n, b)?;
        (r == zero()).then_some(x)
    }

    fn fits(self, p: &Pool, width: usize) -> bool {
        self.0.iter().all(|&c| Domain::fits(p, c, width))
    }

    fn eval(self, p: &mut Pool, x: Word) -> Word {
        let [c, b, mut n] = self.0;
        p.mul(&mut n, x);
        p.add(&mut n, b);
        p.mul(&mut n, x);
        p.add(&mut n, c);
        n
    }
}

// f(x) = output + coefficients(x − origin). Only a translation
// of input and output coordinates changes, never the actual wires.
#[derive(Clone, Copy)]
pub(super) struct Form {
    coefficients: Coeff,
    origin: Word,
    output: Word,
}

impl Form {
    fn direct(coefficients: Coeff) -> Self {
        Self {
            coefficients,
            origin: zero(),
            output: zero(),
        }
    }

    fn view(mut self, p: &mut Pool, v: affine::View) -> Self {
        self.output = v.eval(p, self.output);
        if v.reflected {
            self.coefficients.0 = self.coefficients.0.map(|c| negate(p, c));
        }
        self
    }

    fn centered(self, p: &mut Pool) -> Coeff {
        let mut result = self.coefficients;
        p.add(&mut result.0[0], self.output);
        result
    }

    // Expand for just one consumer. The stored coefficients and both
    // translations fit the same cap, bounding these temporary products.
    fn raw(self, p: &mut Pool) -> Coeff {
        if self.origin == zero() {
            return self.centered(p);
        }
        let u = negate(p, self.origin);
        self.centered(p).shift(p, u)
    }

    // Keep a signed affine view when its stored offset is already
    // exact. Expanding a recentered form at zero could exceed the cap.
    fn mapping(self, p: &mut Pool) -> Mapping {
        let [c, slope, a] = self.coefficients.0;
        if a == zero() && c == zero() && self.origin == zero() {
            if let Some(v) = affine::View::unit(p, slope, self.output) {
                return Mapping::Affine(v);
            }
        }
        Mapping::Polynomial(self)
    }

    pub(super) fn eval(self, p: &mut Pool, mut x: Word) -> Word {
        if self.origin != zero() {
            p.sub(&mut x, self.origin);
        }
        let mut y = self.coefficients.eval(p, x);
        p.add(&mut y, self.output);
        y
    }

    // On each sign-stable monotone piece, one endpoint is nearest
    // zero. Work on the original legal ranks so holes and reflection
    // affect divisor bounds exactly as they affect answer profiles.
    fn magnitude(
        self,
        p: &mut Pool,
        axis: &Axis,
        requests: &mut singular::Requests,
        left: &mut usize,
    ) -> Option<Word> {
        let runs = &axis.runs;
        let mut ranks = BTreeSet::new();
        line::profile_probes(runs, Mapping::Polynomial(self), false, p, &mut ranks, left)?;
        let ends: Vec<_> = ranks.iter().filter_map(|r| r.checked_sub(1)).collect();
        ranks.extend(ends);
        ranks.insert(runs.len().checked_sub(1)?);
        let mut nearest = None;
        for i in ranks {
            *left = left.checked_sub(1)?;
            let root = runs.select(p, i);
            let mut n = self.eval(p, root);
            if p.negative(n) {
                n = negate(p, n);
            }
            if n == zero() {
                requests.zero(axis.root, i);
            }
            if nearest.is_none_or(|v| p.less(n, v)) {
                nearest = Some(n);
            }
        }
        nearest
    }

    // Split at the first legal rank at or past the vertex. The sign
    // of 2*a*r+b is exact even when two integer values tie or the
    // vertex lies strictly between consecutive surviving runs.
    pub(super) fn turn(self, runs: &RankedRuns, p: &mut Pool, left: &mut usize) -> Option<usize> {
        let a = self.coefficients.0[2];
        if a == zero() {
            return Some(0);
        }
        let (mut lo, mut hi) = (0, runs.len());
        while lo < hi {
            *left = left.checked_sub(1)?;
            let mid = lo + (hi - lo) / 2;
            let mark = p.mark();
            let mut x = runs.select(p, mid);
            if self.origin != zero() {
                p.sub(&mut x, self.origin);
            }
            let d = self.coefficients.derivative(p, x);
            if d == zero() || p.negative(d) == p.negative(a) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
            p.rewind(mark);
        }
        Some(lo)
    }
}

#[derive(Default)]
struct Restrictions {
    bounds: Domain,
    holes: Vec<(Word, Word)>,
}

// Failure of an arithmetic guard can refute a branch. Failure to
// express that guard in degree two cannot.
enum GuardError {
    Impossible,
    Unsupported,
}

impl Restrictions {
    // Each comparison is P(r) op 0. Move only the constant term to
    // the right before invoking the integer discriminant inverse.
    fn require(&mut self, p: &mut Pool, op: &str, f: Coeff) -> Result<(), GuardError> {
        let [c, b, a] = f.0;
        // Pull an affine unit comparison back through the exact
        // inverse. This also avoids dividing by ±1 at every guard.
        if a == zero() {
            if b == zero() && op == "=" {
                return (c == zero()).then_some(()).ok_or(GuardError::Impossible);
            }
            if let Some(view) = affine::View::unit(p, b, c) {
                let bound = view.inverse(p).eval(p, zero());
                if op == "=" {
                    self.bounds.lower(p, bound);
                    self.bounds.upper(p, bound);
                } else {
                    self.bounds.compare(p, op, view.reflected, bound);
                }
                return Ok(());
            }
        }
        let rhs = negate(p, c);
        let mut target = Domain::default();
        if op == "=" || op == "!=" {
            target = Domain::point(rhs);
        } else {
            target.compare(p, op, false, rhs);
        }
        if a == zero() && b == zero() {
            return (target.allows(p, zero()) != (op == "!="))
                .then_some(())
                .ok_or(GuardError::Impossible);
        }
        if op == "!=" {
            // A nonconstant polynomial can equal the forbidden value
            // only at the two endpoints of its equality hull. The
            // endpoints are rounded, so recheck each before deletion.
            let mut hull = Domain::default();
            if hull.restrict_polynomial(p, a, b, target).is_ok() {
                let (lo, hi) = hull.endpoints().ok_or(GuardError::Unsupported)?;
                for x in [lo, hi] {
                    if f.eval(p, x) == zero() {
                        self.holes.push((x, x));
                    }
                }
            }
        } else {
            self.holes.extend(
                self.bounds
                    .restrict_polynomial(p, a, b, target)
                    .map_err(|()| GuardError::Impossible)?,
            );
        }
        Ok(())
    }

    fn apply(
        &mut self,
        p: &mut Pool,
        g: Relation,
        [x, y, z]: [Coeff; 3],
    ) -> Result<(), GuardError> {
        let mut compare = |p: &mut Pool, op, left: Coeff, right: Coeff| {
            let diff = left
                .apply(p, Op::Sub, right)
                .ok_or(GuardError::Unsupported)?;
            self.require(p, op, diff)
        };
        match g {
            Relation::Define(e) => {
                let value = x.apply(p, e.op, y).ok_or(GuardError::Unsupported)?;
                compare(p, "=", value, z)
            }
            Relation::Domain(Sort::Int, _) => Ok(()),
            Relation::Domain(Sort::Nat, _) => self.require(p, ">=", x),
            Relation::Equal(_) => compare(p, "=", x, y),
            Relation::Different(_, _) => compare(p, "!=", x, y),
            Relation::Less(_, _) => compare(p, "<", x, y),
            Relation::AtMost(_) => compare(p, "<=", x, y),
            Relation::Between(_) => {
                compare(p, "<=", x, z)?;
                compare(p, "<=", z, y)
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Order<'a> {
    Public(&'a [Id], &'a Constraints),
    Discovery(&'a [Equation], usize),
    Crossings(&'a [Equation], usize),
}

// A single necessary restriction with no ranks refutes the conjunction.
// Positive choices need all axes and the ordering's full eligibility.
pub(super) enum Support<T> {
    Empty,
    Finite(T),
}

// Owner numbers are local to one producer orientation. Carry their
// original slot mapping together with the corresponding forms.
struct Sources {
    pivots: Vec<Id>,
    cells: Vec<Option<origins::Binding>>,
}

enum Restricted {
    Empty,
    Complete {
        sources: Sources,
        axes: Vec<Axis>,
    },
    // These could seed ordinary search. They never authorize a rank.
    Partial {
        sources: Sources,
        axes: Vec<Axis>,
        coupled: bool,
        certified: bool,
    },
    Residual {
        axes: Vec<Axis>,
        coupled: bool,
        certified: Option<Sources>,
    },
    Region {
        sources: Sources,
        axes: Vec<Axis>,
        seed: usize,
        required: Vec<Id>,
    },
}

fn restrict(
    s: &State,
    program: &Program,
    p: &mut Pool,
    projection: &affine::Projection,
    order: Order<'_>,
    goals: &[Goal],
    left: &mut usize,
) -> Option<Restricted> {
    let mut gates = Vec::with_capacity(goals.len());
    for &goal in goals {
        *left = left.checked_sub(1)?;
        let Goal::Run(i) = goal else { return None };
        gates.push(match &s.heap[s.get(i)] {
            Term::Define(out, expr) => Relation::Define(Equation::from_anf(&s.heap, *out, *expr)?),
            Term::Call(f, xs) if !program.fused(f, xs.len()) => Relation::guard(f, xs)?,
            _ => return None,
        });
    }
    let components = origins::expressions(s, p, projection, order, &gates, left)?;
    let mut domains: Vec<_> = components
        .pivots
        .iter()
        .map(|_| Restrictions::default())
        .collect();
    let mut closed = Restrictions::default();
    let mut incomplete = components.refute_only;
    let mut assigns = false;
    let mut skipped = false;
    for (g, owner) in gates.into_iter().zip(components.gates.iter().copied()) {
        assigns |= matches!(g, Relation::Equal(_));
        let domain = match owner {
            Some(Owner::Fixed) => &mut closed,
            Some(Owner::Axis(i)) => &mut domains[i],
            None => continue,
        };
        let mut ports = [Coeff::constant(zero()); 3];
        for (&id, form) in g.ports().iter().zip(&mut ports) {
            *form = components.cells[s.get(id)]?.local()?.1.centered(p);
        }
        match domain.apply(p, g, ports) {
            Ok(()) => (),
            Err(GuardError::Impossible) => return Some(Restricted::Empty),
            Err(GuardError::Unsupported) => {
                incomplete = true;
                skipped = true;
            }
        }
    }

    let mut axes = Vec::new();
    let mut missing = false;
    let region = components.residual.map(|i| components.pivots[i]);
    let visible = components.pivots.len() - components.private;
    for (i, (&root, d)) in components.pivots.iter().zip(domains).enumerate() {
        if !matches!(order, Order::Public(..)) {
            *left = left.checked_sub(1)?;
        }
        let origin = components.cells[root]?.local()?.1.origin;
        let Some(runs) = d.runs(p, origin) else {
            // An unbounded or oversized axis says nothing about other
            // components. Keep looking for a checked empty complement.
            missing = true;
            continue;
        };
        if runs.len() == 0 {
            return Some(Restricted::Empty);
        }
        // A private component contributes no public digit. Keep a
        // singleton in the original row so every proof operand is bound.
        // Multiple survivors need ordinary search, even at equal cost.
        if i >= visible && runs.len() != 1 {
            incomplete = true;
        }
        axes.push(Axis { root, runs });
    }
    let sources = Sources {
        pivots: components.pivots,
        cells: components.cells,
    };
    if incomplete {
        if !assigns && matches!(order, Order::Discovery(..)) {
            // Every definition wholly on this axis has contributed
            // its original equality unless a local check was skipped.
            return Some(Restricted::Residual {
                axes,
                coupled: components.mixed,
                certified: (!skipped).then_some(sources),
            });
        }
        if !assigns && !skipped && matches!(order, Order::Crossings(..)) {
            let id = region?;
            let seed = axes.iter().position(|a| a.root == id)?;
            let required = sources
                .cells
                .iter()
                .enumerate()
                .filter_map(|(id, b)| matches!(b, Some(origins::Binding::Deferred)).then_some(id))
                .collect();
            return Some(Restricted::Region {
                sources,
                axes,
                seed,
                required,
            });
        }
        return None;
    }
    if missing {
        let coupled = matches!(order, Order::Discovery(..)) && components.mixed;
        return (!axes.is_empty()).then_some(Restricted::Partial {
            axes,
            coupled,
            sources,
            certified: !assigns && !skipped,
        });
    }
    Some(Restricted::Complete { sources, axes })
}

impl Restrictions {
    fn runs(self, p: &mut Pool, origin: Word) -> Option<RankedRuns> {
        let mut runs = self.bounds.ranked(p, self.holes)?;
        if origin != zero() {
            runs.translate(p, origin);
        }
        Some(runs)
    }
}

type Seeds<'a> = BTreeMap<Id, (affine::View, &'a Axis)>;
enum Check<'a> {
    Agreement,
    Bounded(magnitude::Schedule<'a>),
    Singular(usize, &'a Sources),
}

#[derive(Clone, Copy)]
struct Original<'a> {
    s: &'a State,
    projection: &'a affine::Projection,
    equations: &'a [Equation],
    limit: usize,
}

// Certify that two solutions agreeing on these seeds agree at every
// free slot. Follow the original definitions, not a merged expression.
// No numeric witness is assigned here. The ordinary wake path must
// still check exact divisibility, sorts, repeated reads and all guards.
fn determined(
    original: Original<'_>,
    p: &mut Pool,
    axes: &[Axis],
    check: Check<'_>,
    requests: &mut singular::Requests,
    left: &mut usize,
) -> bool {
    let Original {
        s,
        projection,
        equations,
        ..
    } = original;
    *left = left.saturating_sub(equations.len() + axes.len());
    if *left == 0 {
        return false;
    }
    let (mut caps, mut probes) = match check {
        Check::Agreement => (None, None),
        Check::Bounded(bounds) => (Some(bounds), None),
        Check::Singular(limit, sources) => {
            let Some(probes) = singular::Probes::new(s, equations, limit, sources, left) else {
                return false;
            };
            (None, Some(probes))
        }
    };
    let mut known = vec![false; s.heap.len()];
    let mut seeds = BTreeMap::new();
    for a in axes {
        known[a.root] = true;
        let (root, pivot, _) = projection.coordinate(p, a.root);
        seeds.insert(root, (pivot, a));
    }
    // A finite multiplier can still be zero. Transport its zero to
    // the pivot's original coordinates before checking the runs.
    let mut pending = Incidence::new(equations, |e| e.ports, |id| id);
    let mut retry = probes.is_some();
    let mut blocked: Vec<(&Equation, Id)> = Vec::new();
    let mut dormant = Vec::new();
    let mut late = false;
    let mut checked = BTreeMap::new();
    loop {
        let bounded = caps.is_some();
        let mut nonzero =
            |p: &mut Pool, id, requests: &mut singular::Requests, left: &mut usize| {
                if let Term::Num(n) = s.heap[id] {
                    return n != zero();
                }
                let (root, view, _) = projection.coordinate(p, id);
                if let Some((pivot, a)) = seeds.get(&root) {
                    if bounded && id != a.root {
                        return false;
                    }
                    let z = view.inverse(p).eval(p, zero());
                    let candidate = pivot.eval(p, z);
                    let Some(rank) = a.runs.rank(p, candidate) else {
                        return true;
                    };
                    if id == a.root {
                        if bounded {
                            requests.zero(a.root, rank);
                        }
                    } else {
                        requests.interior = true;
                    }
                } else {
                    requests.interior = true;
                }
                probes
                    .as_mut()
                    .is_some_and(|test| test.excludes(s, p, id, left))
            };
        while let Some(e) = pending.pop().or_else(|| {
            // Ordinary wakes retain priority. A later direct write can
            // retire an inverse without any polynomial test.
            while let Some((e, target)) = blocked.pop() {
                if !known[target] {
                    late = true;
                    return Some(e);
                }
            }
            None
        }) {
            *left = left.saturating_sub(1);
            if *left == 0 {
                return false;
            }
            let [x, y, z] = e.ports;
            let mut lower = None;
            let target = match e
                .ports
                .map(|id| known[id] || matches!(s.heap[id], Term::Num(_)))
            {
                [true, true, false] => z,
                [true, false, true] | [false, true, true] => {
                    let (factor, target) = if known[x] || matches!(s.heap[x], Term::Num(_)) {
                        (x, y)
                    } else {
                        (y, x)
                    };
                    if e.op == Op::Mul && !nonzero(p, factor, requests, left) {
                        let Some((axis, form)) =
                            caps.as_ref().and_then(|limits| limits.divisor(factor))
                        else {
                            continue;
                        };
                        if !late {
                            blocked.push((e, target));
                            continue;
                        }
                        let d = if let Some(&v) = checked.get(&factor) {
                            v
                        } else {
                            let Some(v) = form.magnitude(p, &axes[axis], requests, left) else {
                                return false;
                            };
                            requests.dormant.remove(&factor);
                            checked.insert(factor, v);
                            v
                        };
                        if d == zero() {
                            continue;
                        }
                        lower = Some(d);
                    }
                    target
                }
                [false, false, true] if x == y && e.op == Op::Add => x,
                [true, false, false] | [false, true, false] if bounded && e.op == Op::Mul => {
                    // Its value may be supplied by another blocked
                    // inverse. Remember the multiplier for a later
                    // singularity check without assuming that value.
                    if known[x] {
                        dormant.push((x, y, z));
                    }
                    if known[y] {
                        dormant.push((y, x, z));
                    }
                    continue;
                }
                _ => continue,
            };
            if let Some(limits) = &mut caps {
                if limits.assign(s, p, e, target, lower).is_none() {
                    return false;
                }
            }
            known[target] = true;
            pending.wake(target);
        }
        if !retry
            || s.heap
                .iter()
                .enumerate()
                .all(|(i, t)| known[i] || !matches!(t, Term::Free))
        {
            break;
        }
        retry = false;
        let Some(test) = probes.as_mut() else {
            break;
        };
        let mark = p.mark();
        let input = test.shared(
            p,
            differences::Inputs {
                state: s,
                projection,
                equations,
                known: &known,
                seeds: &seeds,
            },
            left,
        );
        p.rewind(mark);
        let Some(slot) = input else {
            break;
        };
        known[slot] = true;
        pending.wake(slot);
    }
    for (factor, other, out) in dormant {
        if !known[other] && !known[out] && !checked.contains_key(&factor) {
            requests.dormant.insert(factor);
        }
    }
    let local = caps.as_ref().is_some_and(magnitude::Schedule::local);
    (local
        || s.heap
            .iter()
            .zip(known)
            .all(|(t, k)| k || !matches!(t, Term::Free)))
        && caps.is_none_or(|limits| limits.complete(s, axes, p, equations, left))
}

fn select(axes: Vec<Axis>) -> Step {
    let Some(a) = axes.into_iter().min_by_key(|a| (a.runs.len(), a.root)) else {
        return Step::Wait;
    };
    Step::Enumerate(a.root, Candidates::Runs(a.runs), None)
}

// Keep the priority of complete local restrictions and forced scales
// before looking for a new choice among only partially bounded axes.
pub(in crate::solver) fn suspended(
    s: &mut State,
    program: &Program,
    p: &mut Pool,
    projection: &affine::Projection,
    equations: &[Equation],
    limit: usize,
    left: &mut usize,
) -> Step {
    *left = left.saturating_sub(s.heap.len());
    if *left == 0 {
        return Step::Exhausted;
    }
    let support = restrict(
        s,
        program,
        p,
        projection,
        Order::Discovery(equations, limit),
        &s.delayed,
        left,
    );
    if *left == 0 {
        return Step::Exhausted;
    }
    let partial = match support {
        Some(Restricted::Empty) => return Step::Fail,
        Some(Restricted::Complete { axes, .. }) if !axes.is_empty() => return select(axes),
        Some(other @ (Restricted::Partial { .. } | Restricted::Residual { .. })) => Some(other),
        _ => None,
    };
    let mark = p.mark();
    let forced = projection.scaled_assignments(s, p, equations, limit, left, partial.is_none());
    if *left == 0 {
        p.rewind(mark);
        return Step::Exhausted;
    }
    match forced {
        Ok(values) if !values.is_empty() => {
            for (id, value) in values {
                s.assign(id, value);
            }
            return Step::Done;
        }
        Err(()) => {
            p.rewind(mark);
            return Step::Fail;
        }
        _ => p.rewind(mark),
    }
    let (mut axes, sources, coupled, residual, certified) = match partial {
        Some(Restricted::Partial {
            axes,
            sources,
            coupled,
            certified,
        }) => (axes, Some(sources), coupled, false, certified),
        Some(Restricted::Residual {
            axes,
            coupled,
            certified,
        }) => {
            let local = certified.is_some();
            (axes, certified, coupled, true, local)
        }
        _ => return Step::Wait,
    };
    let Some(axis) = axes.iter().min_by_key(|a| (a.runs.len(), a.root)) else {
        return Step::Wait;
    };
    let input = Original {
        s,
        projection,
        equations,
        limit,
    };
    let mut requests = singular::Requests::default();
    let run = |p: &mut Pool,
               seeds: &[Axis],
               check: Check<'_>,
               requests: &mut singular::Requests,
               left: &mut usize| {
        let ready = determined(input, p, seeds, check, requests, left);
        p.rewind(mark);
        ready
    };
    // Preserve existing choices, including the interleaved order of
    // the original physical pivots. A single seed can sometimes
    // determine even the other axes by exact inversion.
    if !residual || coupled {
        let ready = if residual {
            let Some(cap) = magnitude::Caps::new(p, axis, limit) else {
                p.rewind(mark);
                return Step::Wait;
            };
            run(
                p,
                std::slice::from_ref(axis),
                Check::Bounded(magnitude::Schedule::One(cap)),
                &mut requests,
                left,
            )
        } else {
            run(p, &axes, Check::Agreement, &mut requests, left)
        };
        if *left == 0 {
            return Step::Exhausted;
        }
        if ready {
            return select(axes);
        }
    }
    if coupled {
        let prior = crossings(input, program, p, left);
        if !matches!(prior, Step::Wait) {
            return prior;
        }
        p.rewind(mark);
    } else if !residual {
        let Some(src) = sources.as_ref() else {
            return Step::Wait;
        };
        if run(p, &axes, Check::Singular(limit, src), &mut requests, left) {
            return select(axes);
        }
        if *left == 0 {
            return Step::Exhausted;
        }
    }

    let first = residual && !coupled;
    if first || certified && (residual || requests.interior) {
        if covered_seeds(
            input,
            p,
            &axes,
            sources.as_ref(),
            first,
            &mut requests,
            left,
        ) {
            return select(axes);
        }
        if *left == 0 {
            return Step::Exhausted;
        }
    }
    // There is no paid choice here. Check actual zero ranks only
    // after every existing way to discharge the component declined.
    let Some(src) = sources.as_ref().filter(|_| certified && requests.pending()) else {
        return Step::Wait;
    };
    match requests.screen(input, p, &mut axes, src, left) {
        Some(Support::Empty) => return Step::Fail,
        Some(Support::Finite(())) => (),
        None => {
            return if *left == 0 {
                Step::Exhausted
            } else {
                Step::Wait
            }
        }
    }
    let ready = covered_seeds(
        input,
        p,
        &axes,
        Some(src),
        false,
        &mut singular::Requests::default(),
        left,
    );
    if *left == 0 {
        Step::Exhausted
    } else if ready {
        select(axes)
    } else {
        Step::Wait
    }
}

fn covered_seeds(
    input: Original<'_>,
    p: &mut Pool,
    axes: &[Axis],
    sources: Option<&Sources>,
    first: bool,
    requests: &mut singular::Requests,
    left: &mut usize,
) -> bool {
    let Original { s, limit, .. } = input;
    let Some(axis) = axes.iter().min_by_key(|a| (a.runs.len(), a.root)) else {
        return false;
    };
    if !first {
        *left = left.saturating_sub(s.heap.len());
        if *left == 0 {
            return false;
        }
    }
    let mark = p.mark();
    let Some(mut cap) = magnitude::Caps::new(p, axis, limit) else {
        p.rewind(mark);
        return false;
    };
    cap.record(axis, sources);
    let ready = determined(
        input,
        p,
        std::slice::from_ref(axis),
        Check::Bounded(magnitude::Schedule::One(cap)),
        requests,
        left,
    );
    p.rewind(mark);
    if ready || axes.len() == 1 || *left == 0 {
        return ready;
    }
    *left = left.saturating_sub(s.heap.len());
    if *left == 0 {
        return false;
    }
    let ready = magnitude::Schedule::grouped(s, p, axes, limit, sources)
        .is_some_and(|caps| determined(input, p, axes, Check::Bounded(caps), requests, left));
    p.rewind(mark);
    ready
}

fn crossings(input: Original<'_>, program: &Program, p: &mut Pool, left: &mut usize) -> Step {
    let Original {
        s,
        projection,
        equations,
        limit,
    } = input;
    let mut ignore = singular::Requests::default();
    // A product such as x*y = z+2 may have masked a finite
    // restriction on z. Give those outputs their own coordinates
    // together, then demand the very same agreement proof.
    *left = left.saturating_sub(s.heap.len());
    if *left == 0 {
        return Step::Exhausted;
    }
    let alternative = restrict(
        s,
        program,
        p,
        projection,
        Order::Crossings(equations, limit),
        &s.delayed,
        left,
    );
    if *left == 0 {
        return Step::Exhausted;
    }
    let (mut axes, selected, sources) = match alternative {
        Some(
            Restricted::Partial { axes, sources, .. } | Restricted::Complete { axes, sources },
        ) => {
            let ready = determined(input, p, &axes, Check::Agreement, &mut ignore, left);
            if *left == 0 {
                return Step::Exhausted;
            }
            if ready {
                return select(axes);
            }
            (axes, None, sources)
        }
        Some(Restricted::Region {
            sources,
            axes,
            seed,
            required,
        }) => {
            let Some(mut cap) = magnitude::Caps::new(p, &axes[seed], limit) else {
                return Step::Wait;
            };
            cap.required = Some(required);
            let ready = determined(
                input,
                p,
                &axes[seed..=seed],
                Check::Bounded(magnitude::Schedule::One(cap)),
                &mut ignore,
                left,
            );
            if *left == 0 {
                return Step::Exhausted;
            }
            if !ready {
                return Step::Wait;
            }
            (axes, Some(seed), sources)
        }
        _ => return Step::Wait,
    };
    // Only the last attempt may reject a singular fiber using a
    // contradiction among the original, now fully supplied ports.
    let ready = determined(
        input,
        p,
        &axes,
        Check::Singular(limit, &sources),
        &mut ignore,
        left,
    );
    if *left == 0 {
        return Step::Exhausted;
    }
    if !ready {
        return Step::Wait;
    }
    if let Some(i) = selected {
        let a = axes.swap_remove(i);
        return Step::Enumerate(a.root, Candidates::Runs(a.runs), None);
    }
    select(axes)
}

impl Product {
    pub(super) fn components(
        s: &mut State,
        program: &Program,
        p: &mut Pool,
        projection: &affine::Projection,
        facts: &Constraints,
        query: &Query,
        mut left: usize,
    ) -> Option<Support<Self>> {
        let Term::Call(_, args) = &query.pattern()[query.root] else {
            return None;
        };
        left = left
            .checked_sub(args.len())?
            .checked_sub(query.inputs().len())?;
        let (cells, axes) = match restrict(
            s,
            program,
            p,
            projection,
            Order::Public(args, facts),
            &s.goals,
            &mut left,
        )? {
            Restricted::Empty => return Some(Support::Empty),
            Restricted::Complete { sources, axes } => (sources.cells, axes),
            Restricted::Partial { .. }
            | Restricted::Residual { .. }
            | Restricted::Region { .. } => return None,
        };
        // Roots are already oriented and ordered by first visible occurrence.
        let mut profiles = Vec::new();
        let mut size = 1usize;
        for Axis { runs, .. } in &axes {
            let last = runs.len() - 1;
            size = size.checked_mul(runs.len())?;
            if !query.all {
                profiles.push(if last == 0 {
                    BTreeSet::new()
                } else {
                    BTreeSet::from([0, last])
                });
            }
        }
        let inputs: BTreeSet<_> = query.inputs().iter().map(|&id| s.get(id)).collect();
        let mut derived = Vec::new();
        let mut fixed = Vec::new();
        for (id, t) in s.heap.iter().enumerate() {
            if !matches!(t, Term::Free) {
                continue;
            }
            let (owner, form) = cells[id]?.local()?;
            let Owner::Axis(axis) = owner else {
                fixed.push((id, form.eval(p, zero())));
                continue;
            };
            let lane = &axes[axis];
            let form = form.mapping(p);
            if id != lane.root {
                derived.push((id, lane.root, form));
            }
            if !query.all && lane.runs.len() > 1 {
                line::profile_probes(
                    &lane.runs,
                    form,
                    inputs.contains(&id),
                    p,
                    &mut profiles[axis],
                    &mut left,
                )?;
            }
        }
        let slots = axes.len() + derived.len() + fixed.len();
        let heap = s
            .heap
            .len()
            .checked_add(slots)?
            .checked_add(facts.equations.len())?;
        if !within_limits(heap, slots) {
            return None;
        }
        let work = slots
            .checked_add(s.goals.len())?
            .checked_add(query.inputs().len())?
            .checked_add(1)?;
        let product = Self::finish(axes, derived, profiles, size, work, left)?;
        for (id, value) in fixed {
            s.heap[id] = Term::Num(value);
        }
        Some(Support::Finite(product))
    }
}
