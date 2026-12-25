//! Each independent component has one visible pivot. A common
//! producer sweep derives its wires before the original definitions
//! and guards restrict each pivot in its own coordinate system.
use super::*;
use crate::scalar::Relation;
use affine::negate;
use origins::Owner;
use std::collections::BTreeSet;

#[path = "origins.rs"]
mod origins;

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
}

// A single necessary restriction with no ranks refutes the conjunction.
// Positive choices need all axes and the ordering's full eligibility.
pub(super) enum Support<T> {
    Empty,
    Finite(T),
}

struct Restricted {
    cells: Vec<Option<origins::Binding>>,
    axes: Vec<Axis>,
}

fn restrict(
    s: &State,
    program: &Program,
    p: &mut Pool,
    projection: &affine::Projection,
    order: Order<'_>,
    goals: &[Goal],
    left: &mut usize,
) -> Option<Support<Restricted>> {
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
    for (g, owner) in gates.into_iter().zip(components.gates.iter().copied()) {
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
            Err(GuardError::Impossible) => return Some(Support::Empty),
            Err(GuardError::Unsupported) => incomplete = true,
        }
    }

    let mut axes = Vec::new();
    for (root, d) in components.pivots.into_iter().zip(domains) {
        if matches!(order, Order::Discovery(..)) {
            *left = left.checked_sub(1)?;
        }
        let origin = components.cells[root]?.local()?.1.origin;
        let Some(runs) = d.runs(p, origin) else {
            // An unbounded or oversized axis says nothing about other
            // components. Keep looking for a checked empty complement.
            incomplete = true;
            continue;
        };
        if runs.len() == 0 {
            return Some(Support::Empty);
        }
        axes.push(Axis { root, runs });
    }
    (!incomplete).then_some(Support::Finite(Restricted {
        cells: components.cells,
        axes,
    }))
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

// A necessary finite choice leaves all original obligations, including
// every producer and repeated read, on the ordinary wake path.
pub(in crate::solver) fn suspended(
    s: &State,
    program: &Program,
    p: &mut Pool,
    projection: &affine::Projection,
    equations: &[Equation],
    limit: usize,
    left: &mut usize,
) -> Result<Option<(Id, Candidates)>, ()> {
    *left = left.saturating_sub(s.heap.len());
    if *left == 0 {
        return Ok(None);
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
    match support {
        None => Ok(None),
        Some(Support::Empty) => Err(()),
        Some(Support::Finite(r)) => Ok(r
            .axes
            .into_iter()
            .min_by_key(|a| (a.runs.len(), a.root))
            .map(|a| (a.root, Candidates::Runs(a.runs)))),
    }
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
        let Restricted { cells, axes } = match restrict(
            s,
            program,
            p,
            projection,
            Order::Public(args, facts),
            &s.goals,
            &mut left,
        )? {
            Support::Empty => return Some(Support::Empty),
            Support::Finite(r) => r,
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
