//! Univariate arithmetic over one visible affine pivot. A forward
//! sweep derives additional wires, then every original definition
//! and test restricts that same pivot, including shared outputs.
use super::*;
use affine::negate;
use std::collections::BTreeSet;

// Coefficients of 1, r, r² in ascending order.
#[derive(Clone, Copy)]
pub(super) struct Form([Word; 3]);

impl Form {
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

    fn view(mut self, p: &mut Pool, v: affine::View) -> Self {
        self.0[0] = v.eval(p, self.0[0]);
        if v.reflected {
            self.0[1] = negate(p, self.0[1]);
            self.0[2] = negate(p, self.0[2]);
        }
        self
    }

    pub(super) fn eval(self, p: &mut Pool, x: Word) -> Word {
        let [c, b, mut n] = self.0;
        p.mul(&mut n, x);
        p.add(&mut n, b);
        p.mul(&mut n, x);
        p.add(&mut n, c);
        n
    }

    // Split at the first legal rank at or past the vertex. The sign
    // of 2*a*r+b is exact even when two integer values tie or the
    // vertex lies strictly between consecutive surviving runs.
    pub(super) fn turn(self, runs: &RankedRuns, p: &mut Pool, left: &mut usize) -> Option<usize> {
        let [_, b, a] = self.0;
        if a == zero() {
            return Some(0);
        }
        let (mut lo, mut hi) = (0, runs.len());
        while lo < hi {
            *left = left.checked_sub(1)?;
            let mid = lo + (hi - lo) / 2;
            let mark = p.mark();
            let x = runs.select(p, mid);
            let mut d = a;
            p.mul(&mut d, x);
            let t = d;
            p.add(&mut d, t);
            p.add(&mut d, b);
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

impl Restrictions {
    // Each comparison is P(r) op 0. Move only the constant term to
    // the right before invoking the integer discriminant inverse.
    fn require(&mut self, p: &mut Pool, op: &str, f: Form) -> Option<()> {
        let [c, b, a] = f.0;
        let rhs = negate(p, c);
        let mut target = Domain::default();
        if op == "=" || op == "!=" {
            target = Domain::point(rhs);
        } else {
            target.compare(p, op, false, rhs);
        }
        if a == zero() && b == zero() {
            return (target.allows(p, zero()) != (op == "!=")).then_some(());
        }
        if op == "!=" {
            // A nonconstant polynomial can equal the forbidden value
            // only at the two endpoints of its equality hull. The
            // endpoints are rounded, so recheck each before deletion.
            let mut hull = Domain::default();
            if hull.restrict_polynomial(p, a, b, target).is_ok() {
                let (lo, hi) = hull.endpoints()?;
                for x in [lo, hi] {
                    if f.eval(p, x) == zero() {
                        self.holes.push((x, x));
                    }
                }
            }
        } else {
            self.holes
                .extend(self.bounds.restrict_polynomial(p, a, b, target).ok()?);
        }
        Some(())
    }
}

// Read every wire by its original ID, composing the signed affine
// offset after looking up its root. Only a producer with both inputs
// available can determine a further root. Wake its listeners once.
fn expressions(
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
    let mut known = BTreeMap::from([(pivot, Form([zero(), one(), zero()]))]);
    let read = |p: &mut Pool, i, values: &BTreeMap<Id, Form>| match s.heap[i] {
        Term::Num(n) => Some(Form::constant(n)),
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
        let form = a.apply(p, e.op, b)?.view(p, inv);
        if !form.0.iter().all(|&c| Domain::fits(p, c, limit)) {
            return None;
        }
        known.insert(root, form);
        pending.wake(root);
    }
    Some((0..s.heap.len()).map(|i| read(p, i, &known)).collect())
}

impl Product {
    pub(super) fn polynomial(
        s: &State,
        program: &Program,
        p: &mut Pool,
        projection: &affine::Projection,
        facts: &Constraints,
        query: &Query,
        mut left: usize,
    ) -> Option<Self> {
        let Term::Call(_, args) = &query.pattern()[query.root] else {
            return None;
        };
        left = left
            .checked_sub(args.len())?
            .checked_sub(query.inputs().len())?;
        // The first unpinned public slot already orders the whole key.
        // A visible square with independent, hidden signs is not a pivot.
        let pivot = args.iter().map(|&i| s.get(i)).find(|&i| s.free(i))?;
        let (root, first, _) = projection.coordinate(p, pivot);
        let forms = expressions(s, p, projection, facts, root, &mut left)?;
        let read = |id| forms[s.get(id)];
        let mut domain = Restrictions::default();
        for &goal in &s.goals {
            left = left.checked_sub(1)?;
            let Goal::Run(i) = goal else { return None };
            match &s.heap[s.get(i)] {
                Term::Define(out, expr) => {
                    let eq = Equation::from_anf(&s.heap, *out, *expr)?;
                    let [x, y, z] = eq.ports;
                    let f = read(x)?.apply(p, eq.op, read(y)?)?;
                    let diff = f.apply(p, Op::Sub, read(z)?)?;
                    domain.require(p, "=", diff)?;
                }
                Term::Call(name, xs) if !program.fused(name, xs.len()) => {
                    match (scalar_op(name), xs.as_slice()) {
                        ("$integer", [_]) => (),
                        (builtin::NATURAL, [x]) => domain.require(p, ">=", read(*x)?)?,
                        (op @ ("=" | "<" | "<=" | "!="), [x, y]) => {
                            let diff = read(*x)?.apply(p, Op::Sub, read(*y)?)?;
                            domain.require(p, op, diff)?;
                        }
                        (builtin::BETWEEN, [a, b, x]) => {
                            for (u, v) in [(*a, *x), (*x, *b)] {
                                let diff = read(u)?.apply(p, Op::Sub, read(v)?)?;
                                domain.require(p, "<=", diff)?;
                            }
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        let runs = domain.bounds.ranked(p, domain.holes)?;
        let size = runs.len();
        let last = size.checked_sub(1)?;
        let inputs: BTreeSet<_> = query.inputs().iter().map(|&id| s.get(id)).collect();
        let mut probes = BTreeSet::from([0, last]);
        let mut derived = Vec::new();
        for (id, term) in s.heap.iter().enumerate() {
            if !matches!(term, Term::Free) {
                continue;
            }
            left = left.checked_sub(1)?;
            let v = Mapping::Polynomial(forms[id]?);
            if id != root {
                derived.push((id, root, v));
            }
            if !query.all {
                line::profile_probes(&runs, v, inputs.contains(&id), p, &mut probes, &mut left)?;
            }
        }
        let slots = derived.len() + 1;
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
        let axis = Axis {
            root,
            runs,
            reverse: first.reflected,
        };
        Self::finish(
            vec![axis],
            derived,
            if query.all { vec![] } else { vec![probes] },
            size,
            work,
            left,
        )
    }
}
