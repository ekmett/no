//! Univariate arithmetic over one visible affine pivot. A forward
//! sweep derives additional wires, then every original definition
//! and test restricts that same pivot, including shared outputs.
use super::*;
use affine::negate;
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

impl Restrictions {
    // Each comparison is P(r) op 0. Move only the constant term to
    // the right before invoking the integer discriminant inverse.
    fn require(&mut self, p: &mut Pool, op: &str, f: Coeff) -> Option<()> {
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
        let root = args.iter().map(|&i| s.get(i)).find(|&i| s.free(i))?;
        let forms = origins::expressions(s, p, projection, facts, root, &mut left)?;
        let origin = forms[root]?.origin;
        let read = |p: &mut Pool, id| forms[s.get(id)].map(|f| f.centered(p));
        let mut domain = Restrictions::default();
        for &goal in &s.goals {
            left = left.checked_sub(1)?;
            let Goal::Run(i) = goal else { return None };
            match &s.heap[s.get(i)] {
                Term::Define(out, expr) => {
                    let eq = Equation::from_anf(&s.heap, *out, *expr)?;
                    let [x, y, z] = eq.ports;
                    let (x, y, z) = (read(p, x)?, read(p, y)?, read(p, z)?);
                    let f = x.apply(p, eq.op, y)?;
                    let diff = f.apply(p, Op::Sub, z)?;
                    domain.require(p, "=", diff)?;
                }
                Term::Call(name, xs) if !program.fused(name, xs.len()) => {
                    match (scalar_op(name), xs.as_slice()) {
                        ("$integer", [_]) => (),
                        (builtin::NATURAL, [x]) => {
                            let f = read(p, *x)?;
                            domain.require(p, ">=", f)?
                        }
                        (op @ ("=" | "<" | "<=" | "!="), [x, y]) => {
                            let (x, y) = (read(p, *x)?, read(p, *y)?);
                            let diff = x.apply(p, Op::Sub, y)?;
                            domain.require(p, op, diff)?;
                        }
                        (builtin::BETWEEN, [a, b, x]) => {
                            for (u, v) in [(*a, *x), (*x, *b)] {
                                let (x, y) = (read(p, u)?, read(p, v)?);
                                let diff = x.apply(p, Op::Sub, y)?;
                                domain.require(p, "<=", diff)?;
                            }
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        // Restrictions were computed on r−origin. Restore r before
        // selecting public keys or comparing profile transitions.
        let mut runs = domain.bounds.ranked(p, domain.holes)?;
        if origin != zero() {
            runs.translate(p, origin);
        }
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
            reverse: false,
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
