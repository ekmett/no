//! A singular product cannot supply its other operand. Check whether
//! the original guards refute this case, without mutating search.
use super::*;
use std::collections::HashMap;

// Each request retains original ordinals through arena rollback.
#[derive(Default)]
pub(super) struct Requests {
    pub interior: bool,
    pub dormant: BTreeSet<Id>,
    zeros: BTreeMap<Id, BTreeSet<usize>>,
}

impl Requests {
    pub(super) fn zero(&mut self, root: Id, rank: usize) {
        self.zeros.entry(root).or_default().insert(rank);
    }

    pub(super) fn pending(&self) -> bool {
        !self.zeros.is_empty()
    }

    // Only a conflict on the original conjunction permits removing a
    // value. A missing inference or an unpaid probe preserves the slot.
    pub(super) fn screen(
        mut self,
        input: Original<'_>,
        p: &mut Pool,
        axes: &mut [Axis],
        src: &Sources,
        left: &mut usize,
    ) -> Option<Support<()>> {
        *left = left.saturating_sub(axes.len());
        if *left == 0 {
            return None;
        }
        let mut lookup = axes
            .iter_mut()
            .map(|a| (a.root, a))
            .collect::<BTreeMap<_, _>>();
        // Probe each distinct waiting multiplier at most once. A
        // second pole may have been hidden behind the first one.
        for id in std::mem::take(&mut self.dormant) {
            *left = left.saturating_sub(1);
            if *left == 0 {
                return None;
            }
            let Some((Owner::Axis(k), form)) = src.cells[id].and_then(|b| b.local()) else {
                continue;
            };
            let Some(axis) = lookup.get(&src.pivots[k]) else {
                continue;
            };
            let mark = p.mark();
            let bound = form.magnitude(p, axis, &mut self, left);
            p.rewind(mark);
            bound?;
        }
        let mut probes = Probes::new(input.s, input.equations, input.limit, src, left)?;
        let mut changed = false;
        for (root, ranks) in self.zeros {
            let axis = lookup.get_mut(&root)?;
            let mut cuts = Vec::new();
            for rank in ranks {
                *left = left.saturating_sub(1);
                if *left == 0 || rank >= axis.runs.len() {
                    return None;
                }
                let mark = p.mark();
                let value = axis.runs.select(p, rank);
                let rejected = probes.refutes(input.s, p, root, value, left);
                p.rewind(mark);
                if *left == 0 {
                    return None;
                }
                if rejected {
                    cuts.push(rank);
                }
            }
            if !cuts.is_empty() {
                axis.runs = axis.runs.omit(p, &cuts, left)?;
                if axis.runs.len() == 0 {
                    return Some(Support::Empty);
                }
                changed = true;
            }
        }
        changed.then_some(Support::Finite(()))
    }
}

pub(super) struct Probes<'a> {
    pub(super) limit: usize,
    pub(super) sources: &'a Sources,
    checked: BTreeMap<Id, bool>,
    pub(super) rules: Vec<Relation>,
    pub(super) readers: HashMap<Id, Vec<usize>>,
    supplied: Vec<Option<usize>>,
    trail: Vec<(Id, Plane)>,
}

// Direct evaluation or an additive inverse. The same observation
// order works on supplied values and their signed differences.
pub(super) fn orient<T>(e: Equation, readings: [Option<T>; 3]) -> Option<(Id, T, Op, T)> {
    let [x, y, z] = e.ports;
    Some(match (e.op, readings) {
        (op, [Some(a), Some(b), _]) => (z, a, op, b),
        (Op::Add, [Some(a), _, Some(c)]) => (y, c, Op::Sub, a),
        (Op::Add, [_, Some(b), Some(c)]) => (x, c, Op::Sub, b),
        (Op::Sub, [Some(a), _, Some(c)]) => (y, a, Op::Sub, c),
        (Op::Sub, [_, Some(b), Some(c)]) => (x, b, Op::Add, c),
        _ => return None,
    })
}

// In a singular case one pivot T can remain free independently
// of the missing input Y. Retain A(T)*Y+B(T) through the same
// probe, including the older one-symbol case A = 0.
#[derive(Clone, Copy)]
struct Plane {
    a: Coeff,
    b: Coeff,
}

impl Plane {
    fn term(b: Coeff) -> Self {
        Self {
            a: Coeff::constant(zero()),
            b,
        }
    }
    fn constant(n: Word) -> Self {
        Self::term(Coeff::constant(n))
    }
    fn scalar(self) -> Option<Word> {
        (self.a.0 == [zero(); 3] && self.b.0[1] == zero() && self.b.0[2] == zero())
            .then_some(self.b.0[0])
    }
    fn parallel(self, other: Self) -> bool {
        self.a.0 == other.a.0 && self.b.0[1..] == other.b.0[1..]
    }
    fn fits(self, p: &Pool, limit: usize) -> bool {
        self.a.fits(p, limit) && self.b.fits(p, limit)
    }
    fn apply(self, p: &mut Pool, op: Op, other: Self) -> Option<Self> {
        if let (Some(x), Some(y)) = (self.scalar(), other.scalar()) {
            return Some(Self::constant(op.eval(p, x, y)));
        }
        let a = if op != Op::Mul {
            self.a.apply(p, op, other.a)?
        } else if self.a.0 == [zero(); 3] {
            other.a.apply(p, op, self.b)?
        } else if other.a.0 == [zero(); 3] {
            self.a.apply(p, op, other.b)?
        } else {
            return None;
        };
        Some(Self {
            a,
            b: self.b.apply(p, op, other.b)?,
        })
    }
}

impl<'a> Probes<'a> {
    pub(super) fn new(
        s: &State,
        equations: &[Equation],
        limit: usize,
        sources: &'a Sources,
        left: &mut usize,
    ) -> Option<Self> {
        *left = left.saturating_sub(s.heap.len() + s.delayed.len());
        if *left == 0 {
            return None;
        }
        let mut rules: Vec<_> = equations.iter().copied().map(Relation::Define).collect();
        for job in &s.delayed {
            let Goal::Run(i) = *job else {
                return None;
            };
            if let Term::Call(name, ports) = &s.heap[s.get(i)] {
                rules.push(Relation::guard(name, ports)?);
            }
        }
        let readers = Incidence::index(&rules, |r| r.ports().iter().copied(), |id| s.get(id));
        Some(Self {
            limit,
            sources,
            checked: BTreeMap::new(),
            rules,
            readers,
            supplied: vec![None; s.heap.len()],
            trail: Vec::new(),
        })
    }

    fn read(&self, s: &State, id: Id) -> Option<Plane> {
        if let Term::Num(n) = s.heap[id] {
            return Some(Plane::constant(n));
        }
        self.supplied[id].map(|i| self.trail[i].1)
    }

    fn push(&mut self, id: Id, f: Plane) {
        self.supplied[id] = Some(self.trail.len());
        self.trail.push((id, f));
    }

    fn ask(&mut self, s: &State, p: &mut Pool, left: &mut usize) -> bool {
        let mark = p.mark();
        *left = left.saturating_sub(self.trail.len());
        let answer = *left != 0 && self.conflict(s, p, left);
        for (i, _) in self.trail.drain(..) {
            self.supplied[i] = None;
        }
        p.rewind(mark);
        answer
    }

    pub(super) fn excludes(&mut self, s: &State, p: &mut Pool, id: Id, left: &mut usize) -> bool {
        if let Some(&answer) = self.checked.get(&id) {
            return answer;
        }
        let answer = self.refutes(s, p, id, zero(), left);
        self.checked.insert(id, answer);
        answer
    }

    fn refutes(&mut self, s: &State, p: &mut Pool, id: Id, value: Word, left: &mut usize) -> bool {
        self.push(id, Plane::constant(value));
        self.ask(s, p, left)
    }

    // The one remaining input stays indeterminate. A probe can only
    // compare constants or expressions with identical higher terms.
    pub(super) fn singular(
        &mut self,
        s: &State,
        p: &mut Pool,
        pivot: Id,
        value: Word,
        input: Id,
        left: &mut usize,
    ) -> bool {
        self.push(pivot, Plane::constant(value));
        self.push(input, Plane::term(Coeff([zero(), one(), zero()])));
        self.ask(s, p, left)
    }

    pub(super) fn paired(
        &mut self,
        s: &State,
        p: &mut Pool,
        [r, t, input]: [Id; 3],
        [x, z]: [progression::Line; 2],
        left: &mut usize,
    ) -> bool {
        self.push(r, Plane::term(Coeff([x.origin, x.step, zero()])));
        self.push(t, Plane::term(Coeff([z.origin, z.step, zero()])));
        self.push(
            input,
            Plane {
                a: Coeff::constant(one()),
                b: Coeff::constant(zero()),
            },
        );
        self.ask(s, p, left)
    }

    fn conflict(&mut self, s: &State, p: &mut Pool, left: &mut usize) -> bool {
        let mut head = 0;
        while head < self.trail.len() {
            let slot = self.trail[head].0;
            head += 1;
            let Some(indices) = self.readers.get(&slot) else {
                continue;
            };
            'visit: for ix in 0..indices.len() {
                *left = left.saturating_sub(1);
                if *left == 0 {
                    return false;
                }
                let rule = self.rules[self.readers[&slot][ix]];
                let Relation::Define(e) = rule else {
                    let mut arguments = [zero(); 3];
                    let mut prior = None;
                    for (&id, v) in rule.ports().iter().zip(&mut arguments) {
                        let Some(value) = self.read(s, s.get(id)) else {
                            continue 'visit;
                        };
                        if matches!(rule, Relation::Domain(..)) && value.scalar().is_none() {
                            continue 'visit;
                        }
                        if prior.is_some_and(|old| !value.parallel(old)) {
                            continue 'visit;
                        }
                        prior = Some(value);
                        *v = value.b.0[0];
                    }
                    if !rule.holds(p, arguments) {
                        return true;
                    }
                    continue;
                };
                let reads = e.ports.map(|id| self.read(s, id));
                let (target, next) = if let Some((id, a, op, b)) = orient(e, reads) {
                    (id, a.apply(p, op, b))
                } else if e.op == Op::Mul {
                    let [x, y, z] = e.ports;
                    let (target, factor) = match reads {
                        [Some(a), None, _] => (y, a),
                        [None, Some(b), _] => (x, b),
                        _ => continue,
                    };
                    let Some(d) = factor.scalar() else {
                        continue;
                    };
                    if d == zero() {
                        (z, Some(Plane::constant(zero())))
                    } else {
                        // d * target = n has one integer solution iff d
                        // divides n. The constant term of a symbolic n
                        // alone cannot establish nondivisibility.
                        let Some(n) = reads[2].and_then(Plane::scalar) else {
                            continue;
                        };
                        if !Domain::fits(p, d, self.limit) || !Domain::fits(p, n, self.limit) {
                            return false;
                        }
                        let (q, r) = p.divide(n, d).unwrap();
                        if r != zero() {
                            return true;
                        }
                        (target, Some(Plane::constant(q)))
                    }
                } else {
                    continue;
                };
                let Some(next) = next.filter(|f| f.fits(p, self.limit)) else {
                    return false;
                };
                match self.read(s, target) {
                    Some(prior) if prior.parallel(next) && prior.b.0[0] != next.b.0[0] => {
                        return true
                    }
                    Some(_) => (),
                    None => self.push(target, next),
                }
            }
        }
        false
    }
}

#[test]
fn product_with_negative_unknown() {
    // d*y = n, y < 0. Reuse the probe after conflicts and exhaustion.
    let mut p = Pool::new();
    let s = State {
        heap: vec![
            Term::Free,
            Term::Free,
            Term::Free,
            Term::Num(zero()),
            Term::Call("int_lt".into(), vec![1, 3]),
        ],
        delayed: vec![Goal::Run(4)],
        ..State::default()
    };
    let equation = Equation {
        op: Op::Mul,
        sort: Sort::Int,
        ports: [0, 1, 2],
    };
    let src = Sources {
        pivots: vec![],
        cells: vec![],
    };
    let mut probes = Probes::new(&s, &[equation], 16, &src, &mut 100).unwrap();
    let wide = "9".repeat(180);
    for (d, n, fuel, conflict) in [
        ("-2", "5", 0, false),
        ("-2", wide.as_str(), 100, false),
        ("-2", "5", 100, true),
        ("-2", "6", 100, false),
        ("2", "6", 100, true),
        ("0", "0", 100, false),
        ("0", "1", 100, true),
        ("2", "0", 100, true),
    ] {
        probes.push(0, Plane::constant(p.integer(d)));
        probes.push(2, Plane::constant(p.integer(n)));
        let mark = p.mark();
        let mut left = fuel;
        assert_eq!(probes.ask(&s, &mut p, &mut left), conflict, "{d}*y = {n}");
        assert_eq!(p.mark(), mark);
    }
    // A free parameter in either known port can admit a negative y.
    assert!(!probes.singular(&s, &mut p, 2, one(), 0, &mut 100));
    assert!(!probes.singular(&s, &mut p, 0, one(), 2, &mut 100));
}

#[test]
fn zero_after_exact_division() {
    use crate::{discovery, solver};

    // At x = 1 the first product forces z = 1. The second then
    // requires 0 = 1, or leaves w arbitrary when its RHS is z²−1.
    for (rhs, expected) in [
        ("(int_mul z z)", "p 0 1 (-1)\n"),
        ("(sub (int_mul z z) 1)", "unresolved\n"),
    ] {
        let source = format!(
            "p : int -> int -> int -> type = x z w =>
              lt (int_mul (int_add x x) (int_add x 2)) 30 &
              not (ne (int_mul z (int_add x 1)) (int_add (int_mul x x) 1)) &
              not (ne (int_mul w (sub x 1)) {rhs})\n\
            %query all p _ _ _"
        );
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(&source).unwrap();
        parser.run(&mut k, false).unwrap();
        let program = parser.into_program().0;
        let answer = solver::solve(
            &program,
            &program.queries[0],
            &mut k.pool().clone(),
            false,
            solver::Output::Checked(&mut k),
            &mut 1_000_000,
        )
        .unwrap();
        assert_eq!(answer, expected);
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/retry.rs"]
mod comparison;
