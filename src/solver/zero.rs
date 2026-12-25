//! A singular product cannot supply its other operand. Check whether
//! the original guards refute this case, without mutating search.
use super::*;
use std::collections::HashMap;

pub(super) struct Probes {
    pub(super) limit: usize,
    pub(super) sources: Sources,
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

impl Probes {
    pub(super) fn new(
        s: &State,
        equations: &[Equation],
        limit: usize,
        sources: Sources,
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
        self.push(id, Plane::constant(zero()));
        let answer = self.ask(s, p, left);
        self.checked.insert(id, answer);
        answer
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
        v: affine::View,
        left: &mut usize,
    ) -> bool {
        let sign = if v.reflected { negate(p, one()) } else { one() };
        let offset = v.eval(p, zero());
        self.push(r, Plane::term(Coeff([offset, sign, zero()])));
        self.push(t, Plane::term(Coeff([zero(), one(), zero()])));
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
                } else if e.op == Op::Mul
                    && reads[..2]
                        .iter()
                        .flatten()
                        .any(|a| a.scalar() == Some(zero()))
                {
                    (e.ports[2], Some(Plane::constant(zero())))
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
