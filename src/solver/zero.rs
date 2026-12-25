//! Rule out a singular product by a contradiction at the actual
//! multiplier slot. The hypothesis never binds a real search variable.
use super::*;
use std::collections::HashMap;

pub(super) struct Probes {
    limit: usize,
    checked: BTreeMap<Id, bool>,
    rules: Vec<Relation>,
    readers: HashMap<Id, Vec<usize>>,
    values: Vec<Option<Word>>,
    trail: Vec<Id>,
}

impl Probes {
    pub(super) fn new(
        s: &State,
        equations: &[Equation],
        limit: usize,
        left: &mut usize,
    ) -> Option<Self> {
        *left = left.saturating_sub(s.heap.len() + s.delayed.len());
        if *left == 0 {
            return None;
        }
        let values = s
            .heap
            .iter()
            .map(|t| if let Term::Num(n) = t { Some(*n) } else { None })
            .collect();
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
            checked: BTreeMap::new(),
            rules,
            readers,
            values,
            trail: Vec::new(),
        })
    }

    pub(super) fn excludes(&mut self, s: &State, p: &mut Pool, id: Id, left: &mut usize) -> bool {
        if let Some(&answer) = self.checked.get(&id) {
            return answer;
        }
        *left = left.saturating_sub(1);
        if *left == 0 {
            return false;
        }
        let mark = p.mark();
        self.values[id] = Some(zero());
        self.trail.push(id);
        let answer = self.conflict(s, p, left);
        for i in self.trail.drain(..) {
            self.values[i] = None;
        }
        p.rewind(mark);
        self.checked.insert(id, answer);
        answer
    }

    // Only a newly supplied reader can advance a suspended equation.
    // A slot enters the queue at most once for this hypothesis.
    fn conflict(&mut self, s: &State, p: &mut Pool, left: &mut usize) -> bool {
        let mut head = 0;
        while head < self.trail.len() {
            let slot = self.trail[head];
            head += 1;
            let Some(indices) = self.readers.get(&slot) else {
                continue;
            };
            'visit: for &i in indices {
                *left = left.saturating_sub(1);
                if *left == 0 {
                    return false;
                }
                let rule = self.rules[i];
                let Relation::Define(e) = rule else {
                    let mut arguments = [zero(); 3];
                    for (&id, v) in rule.ports().iter().zip(&mut arguments) {
                        let Some(value) = self.values[s.get(id)] else {
                            continue 'visit;
                        };
                        *v = value;
                    }
                    if !rule.holds(p, arguments) {
                        return true;
                    }
                    continue;
                };
                let [x, y, z] = e.ports;
                let (target, n) = match (e.op, self.values[x], self.values[y], self.values[z]) {
                    (op, Some(a), Some(b), _) => (z, op.eval(p, a, b)),
                    (Op::Mul, Some(a), _, _) | (Op::Mul, _, Some(a), _) if a == zero() => {
                        (z, zero())
                    }
                    (Op::Add, Some(a), _, Some(c)) => (y, Op::Sub.eval(p, c, a)),
                    (Op::Add, _, Some(b), Some(c)) => (x, Op::Sub.eval(p, c, b)),
                    (Op::Sub, Some(a), _, Some(c)) => (y, Op::Sub.eval(p, a, c)),
                    (Op::Sub, _, Some(b), Some(c)) => (x, Op::Add.eval(p, b, c)),
                    _ => continue,
                };
                if !Domain::fits(p, n, self.limit) {
                    return false;
                }
                match self.values[target] {
                    Some(prior) if prior != n => return true,
                    Some(_) => (),
                    None => {
                        self.values[target] = Some(n);
                        self.trail.push(target);
                    }
                }
            }
        }
        false
    }
}
