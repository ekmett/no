//! A sufficient model at a stalled ordinary first-answer leaf. Read every
//! original obligation before assigning distinct fresh naturals. Admission
//! is read-only. Jobs and siblings share the remaining search steps.
use super::{
    builtin, zero, Aggregate, Argument, Element, Goal, Id, Pool, Program, Query, State, Step, Term,
    Word,
};
use crate::number::Digits;
use std::collections::HashSet;

pub(super) struct Scan<'a> {
    state: &'a State,
    left: &'a mut usize,
    high: Word,
    width: usize,
}

impl<'a> Scan<'a> {
    pub(super) fn new(state: &'a State, left: &'a mut usize) -> Self {
        Self {
            state,
            left,
            high: zero(),
            width: 1,
        }
    }

    pub(super) fn pay(&mut self, n: usize) -> Option<()> {
        *self.left = self.left.checked_sub(n)?;
        Some(())
    }

    pub(super) fn root(&mut self, mut id: Id) -> Option<Id> {
        loop {
            self.pay(1)?;
            match self.state.heap[id] {
                Term::Link(next) => id = next,
                _ => return Some(id),
            }
        }
    }

    // Charge in Word-sized blocks. Compare equal widths only, so one
    // enormous pin doesn't cause a large copy for every small literal.
    fn include(&mut self, p: &Pool, value: Word) -> Option<()> {
        if p.negative(value) {
            return None;
        }
        let width = match p.digits(value) {
            Digits::Inline(_) => 1,
            Digits::Pooled(xs) => xs.len().div_ceil(8),
        };
        if width == self.width {
            self.pay(width)?;
        }
        if width > self.width || width == self.width && p.less(self.high, value) {
            self.high = value;
            self.width = width;
        }
        Some(())
    }

    // Every public and hidden argument must close with just these roots.
    // Traverse shared tails and links as graph nodes. No evaluation here:
    // actual groundness and LF checking still follow ordinary replay.
    pub(super) fn closed(&mut self, q: &Query, mut seen: HashSet<Id>) -> Option<()> {
        self.pay(1 + q.inputs().len())?;
        let mut todo = vec![q.root];
        todo.extend_from_slice(q.inputs());
        for proof in &self.state.proofs {
            self.pay(1 + proof.args.len())?;
            for arg in &proof.args {
                if let Argument::Implicit(x) | Argument::Explicit(x) = *arg {
                    todo.push(x);
                }
            }
        }
        while let Some(i) = todo.pop() {
            self.pay(1)?;
            if !seen.insert(i) {
                continue;
            }
            match &self.state.heap[i] {
                Term::Link(x) => todo.push(*x),
                Term::Num(_) => (),
                Term::Call(_, args) => {
                    self.pay(args.len())?;
                    todo.extend_from_slice(args);
                }
                Term::Cons(index, h, t) => {
                    todo.extend(index.slot());
                    todo.extend([*h, *t]);
                }
                Term::Nil(index) => todo.extend(index.slot()),
                _ => return None,
            }
        }
        Some(())
    }
}

pub(super) fn propose(
    s: &State,
    prog: &Program,
    q: &Query,
    p: &Pool,
    left: &mut usize,
) -> Option<Step> {
    let mut scan = Scan::new(s, left);
    // Each entered frame records at most one constructor. In particular
    // text proof output may have entered a search-only rule.
    if s.plans.is_some() || s.calls.len() != s.proofs.len() {
        return None;
    }
    scan.pay(1)?;
    // An open structural output cannot be supplied by a natural. Reject
    // it before building sets or traversing the hidden proof arguments.
    let Term::Call(name, args) = &s.heap[scan.root(q.root)?] else {
        return None;
    };
    for (i, &x) in args.iter().enumerate() {
        if matches!(s.heap[scan.root(x)?], Term::Free) {
            scan.pay(name.len())?;
            if matches!(prog.domain(name,i), Element::Atom(n,ty) if n != 0 || ty != crate::lf::NAT)
            {
                return None;
            }
        }
    }
    let mut roots = Vec::new();
    let mut members = HashSet::new();
    let mut guards = Vec::new();
    for &job in &s.delayed {
        scan.pay(1)?;
        let Goal::Run(i) = job else { return None };
        let Term::Call(name, args) = &s.heap[scan.root(i)?] else {
            return None;
        };
        // At this fixed point State::call has already checked each
        // suspension for duplicate pins and excess occurrences per root.
        let mut list = match prog.aggregate(name, args.len()) {
            Some(Aggregate::AllDifferent) => args[0],
            Some(Aggregate::AtMost) if matches!(s.heap[scan.root(args[0])?], Term::Num(_)) => {
                args[1]
            }
            _ => {
                let id = match (name.as_str(), args.as_slice()) {
                    (builtin::NATURAL, &[x]) => scan.root(x)?,
                    ("lt" | "ne", &[x, y]) => {
                        let a = scan.root(x)?;
                        let b = scan.root(y)?;
                        let (id, w) = match (&s.heap[a], &s.heap[b]) {
                            (Term::Num(w), Term::Free) => (b, *w),
                            (Term::Free, Term::Num(w)) if name == "ne" => (a, *w),
                            _ => return None,
                        };
                        scan.include(p, w)?;
                        id
                    }
                    _ => return None,
                };
                guards.push(id);
                continue;
            }
        };
        loop {
            let (x, t) = match s.heap[scan.root(list)?] {
                Term::Nil(_) => break,
                Term::Cons(_, x, t) => (x, t),
                _ => return None,
            };
            list = t;
            let id = scan.root(x)?;
            match s.heap[id] {
                Term::Free => {
                    if members.insert(id) {
                        roots.push(id);
                    }
                }
                Term::Num(w) => scan.include(p, w)?,
                _ => return None,
            }
        }
    }
    scan.pay(guards.len())?;
    if roots.is_empty()
        || !guards.iter().all(|id| members.contains(id))
        || !super::within_limits(s.heap.len() + roots.len(), 0)
    {
        return None;
    }
    scan.closed(q, members)?;
    // Reserve the trail's agenda copy and all successors before allocating
    // any numbers. At most one block of carry for a heap-sized run.
    scan.pay(s.delayed.len())?;
    scan.pay(roots.len().checked_mul(scan.width + 1)?)?;
    Some(Step::Complete(scan.high, roots))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::{solve, Kernel, Output};

    #[test]
    fn admission_debits_one_balance_without_mutating_the_store() {
        let mut prog = Program::default();
        prog.aggregates.push(Aggregate::AllDifferent);
        let mut p = Pool::new();
        let mut s = State::default();
        let x = s.push(Term::Free);
        let mut y = x;
        for _ in 0..32 {
            y = s.push(Term::Link(y));
        }
        let n = p.integer(&"9".repeat(300));
        let a = s.push(Term::Num(n));
        let xs = s.cons(vec![a, y]);
        let goal = s.push(Term::Call("allDifferent".into(), vec![xs]));
        s.delayed.push(Goal::Run(goal));
        let q = Query::new(s.heap.clone(), vec![], goal, false);
        let mark = p.mark();
        let mut budget = usize::MAX;
        let Some(Step::Complete(top, ids)) = propose(&s, &prog, &q, &p, &mut budget) else {
            panic!("expected a completion");
        };
        assert!(top == n && ids == [x]);
        let cost = usize::MAX - budget;
        assert!(cost > y - x);
        let mut left = cost * 2 - 1;
        assert!(propose(&s, &prog, &q, &p, &mut left).is_some());
        assert!(propose(&s, &prog, &q, &p, &mut left).is_none());
        assert!(left < cost - 1);
        assert!(s.heap == q.nodes && s.goals.is_empty() && s.delayed.len() == 1);
        assert_eq!(p.mark(), mark);
    }

    #[test]
    fn interrupted_replay_keeps_the_numeric_prefix() {
        let pin = "9".repeat(100);
        let source = format!("%use constraints. %query atMost 2 [X,X,{pin},{pin}].");
        let mut k = Kernel::new(1_000_000);
        let mut parser = crate::discovery::parser(&source).unwrap();
        parser.run(&mut k, false).unwrap();
        let mut prog = parser.into_program().0;
        crate::jit::specialize(&mut prog, &mut k, false).unwrap();
        let mut p = k.pool().clone();
        let mark = p.mark();
        let mut search = |fuel: &mut usize| {
            let result = solve(
                &prog,
                &prog.queries[0],
                &mut p,
                false,
                Output::Checked(&mut k),
                fuel,
            )
            .unwrap();
            assert_eq!(p.mark(), mark);
            result
        };
        let mut left = 1_000_000;
        let answer = search(&mut left);
        assert!(answer.starts_with("atMost 2 ["));
        let mut short = 1_000_000 - left - 1;
        assert_eq!(search(&mut short), "budget_exhausted\n");
        assert_eq!(search(&mut 1_000_000), answer);
    }
}
