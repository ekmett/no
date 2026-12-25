//! A saturated data elimination cannot match a distinct rigid head
//! without exposing a registered constructor at its subject.
use super::{Choice, Goal, Id, Kernel, Pool, Program, Query, State, Step, Term};
use crate::frontend::{Reduction, View};

fn pay(left: &mut usize, n: usize) -> Option<()> {
    *left = left.checked_sub(n)?;
    Some(())
}

impl State {
    pub(super) fn assign_constructor(&mut self, wire: Id, name: &str) {
        let value = self.push(Term::Call(name.into(), Vec::new()));
        self.goals.push(Goal::Equal(wire, value));
    }
    fn root(&self, mut id: Id, left: &mut usize) -> Option<Id> {
        loop {
            pay(left, 1)?;
            match self.heap[id] {
                Term::Link(j) => id = j,
                _ => return Some(id),
            }
        }
    }
    // Follow identities and demanded subjects. Each hop preserves
    // the necessity of computing a constructor to reach the target.
    fn demand(&self, prog: &Program, mut id: Id, left: &mut usize) -> Option<Option<(Id, Id)>> {
        let mut found = None;
        loop {
            id = self.root(id, left)?;
            match &self.heap[id] {
                Term::Free => return Some(found.map(|elim| (id, elim))),
                Term::Call(f, args) => match prog.view(f, args.len()) {
                    Some(View::Subject { eliminator, slot }) => {
                        found = Some(*eliminator);
                        id = args[*slot];
                    }
                    Some(View::Argument(i)) => id = args[*i],
                    _ => return Some(None),
                },
                _ => return Some(None),
            }
        }
    }

    pub(super) fn split_subject(
        &self,
        k: &mut Kernel,
        p: &mut Pool,
        prog: &Program,
        q: &Query,
        left: &mut usize,
    ) -> Option<Step> {
        for &g in &self.delayed {
            pay(left, 1)?;
            let Goal::Equal(a, b) = g else { continue };
            for (term, target) in [(a, b), (b, a)] {
                let Some((wire, elim)) = self.demand(prog, term, left)? else {
                    continue;
                };
                let target = self.root(target, left)?;
                match &self.heap[target] {
                    Term::Num(_) | Term::Nil(_) | Term::Cons(..) => (),
                    Term::Call(name, _) if prog.rigid_head(name).is_some() => (),
                    // The original comparison could have stopped at an
                    // open operand before reaching a closed opposing alias.
                    Term::Call(..) => {
                        let mark = p.mark();
                        let test =
                            prog.expose(k, p, &self.heap, &self.indices, [target, term], left);
                        p.rewind(mark);
                        match test {
                            Ok(Reduction::Structure(_)) => (),
                            Ok(_) => continue,
                            Err(_) if *left == 0 => return None,
                            Err(e) => return Some(Step::Error(e)),
                        }
                    }
                    _ => continue,
                }
                // Require every registered position exactly once. Missing
                // or private cases and constructors with payloads cannot
                // justify narrowing the domain to the observed names.
                let mut rules = Vec::new();
                let mut remaining = 0;
                for (i, c) in prog.clauses.iter().enumerate() {
                    pay(left, 1)?;
                    let Some(name) = &c.constructor else { continue };
                    if !c.head.is_empty() || !c.spine.is_empty() || !q.in_scope(name) {
                        continue;
                    }
                    let Some((index, count)) = k.nullary_method(elim, name) else {
                        continue;
                    };
                    if rules.is_empty() {
                        pay(left, count)?;
                        rules.resize(count, usize::MAX);
                        remaining = count;
                    }
                    if rules[index] == usize::MAX {
                        rules[index] = i;
                        remaining -= 1;
                        if remaining == 0 {
                            return Some(Step::Choose(Choice::Constructor { wire, rules }));
                        }
                    }
                }
                return Some(Step::Wait);
            }
        }
        Some(Step::Wait)
    }
}
