//! A saturated data elimination cannot match a distinct rigid head
//! without exposing a registered constructor at its subject.
use super::{Argument, Choice, Goal, Id, Kernel, Pool, Program, Query, State, Step, Term};
use crate::frontend::{Reduction, View};

fn pay(left: &mut usize, n: usize) -> Option<()> {
    *left = left.checked_sub(n)?;
    Some(())
}

fn split_facts(
    k: &mut Kernel,
    left: &mut usize,
    select: impl FnOnce(&mut Kernel) -> Result<Option<Choice>, String>,
) -> Option<Step> {
    let mut step = Step::Wait;
    let result = k.trial(left, |k| {
        if let Some(choice) = select(k)? {
            step = Step::Choose(choice);
        }
        Ok(String::new())
    });
    if *left == 0 {
        return None;
    }
    Some(match result {
        Ok(_) => step,
        Err(e) => Step::Error(e),
    })
}

impl State {
    pub(super) fn assign_constructor(&mut self, wire: Id, name: &str) {
        let value = self.push(Term::Call(name.into(), Vec::new()));
        self.goals.push(Goal::Equal(wire, value));
    }
    fn root(&self, mut id: Id, left: &mut usize) -> Option<Id> {
        pay(left, 1)?;
        self.resolve_operands(std::slice::from_mut(&mut id), left)
            .then_some(id)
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

    // Look through shared representatives only after ordinary search has
    // failed to ground the evidence. Choosing a value closes every linked
    // occurrence without editing the caller's proof spine.
    pub(super) fn split_evidence(
        &self,
        k: &mut Kernel,
        prog: &Program,
        q: &Query,
        left: &mut usize,
    ) -> Option<Step> {
        for instance in &self.proofs {
            pay(left, 1)?;
            for (field, &arg) in instance.args.iter().enumerate() {
                pay(left, 1)?;
                let (Argument::Explicit(slot) | Argument::Implicit(slot)) = arg else {
                    continue;
                };
                let wire = self.root(slot, left)?;
                if matches!(self.heap[wire], Term::Free) {
                    return split_facts(k, left, |k| {
                        Ok(
                            crate::relational::erased_facts(k, prog, q, &instance.name, field)?
                                .map(|rules| Choice::Evidence { wire, rules }),
                        )
                    });
                }
            }
        }
        Some(Step::Wait)
    }

    // Only inspect the opposing fields once, at a prospective split.
    // A pending result can have acquired a numeral through another premise.
    fn needs_number(&self, out: Id, left: &mut usize) -> Option<bool> {
        for &job in &self.delayed {
            pay(left, 1)?;
            let Goal::Equal(a, b) = job else { continue };
            let (a, b) = (self.root(a, left)?, self.root(b, left)?);
            if (a == out && matches!(self.heap[b], Term::Num(_) | Term::Integer(_)))
                || (b == out && matches!(self.heap[a], Term::Num(_) | Term::Integer(_)))
            {
                return Some(true);
            }
        }
        Some(false)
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
            let demands = match g {
                Goal::Equal(a, b) => [Some((a, Some(b))), Some((b, Some(a)))],
                // A guard requires a numeral. A named field can also
                // match an elimination stuck on an opaque inhabitant.
                Goal::Number(_, call) | Goal::FieldValue(_, call) => [Some((call, None)), None],
                Goal::Operand(i) => {
                    let Term::Call(_, args) = &self.heap[i] else {
                        continue;
                    };
                    [Some((args[0], None)), None]
                }
                _ => continue,
            };
            for (term, target) in demands.into_iter().flatten() {
                let Some((wire, elim)) = self.demand(prog, term, left)? else {
                    continue;
                };
                if let Some(target) = target {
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
                }
                // Require every registered position exactly once. Missing
                // or private cases and constructors with payloads cannot
                // justify narrowing the domain to the observed names.
                let mut rules = Vec::new();
                let mut remaining = 0;
                for (i, c) in prog.clauses.iter().enumerate() {
                    pay(left, 1)?;
                    let Some(name) = &c.constructor else { continue };
                    if !c.spine.is_empty() || !q.in_scope(name) {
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
                    }
                    if remaining == 0 {
                        break;
                    }
                }
                if rules.is_empty() || remaining != 0 {
                    return Some(Step::Wait);
                }
                let field = match g {
                    Goal::FieldValue(out, _) => Some(out),
                    Goal::Operand(_) => Some(self.root(term, left)?),
                    _ => None,
                };
                if let Some(out) = field {
                    if !self.needs_number(out, left)? {
                        // A neutral result can match another neutral or a
                        // method body. Require the same coverage as for a
                        // free proof argument, including opaque facts.
                        return split_facts(k, left, |k| {
                            let domain = k.lookup(&prog.clauses[rules[0]].name)?;
                            Ok(crate::relational::nullary_facts(k, prog, q, domain)?
                                .map(|rules| Choice::Constructor { wire, rules }))
                        });
                    }
                }
                return Some(Step::Choose(Choice::Constructor { wire, rules }));
            }
        }
        Some(Step::Wait)
    }
}
