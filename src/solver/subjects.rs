//! A demanded data subject splits by constructor position. A missing
//! proof argument uses named declarations and ordinary premise choices.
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

fn split_operand(
    k: &mut Kernel,
    prog: &Program,
    q: &Query,
    wire: Id,
    domain: Id,
    left: &mut usize,
) -> Option<Step> {
    split_facts(k, left, |k| {
        Ok(crate::relational::nullary_facts(k, prog, q, domain)?
            .map(|rules| Choice::Constructor { wire, rules }))
    })
}

impl State {
    pub(super) fn assign_constructor(&mut self, wire: Id, name: &str, args: Vec<Id>) {
        let value = self.push(Term::Call(name.into(), args));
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

    // Ordinary clause entry records an arrow-only proof in preorder.
    // Read it backwards so each premise already has a value. Match by
    // goal identity and charge every occurrence, even for repeated types.
    pub(super) fn build_witness(
        &mut self,
        wire: Id,
        start: usize,
        left: &mut usize,
    ) -> Option<Step> {
        self.pending_proofs = None;
        if !self.delayed.is_empty() {
            return Some(Step::Wait);
        }
        let mark = self.heap.len();
        let mut ready = Vec::new();
        'proof: for i in (start..self.proofs.len()).rev() {
            let instance = &self.proofs[i];
            pay(left, 1 + instance.args.len())?;
            let mut args = Vec::with_capacity(instance.args.len());
            for arg in &instance.args {
                let Some((goal, value)) = ready.pop() else {
                    break 'proof;
                };
                if !matches!(arg,Argument::Premise(g) if *g==goal) {
                    break 'proof;
                }
                args.push(value);
            }
            if i == start {
                if !ready.is_empty() {
                    break;
                }
                self.assign_constructor(wire, &instance.name.clone(), args);
                return Some(Step::Done);
            }
            ready.push((instance.goal, self.heap.len()));
            self.heap.push(Term::Call(instance.name.clone(), args));
        }
        self.heap.truncate(mark);
        Some(Step::Wait)
    }

    // The same wire can occur under several premises as well as in the
    // goal. Start the extra proof at its deepest readback occurrence.
    fn witness_depth(&self, q: &Query, wire: Id, left: &mut usize) -> Option<usize> {
        use std::collections::HashMap;
        let mut goals = HashMap::from([(q.root, 0usize)]);
        let mut todo = vec![(q.root, 0usize)];
        for proof in &self.proofs {
            pay(left, 1)?;
            let Some(&depth) = goals.get(&proof.goal) else {
                continue;
            };
            pay(left, proof.args.len())?;
            for arg in &proof.args {
                match *arg {
                    Argument::Premise(g) => {
                        goals.insert(g, depth + 1);
                    }
                    Argument::Explicit(v) | Argument::Implicit(v) => todo.push((v, depth + 1)),
                    Argument::Decide => (),
                }
            }
        }
        let mut seen = HashMap::new();
        while let Some((slot, depth)) = todo.pop() {
            let id = self.root(slot, left)?;
            if seen.get(&id).is_some_and(|d| *d >= depth) {
                continue;
            }
            seen.insert(id, depth);
            match &self.heap[self.presentation(id)] {
                Term::Call(_, args) => {
                    pay(left, args.len())?;
                    todo.extend(args.iter().map(|&x| (x, depth + 1)));
                }
                Term::Cons(_, x, xs) => {
                    todo.push((*x, depth + 1));
                    todo.push((*xs, depth));
                }
                _ => (),
            }
        }
        Some(seen.get(&wire).copied().unwrap_or(1))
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
        mut pending: Option<&mut super::Callbacks>,
    ) -> Option<Step> {
        for instance in &self.proofs {
            pay(left, 1)?;
            for (field, &arg) in instance.args.iter().enumerate() {
                pay(left, 1)?;
                let slot = match arg {
                    Argument::Explicit(i) | Argument::Implicit(i) => i,
                    Argument::Premise(i) if matches!(self.heap[i], Term::Pending) => i,
                    _ => continue,
                };
                let wire = self.root(slot, left)?;
                if matches!(self.heap[wire], Term::Free) || matches!(arg, Argument::Premise(_)) {
                    let mut step = if matches!(arg, Argument::Premise(_)) {
                        Step::Wait
                    } else {
                        split_facts(k, left, |k| {
                            Ok(
                                crate::relational::erased_facts(k, prog, q, &instance.name, field)?
                                    .map(|arms| Choice::Evidence {
                                        wire,
                                        rules: arms.rules,
                                        pending: (!arms.pending.is_empty())
                                            .then(|| arms.pending.into()),
                                        depth: 1,
                                    }),
                            )
                        })?
                    };
                    // A still-free operand may require a function value.
                    // Finish every ordinary split before trying those slots.
                    if matches!(step, Step::Wait) && wire == slot {
                        if let Some(fields) = pending.as_deref_mut() {
                            if fields.insert(slot, String::new()).is_none() {
                                continue;
                            }
                            fields.clear();
                            return Some(Step::Wait);
                        }
                    }
                    if let Step::Choose(Choice::Evidence { depth, rules, .. }) = &mut step {
                        if rules.iter().any(|&r| !prog.clauses[r].spine.is_empty()) {
                            *depth = self.witness_depth(q, wire, left)?;
                        }
                    }
                    return Some(step);
                }
            }
        }
        // A constant function can leave an entire data operand
        // undetermined. Only split a checked, closed argument domain
        // with the same complete coverage required for a neutral result.
        for (slot, family) in q.hidden_operands() {
            let wire = self.root(slot, left)?;
            if !matches!(self.heap[wire], Term::Free) {
                continue;
            }
            let Some(domain) = family else { continue };
            return split_operand(k, prog, q, wire, domain, left);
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
                let (wire, elim) = if let Some(found) = self.demand(prog, term, left)? {
                    found
                } else {
                    // A selected branch can now demand a different
                    // wire. The same coverage and target checks apply.
                    let id = self.root(term, left)?;
                    if !prog.deferred(&self.heap[id]) {
                        continue;
                    }
                    match prog.selected_subject(k, p, &self.heap, &self.indices, id, left) {
                        Ok(Some(found)) => found,
                        Ok(None) => continue,
                        Err(_) if *left == 0 => return None,
                        Err(e) => return Some(Step::Error(e)),
                    }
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
        // A case may already know its subject while reading the
        // application still requires a separate, hidden data argument.
        // Preserve the existing subject choices and their order first.
        if q.hidden_operands().next().is_some() {
            for &g in &self.delayed {
                pay(left, 1)?;
                let (Goal::Number(_, call) | Goal::FieldValue(_, call)) = g else {
                    continue;
                };
                let Term::Call(_, args) = &self.heap[call] else {
                    continue;
                };
                for &arg in args {
                    pay(left, 1)?;
                    let Some(domain) = q.hidden_family(arg) else {
                        continue;
                    };
                    let wire = self.root(arg, left)?;
                    if matches!(self.heap[wire], Term::Free) {
                        return split_operand(k, prog, q, wire, domain, left);
                    }
                }
            }
        }
        Some(Step::Wait)
    }
}
