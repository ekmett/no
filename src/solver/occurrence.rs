//! A syntactic occurrence under a definition need not be a cycle.
//! Retry the comparison after reducing the first definition on a path.
//! Never edit the caller or the proof spine.
use super::{arithmetic, Goal, Id, ListIndex, Pool, Program, State, Step, Term};

impl State {
    pub(super) fn binding(
        &mut self,
        a: Id,
        b: Id,
        p: &mut Pool,
        prog: &Program,
        left: &mut usize,
    ) -> Step {
        let (wire, term) = if self.free(a) { (a, b) } else { (b, a) };
        match &self.heap[term] {
            Term::Call(name, args)
                if !args.is_empty() && arithmetic(name, args.len()).is_none() => {}
            Term::Cons(..) | Term::Nil(..) => (),
            _ => return self.structural_equal(a, b, p),
        }
        // A tree cannot have more visits than there are heap slots.
        // Only sharing or a real occurrence needs a predecessor table.
        if !self.may_occur(wire, term, self.heap.len()) {
            return self.link(wire, term);
        }
        match self.occurrence(wire, term, prog, left) {
            Ok(None) => self.link(wire, term),
            Ok(Some(new)) => {
                self.goals.push(Goal::Equal(wire, new));
                Step::Done
            }
            Err(Step::Exhausted) => {
                *left = 0;
                Step::Exhausted
            }
            Err(step) => step,
        }
    }

    fn occurrence(
        &mut self,
        wire: Id,
        term: Id,
        prog: &Program,
        left: &mut usize,
    ) -> Result<Option<Id>, Step> {
        use crate::frontend::View;
        use std::collections::HashMap;
        // One predecessor per reachable node, including links. Repeated
        // arguments must not unfold a shared graph into a tree.
        let mut parents = HashMap::new();
        let mut todo = vec![(term, term)];
        let mut path = Vec::new();
        while let Some((parent, id)) = todo.pop() {
            *left = left.checked_sub(1).ok_or(Step::Exhausted)?;
            let std::collections::hash_map::Entry::Vacant(entry) = parents.entry(id) else {
                continue;
            };
            entry.insert(parent);
            if id == wire {
                let mut node = wire;
                while node != term {
                    let parent = parents[&node];
                    path.push((parent, node));
                    node = parent;
                }
                break;
            }
            if let Term::Call(_, args) | Term::Apply(_, args) = &self.heap[id] {
                *left = left.checked_sub(args.len()).ok_or(Step::Exhausted)?;
            }
            self.children(id, |child| todo.push((id, child)));
        }
        if path.is_empty() {
            return Ok(None);
        }
        // A rigid constructor path cannot lose the occurrence. The
        // outermost uncertain step must be resolved first.
        let n = path
            .iter()
            .rposition(|&(id, _)| match &self.heap[id] {
                Term::Call(f, _) => prog.rigid_head(f).is_none(),
                Term::Apply(..) => true,
                _ => false,
            })
            .ok_or(Step::Fail)?;
        let id = path[n].0;
        let Term::Call(name, args) = &self.heap[id] else {
            return Err(Step::Wait);
        };
        let view = prog.view(name, args.len()).ok_or(Step::Wait)?;
        if id == term {
            // The enclosing equality handles root redexes.
            return Err(Step::Fail);
        }
        let mut value = match view {
            View::Argument(i) => args[*i],
            View::Structure(shape) => {
                let mark = (self.heap.len(), self.indices.len());
                let root = shape
                    .instantiate(id, &mut self.heap, &mut self.indices, left)
                    .ok_or(Step::Exhausted)?;
                if self.heap[mark.0..]
                    .iter()
                    .any(|t| matches!(t, Term::Pending))
                {
                    // This child could still contain the wire. Suspend
                    // the original equation without retaining trial slots.
                    self.heap.truncate(mark.0);
                    self.indices.truncate(mark.1);
                    return Err(Step::Wait);
                }
                root
            }
            _ => return Err(Step::Wait),
        };
        for &(id, edge) in &path[n + 1..] {
            let replace = |x| if x == edge { value } else { x };
            // The copy is a fresh binding. An explicit list's old
            // presentation still refers to the original recursive input.
            let index = |ty: ListIndex| match ty.slot() {
                Some(ty) => ListIndex::Checked(replace(ty)),
                None => ty,
            };
            let term = match &self.heap[id] {
                Term::Link(_) => continue,
                Term::Dictionary(d) => Term::Dictionary(d.map(replace)),
                Term::Call(f, args) => {
                    Term::Call(f.clone(), args.iter().copied().map(replace).collect())
                }
                Term::Cons(ty, h, t) => Term::Cons(index(*ty), replace(*h), replace(*t)),
                Term::Nil(ty) => Term::Nil(index(*ty)),
                _ => unreachable!(),
            };
            value = self.push(term);
            if let Some(index) = self.head_index(id) {
                self.indices.push((value, index));
            }
        }
        Ok(Some(value))
    }
}

#[test]
fn shared_occurrences_and_suspended_reductions() -> Result<(), String> {
    let mut k = crate::lf::Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "c : type\n\
        a : c\n\
        pair : c -> c -> c\n\
        box : c -> c\n\
        hide : (c -> c) -> c\n\
        f : c -> c = x => hide (y => x)\n\
        same : c -> c -> type\n\
        ok : same X X\n\
        %query same X (box (f X))",
    )?;
    parser.run(&mut k, false)?;
    let prog = &parser.program;
    let q = &prog.queries[0];
    let mut s = State {
        heap: q.instantiate().0,
        ..State::default()
    };
    let Term::Call(_, args) = &s.heap[q.root] else {
        unreachable!()
    };
    let (wire, term) = (args[0], args[1]);
    let mut p = k.pool().clone();
    let mut left = 1_000;
    let before = s.heap.clone();
    for _ in 0..2 {
        assert!(matches!(
            s.equal(wire, term, &mut p, Some((prog, &mut left))),
            Step::Wait
        ));
        assert!(s.heap == before && s.indices.is_empty() && s.goals.is_empty());
    }
    let mut t = s.push(Term::Call("a".into(), vec![]));
    for _ in 0..48 {
        t = s.push(Term::Call("pair".into(), vec![t, t]));
    }
    assert!(matches!(
        s.equal(wire, t, &mut p, Some((prog, &mut 2))),
        Step::Exhausted
    ));
    assert!(s.free(wire));
    assert!(matches!(
        s.equal(wire, t, &mut p, Some((prog, &mut left))),
        Step::Done
    ));
    assert_eq!(s.get(wire), t);
    Ok(())
}
