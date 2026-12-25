//! Replay an immutable segment of checked syntax after a new set of
//! independent, namespaced declarations. No public artifact contains a
//! segment or can supply its boundaries.
use super::{Binder, Id, Kernel, Mark, Node};
use std::collections::BTreeMap;

// Disjoint checked source intervals, in old arena order even when the
// import traversal now visits independent branches in another order.
#[derive(Default)]
struct Moves(BTreeMap<usize, (usize, usize)>);

impl Moves {
    fn record(&mut self, old: usize, end: usize, new: usize) {
        if old < end {
            self.0.insert(old, (end, new));
        }
    }

    fn shift(&self, id: usize, shared: usize, old: usize, end: usize, new: usize) -> Option<usize> {
        if id < shared {
            return Some(id);
        }
        if id >= old {
            return (id < end).then(|| new + (id - old));
        }
        // A cold or missing module leaves a hole. Check both endpoints
        // even if an unrelated destination happens to reuse the same id.
        let (&lo, &(hi, dest)) = self.0.range(..=id).next_back()?;
        (id < hi).then(|| dest + (id - lo))
    }
}

// Local to a single fork. Never a source of names or visibility.
pub(crate) struct Relocation {
    shared: Mark,
    nodes: Moves,
    names: Moves,
}

impl Relocation {
    pub(crate) fn new(shared: Mark) -> Self {
        Self {
            shared,
            nodes: Moves::default(),
            names: Moves::default(),
        }
    }
}

impl Kernel {
    pub(crate) fn relocate(
        &mut self,
        old: &Kernel,
        moved: &mut Relocation,
        before: Mark,
        after: Mark,
        objects: impl Iterator<Item = Id>,
    ) -> Option<Vec<Id>> {
        let start = self.mark();
        // Keep the boundary itself on the ordinary path. The stored
        // charge counts ticks but does not say whether the checker also
        // required nonzero fuel immediately after its last tick.
        let cost = before.fuel.checked_sub(after.fuel)?;
        if start.fuel <= cost || start.signed != before.signed || start.implicit != before.implicit
        {
            return None;
        }
        let id = |i| {
            moved.nodes.shift(
                i,
                moved.shared.nodes,
                before.nodes,
                after.nodes,
                start.nodes,
            )
        };
        let name = |i| {
            moved.names.shift(
                i,
                moved.shared.names,
                before.names,
                after.names,
                start.names,
            )
        };
        let result = (|| {
            self.names
                .extend_from_slice(&old.names[before.names..after.names]);
            for mut node in old.nodes[before.nodes..after.nodes].iter().copied() {
                self.check_budget().ok()?;
                // Binder names are arena addresses. De Bruijn indices are local.
                match &mut node {
                    Node::Symbol(i) | Node::Lam(i, _) | Node::Pi(_, _, _, Binder::Named(i)) => {
                        *i = name(*i)?;
                    }
                    Node::Num(n) | Node::Integer(n) => *n = self.pool.import(&old.pool, *n),
                    Node::Kind
                    | Node::Type
                    | Node::Const
                    | Node::Var(_)
                    | Node::Decide
                    | Node::Pi(..)
                    | Node::App(..)
                    | Node::With(..)
                    | Node::Pair(..)
                    | Node::Proj(..)
                    | Node::Inj(..)
                    | Node::Cases(..)
                    | Node::Not(_)
                    | Node::Counter(..)
                    | Node::Unpack(..)
                    | Node::Cut(..) => (),
                }
                let mut index = 0;
                while let Some((child, _)) = node.child(index) {
                    *child = id(*child)?;
                    index += 1;
                }
                self.push(node);
            }
            for prior in &old.decls[before.declarations..after.declarations] {
                let mut d = prior.clone();
                d.id = id(d.id)?;
                d.ty = id(d.ty)?;
                if let Some(body) = &mut d.body {
                    *body = id(*body)?;
                }
                if self.declared(&d.name) {
                    return None;
                }
                self.globals.insert(d.name.clone(), d.id);
                self.decls.push(d);
            }
            let moved = objects.map(id).collect::<Option<Vec<_>>>()?;
            self.has_implicits = after.implicit;
            self.signed = after.signed;
            self.fuel -= cost;
            self.check_budget().ok()?;
            Some(moved)
        })();
        // Publish both intervals only after the last cancellation check.
        if result.is_some() {
            moved.nodes.record(before.nodes, after.nodes, start.nodes);
            moved.names.record(before.names, after.names, start.names);
        } else {
            self.rewind(start);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{lf::Interrupt, lf_parse::Parser};

    #[test]
    fn cancelled_copy_keeps_only_committed_ranges() {
        let mut source = Kernel::new(100_000);
        let shared = source.mark();
        Parser::new("oneMore : nat -> nat = x => add x 1.")
            .unwrap()
            .run(&mut source, false)
            .unwrap();
        let first = source.mark();
        Parser::new(&format!(
            "carry : nat -> nat = n => oneMore n. answer = carry {}.",
            "9".repeat(90)
        ))
        .unwrap()
        .run(&mut source, false)
        .unwrap();
        let answer = source.lookup("answer").unwrap();
        let stop = Interrupt::default();
        let mut k = source.fork_at(shared, Some(&stop));
        Parser::new("pad = 3.").unwrap().run(&mut k, false).unwrap();
        let mut moved = Relocation::new(shared);
        k.relocate(&source, &mut moved, shared, first, std::iter::empty())
            .unwrap();
        let start = k.mark();
        let committed = (moved.nodes.0.clone(), moved.names.0.clone());
        // Object remapping follows the last copied declaration. Trigger
        // cancellation there, with a pooled literal already imported.
        let objects = std::iter::once_with(|| {
            stop.cancel();
            answer
        });
        assert!(k
            .relocate(&source, &mut moved, first, source.mark(), objects)
            .is_none());
        assert!(stop.cancelled());
        let now = k.mark();
        assert_eq!(
            (now.nodes, now.names, now.values, now.fuel),
            (start.nodes, start.names, start.values, start.fuel)
        );
        assert!(k.lookup("answer").is_err() && k.lookup("oneMore").is_ok());
        assert_eq!((moved.nodes.0, moved.names.0), committed);
    }
}
