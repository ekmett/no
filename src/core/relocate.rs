//! Replay an immutable segment of checked syntax after a new set of
//! independent, namespaced declarations. No public artifact contains a
//! segment or can supply its boundaries.
use super::{Binder, Id, Kernel, Mark, Node};

// The earlier declarations are either still at the same address or
// outside the stable prefix. Reject all references into the changed gap.
fn shift(id: usize, shared: usize, old: usize, end: usize, new: usize) -> Option<usize> {
    if id < shared {
        Some(id)
    } else if (old..end).contains(&id) {
        Some(new + (id - old))
    } else {
        None
    }
}

impl Kernel {
    pub(crate) fn relocate(
        &mut self,
        old: &Kernel,
        shared: Mark,
        before: Mark,
        after: Mark,
        objects: &[Id],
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
        let id = |i| shift(i, shared.nodes, before.nodes, after.nodes, start.nodes);
        let name = |i| shift(i, shared.names, before.names, after.names, start.names);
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
            let moved = objects
                .iter()
                .copied()
                .map(id)
                .collect::<Option<Vec<_>>>()?;
            self.has_implicits = after.implicit;
            self.signed = after.signed;
            self.fuel -= cost;
            self.check_budget().ok()?;
            Some(moved)
        })();
        if result.is_none() {
            self.rewind(start);
        }
        result
    }
}
