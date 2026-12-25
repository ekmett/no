//! Replay an immutable segment of checked syntax after a new set of
//! independent, namespaced declarations. No public artifact contains a
//! segment or can supply its boundaries.
use super::{Binder, Declaration, Id, Kernel, Mark, Node};
use crate::number::{Digits, Word};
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
    fn record(&mut self, before: Mark, after: Mark, start: Mark) {
        self.nodes.record(before.nodes, after.nodes, start.nodes);
        self.names.record(before.names, after.names, start.names);
    }
}

struct Translation<'a> {
    prior: &'a Relocation,
    from: Mark,
    end: Mark,
    to: Mark,
}

impl Translation<'_> {
    fn id(&self, i: Id) -> Option<Id> {
        self.prior.nodes.shift(
            i,
            self.prior.shared.nodes,
            self.from.nodes,
            self.end.nodes,
            self.to.nodes,
        )
    }

    // Binder names are arena addresses. De Bruijn indices are local.
    // Both a relocation and a comparison traverse exactly these fields.
    #[inline]
    fn node(
        &self,
        n: &mut Node,
        high: &mut usize,
        number: impl FnOnce(Word) -> Option<Word>,
    ) -> Option<()> {
        match n {
            Node::Symbol(i) | Node::Lam(i, _) | Node::Pi(_, _, _, Binder::Named(i)) => {
                *high = (*high).max(*i + 1);
                *i = self.prior.names.shift(
                    *i,
                    self.prior.shared.names,
                    self.from.names,
                    self.end.names,
                    self.to.names,
                )?;
            }
            Node::Num(w) | Node::Integer(w) => *w = number(*w)?,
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
        while let Some((child, _)) = n.child(index) {
            *child = self.id(*child)?;
            index += 1;
        }
        Some(())
    }

    #[inline]
    fn roots(&self, d: &Declaration) -> Option<(Id, Id, Option<Id>)> {
        let body = match d.body {
            Some(i) => Some(self.id(i)?),
            None => None,
        };
        Some((self.id(d.id)?, self.id(d.ty)?, body))
    }
}

impl Kernel {
    // A fresh check may have read a different set of files. It can
    // certify a range only by matching the entire append-only prefix
    // through the last declaration. Later checks do not export syntax.
    pub(crate) fn backdate(
        &self,
        old: &Kernel,
        moved: &mut Relocation,
        (before, after): (Mark, Mark),
        start: Mark,
        objects: impl Iterator<Item = Id>,
        fresh: &[Id],
    ) -> Option<()> {
        if start.implicit != before.implicit
            || start.signed != before.signed
            || self.has_implicits != after.implicit
            || self.signed != after.signed
        {
            return None;
        }
        let was = &old.decls[before.declarations..after.declarations];
        let now = &self.decls[start.declarations..];
        let nodes = was.last().map_or(before.nodes, |d| d.id + 1);
        let stop = now.last().map_or(start.nodes, |d| d.id + 1);
        if was.len() != now.len() || nodes - before.nodes != stop - start.nodes {
            return None;
        }
        let mut end = Mark { nodes, ..after };
        let map = Translation {
            prior: moved,
            from: before,
            end,
            to: start,
        };
        for (a, b) in was.iter().zip(now) {
            self.check_budget().ok()?;
            if a.name != b.name || map.roots(a)? != (b.id, b.ty, b.body) {
                return None;
            }
        }
        let mut high = before.names;
        for (&a, &b) in old.nodes[before.nodes..nodes]
            .iter()
            .zip(&self.nodes[start.nodes..stop])
        {
            self.check_budget().ok()?;
            // Compare signed magnitudes without interning failed candidates.
            // Only after equality can the new pool's word stand for the old.
            let mut translated = a;
            map.node(&mut translated, &mut high, |w| {
                let (Node::Num(v) | Node::Integer(v)) = b else {
                    return None;
                };
                let equal = match (old.pool.digits(w), self.pool.digits(v)) {
                    (Digits::Inline(x), Digits::Inline(y)) => x == y,
                    (Digits::Pooled(x), Digits::Pooled(y)) => {
                        old.pool.negative(w) == self.pool.negative(v) && x == y
                    }
                    _ => false,
                };
                equal.then_some(v)
            })?;
            if translated != b {
                return None;
            }
        }
        for (i, name) in old.names[before.names..high].iter().enumerate() {
            self.check_budget().ok()?;
            if self.names.get(start.names + i)? != name {
                return None;
            }
        }
        if !objects
            .map(|i| map.id(i))
            .eq(fresh.iter().copied().map(Some))
        {
            return None;
        }
        self.check_budget().ok()?;
        end.names = high;
        moved.record(before, end, start);
        Some(())
    }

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
        let map = Translation {
            prior: moved,
            from: before,
            end: after,
            to: start,
        };
        let result = (|| {
            self.names
                .extend_from_slice(&old.names[before.names..after.names]);
            let mut high = before.names;
            for mut node in old.nodes[before.nodes..after.nodes].iter().copied() {
                self.check_budget().ok()?;
                map.node(&mut node, &mut high, |w| {
                    Some(self.pool.import(&old.pool, w))
                })?;
                self.push(node);
            }
            for prior in &old.decls[before.declarations..after.declarations] {
                let (id, ty, body) = map.roots(prior)?;
                let d = Declaration {
                    name: prior.name.clone(),
                    id,
                    ty,
                    body,
                };
                if self.declared(&d.name) {
                    return None;
                }
                self.globals.insert(d.name.clone(), d.id);
                self.decls.push(d);
            }
            let moved = objects.map(|i| map.id(i)).collect::<Option<Vec<_>>>()?;
            self.has_implicits = after.implicit;
            self.signed = after.signed;
            self.fuel -= cost;
            self.check_budget().ok()?;
            Some(moved)
        })();
        // Publish both intervals only after the last cancellation check.
        if result.is_some() {
            moved.record(before, after, start);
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
    fn compare_no_further_than_the_last_checked_declaration() {
        let mut old = Kernel::new(100_000);
        let shared = old.mark();
        let exports = format!(
            "f : pi (1 a : nat). nat. id : nat -> nat = x => x. n = {}.",
            "9".repeat(90)
        );
        Parser::new(&exports).unwrap().run(&mut old, false).unwrap();
        let exported = old.mark();
        Parser::new("%check (x => x) : nat -> nat.")
            .unwrap()
            .run(&mut old, false)
            .unwrap();
        let after = old.mark();
        assert!(exported.nodes < after.nodes && exported.names < after.names);
        let stop = Interrupt::default();
        let mut fresh = old.fork_at(shared, Some(&stop));
        Parser::new("pad = 3.")
            .unwrap()
            .run(&mut fresh, false)
            .unwrap();
        let start = fresh.mark();
        Parser::new(&exports)
            .unwrap()
            .run(&mut fresh, false)
            .unwrap();
        let matching = fresh.lookup("n").unwrap();
        let objects = [old.lookup("n").unwrap()];
        let mut moved = Relocation::new(shared);
        fresh
            .backdate(
                &old,
                &mut moved,
                (shared, after),
                start,
                objects.into_iter(),
                &[matching],
            )
            .unwrap();
        assert_eq!(moved.nodes.0[&shared.nodes].0, exported.nodes);
        assert_eq!(moved.names.0[&shared.names].0, exported.names);
        // Identical address shapes need not have identical values.
        // Both large integers occupy the same relative pool index.
        for changed in [
            exports.replace('9', "8"),
            exports.replace("x => x", "y => y"),
            exports.replace("(1 a", "(1 b"),
            exports.replace("(1 a", "(0 a"),
        ] {
            let mut other = old.fork_at(shared, None);
            Parser::new(&changed)
                .unwrap()
                .run(&mut other, false)
                .unwrap();
            let mut rejected = Relocation::new(shared);
            assert!(
                other
                    .backdate(
                        &old,
                        &mut rejected,
                        (shared, after),
                        shared,
                        objects.into_iter(),
                        &objects
                    )
                    .is_none(),
                "{changed}"
            );
        }
        let mut cancelled = Relocation::new(shared);
        let current = fresh.mark();
        let last = objects.into_iter().inspect(|_| stop.cancel());
        assert!(fresh
            .backdate(
                &old,
                &mut cancelled,
                (shared, after),
                start,
                last,
                &[matching]
            )
            .is_none());
        assert!(stop.cancelled() && cancelled.nodes.0.is_empty() && cancelled.names.0.is_empty());
        assert_eq!(fresh.mark().fuel, current.fuel);
        assert_eq!(fresh.pool.mark(), current.values);
    }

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
