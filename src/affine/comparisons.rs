//! After direct branching has picked an original wire, intersect that
//! window with comparisons on one signed affine class. Keep the delayed
//! tests for ordinary evaluation and leave decoded choices alone.
use super::super::{compare_numbers, scalar_op, Goal};
use super::*;

pub(super) struct Comparison<'a> {
    pub(super) ports: [Id; 2],
    pub(super) op: &'a str,
}

impl<'a> Comparison<'a> {
    pub(super) fn active(s: &'a State, start: usize) -> impl Iterator<Item = Self> {
        s.delayed[start..].iter().filter_map(move |job| {
            let Goal::Run(i) = *job else { return None };
            let Term::Call(name, args) = &s.heap[s.get(i)] else {
                return None;
            };
            let [a, b] = args[..] else { return None };
            let op = scalar_op(name);
            if !matches!(op, "<" | ">" | "<=" | ">=" | "!=") {
                return None;
            }
            let ports = [s.get(a), s.get(b)];
            ports
                .iter()
                .all(|&x| matches!(s.heap[x], Term::Free))
                .then_some(Self { ports, op })
        })
    }
}

impl State {
    // Ordinary search also accepts comparisons written with reversed
    // operators. Keep the census grammar unchanged.
    fn comparison_frontier(&self) -> bool {
        self.delayed.iter().all(|job| {
            let Goal::Run(i) = *job else { return false };
            self.scalar_goal(i)
                || matches!(&self.heap[i], Term::Call(op, xs)
                    if matches!(op.as_str(), ">" | ">=") && xs.len() == 2
                    && xs.iter().all(|&x| matches!(self.heap[self.get(x)], Term::Free | Term::Num(_))))
        })
    }
}

impl Projection {
    // The existing branch has already selected an original coordinate.
    // A contradiction can kill the branch. Otherwise only restrict this
    // coordinate's candidates, keeping their original relative order.
    pub(in crate::solver) fn restrict_choice(
        &mut self,
        s: &State,
        p: &mut Pool,
        start: usize,
        chosen: Id,
        window: &mut Window,
    ) -> Result<(), ()> {
        if self.forest.nodes.len() == self.roots.len() {
            return Ok(());
        }
        let mut checked = false;
        let mut focus = None;
        let mut affected = false;
        for Comparison { ports: [x, y], op } in Comparison::active(s, start) {
            let [Some(&a), Some(&b)] = [x, y].map(|id| self.forest.nodes.get(&id)) else {
                continue;
            };
            // Comparing parents requires no signed arithmetic. Many
            // delayed tests still connect independent components.
            if self.roots.len() > 1 && self.forest.root(a) != self.forest.root(b) {
                continue;
            }
            if !checked {
                if !s.comparison_frontier() {
                    return Ok(());
                }
                checked = true;
            }
            let (u, f) = self.forest.find_from(p, a);
            let (_, g) = self.forest.find_from(p, b);
            if f.reflected == g.reflected {
                if !compare_numbers(p, op, f.offset, g.offset) {
                    return Err(());
                }
                continue;
            }
            // f(r) ⋈ g(r) iff 2*r ⋈ (f⁻¹ ∘ g)(0), reversing
            // the comparison when f is reflected.
            let h = f.inverse(p).compose(p, g);
            let d = self.roots.get_mut(&u).unwrap();
            if !d.compare_twice(p, op, f.reflected, h.offset) {
                continue;
            }
            if d.empty(p) {
                return Err(());
            }
            let (root, _) = *focus.get_or_insert_with(|| self.forest.find(p, chosen));
            affected |= root == u;
        }
        if let Some((root, view)) = focus {
            // An existing hole can now coincide with a newly fixed
            // class, even if this branch plans to choose another one.
            if self.roots.values().any(|d| {
                d.endpoints()
                    .is_some_and(|(l, h)| l == h && !d.allows(p, l))
            }) {
                return Err(());
            }
            if affected {
                window.restrict(p, view, &self.roots[&root])?;
            }
        }
        Ok(())
    }
}
