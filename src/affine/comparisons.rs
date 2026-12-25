//! Check signed gaps between classes for contradictions. If direct
//! branching has picked an original wire, intersect that window with
//! comparisons on its class. Keep the original delayed tests and leave
//! decoded choices alone.
use super::super::{compare_numbers, scalar_op, Goal};
use super::*;

pub(super) struct Comparison<'a> {
    pub(super) ports: [Id; 2],
    pub(super) op: &'a str,
}

impl<'a> Comparison<'a> {
    // Apply f⁻¹ to both sides of f(r) ⋈ g(t). This bounds r − σt,
    // where σ is the slope of f⁻¹ ∘ g. Swapping the ports and
    // reflecting the first operand each reverse the comparison.
    pub(super) fn impose<'b>(
        &self,
        p: &mut Pool,
        (r, f): (Id, View),
        (t, g): (Id, View),
        swapped: bool,
        domain: impl FnOnce((Id, Id, bool)) -> &'b mut Domain,
    ) {
        let relative = f.relative(p, g);
        domain((r, t, relative.reflected)).compare(
            p,
            self.op,
            swapped != f.reflected,
            relative.offset,
        );
    }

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

fn blocked(p: &Pool, d: &Domain) -> bool {
    d.endpoints()
        .is_some_and(|(l, h)| p.less(h, l) || l == h && !d.allows(p, l))
}

impl Forest {
    // Index by the two original representative IDs in ascending
    // order, distinguishing r − t from r + t. Nothing from this
    // intersection enters a choice, so release all temporary words.
    fn gap_conflict(&self, s: &State, p: &mut Pool, start: usize) -> bool {
        let mark = p.mark();
        let mut gaps = BTreeMap::new();
        for cmp in Comparison::active(s, start) {
            let [mut left, mut right] = cmp.ports.map(|i| self.find(p, i));
            if left.0 == right.0 {
                continue;
            }
            let swapped = left.0 > right.0;
            if swapped {
                std::mem::swap(&mut left, &mut right);
            }
            cmp.impose(p, left, right, swapped, |key| gaps.entry(key).or_default());
        }
        let denied = gaps.values().any(|d| blocked(p, d));
        p.rewind(mark);
        denied
    }
}

impl Projection {
    // Crossed bounds can reject even when both classes are unbounded.
    // Otherwise keep the selected coordinate and candidate order.
    pub(in crate::solver) fn check_comparisons(
        &mut self,
        s: &State,
        p: &mut Pool,
        start: usize,
        choice: Option<&mut (Id, Window)>,
    ) -> Result<(), ()> {
        if self.forest.nodes.len() == self.roots.len() {
            return Ok(());
        }
        let mut checked = false;
        let mut focus = None;
        let mut affected = false;
        // A gap or a sum needs bounds in both directions. Check
        // endpoint signs before composing any signed offsets.
        let mut directions = [[false; 2]; 2];
        for Comparison { ports: [x, y], op } in Comparison::active(s, start) {
            let [a, b] = [x, y].map(|id| self.forest.nodes.get(&id).copied());
            if self.roots.len() > 1 || a.is_none() || b.is_none() {
                let (u, f) = self.forest.polarity(x, a);
                let (v, g) = self.forest.polarity(y, b);
                if u != v {
                    if op != "!=" {
                        let flipped = if u < v { f } else { !g };
                        let upper = matches!(op, "<" | "<=") != flipped;
                        directions[usize::from(f != g)][usize::from(upper)] = true;
                    }
                    continue;
                }
            }
            // The suspended pass already propagates same-root tests.
            let (Some(a), Some(b), Some((chosen, _))) = (a, b, choice.as_deref()) else {
                continue;
            };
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
            let h = f.relative(p, g);
            let d = self.roots.get_mut(&u).unwrap();
            if !d.compare_twice(p, op, f.reflected, h.offset) {
                continue;
            }
            if d.empty(p) {
                return Err(());
            }
            let (root, _) = *focus.get_or_insert_with(|| self.forest.find(p, *chosen));
            affected |= root == u;
        }
        if directions.contains(&[true, true])
            && (checked || s.comparison_frontier())
            && self.forest.gap_conflict(s, p, start)
        {
            return Err(());
        }
        if let (Some((root, view)), Some((_, window))) = (focus, choice) {
            // An existing hole can now coincide with a newly fixed
            // class, even if this branch plans to choose another one.
            if self.roots.values().any(|d| blocked(p, d)) {
                return Err(());
            }
            if affected {
                window.restrict(p, view, &self.roots[&root])?;
            }
        }
        Ok(())
    }
}
