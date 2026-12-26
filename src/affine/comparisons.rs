//! Check signed gaps between classes for contradictions. If direct
//! branching has picked an original wire, intersect that window with
//! comparisons on its class. Keep the original delayed tests and leave
//! decoded choices alone.
use super::super::{compare_numbers, scalar_op, ComparisonError, Goal};
use super::*;
use std::collections::btree_map::Entry;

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
    fn comparison_frontier(&self, report: Option<Id>) -> bool {
        self.delayed.iter().all(|job| {
            let Goal::Run(i) = *job else { return false };
            // The first-row observer may wait for every input. Its
            // presence does not block arithmetic on the scalar goals.
            self.scalar_goal(i)
                || matches!(&self.heap[i], Term::Call(op, xs)
                    if (report == Some(i) || matches!(op.as_str(), ">" | ">=") && xs.len() == 2)
                    && xs.iter().all(|&x| matches!(self.heap[self.get(x)], Term::Free | Term::Num(_))))
        })
    }
}

type Gaps = BTreeMap<(Id, Id, bool), Domain>;

fn pay(left: &mut usize, n: usize) -> Result<(), ComparisonError> {
    *left = left.checked_sub(n).ok_or(ComparisonError::Exhausted)?;
    Ok(())
}

fn check(p: &Pool, d: &Domain, left: &mut usize) -> Result<(), ComparisonError> {
    if let Some((l, h)) = d.endpoints() {
        if l == h {
            pay(left, d.extent().2)?;
            if !d.allows(p, l) {
                return Err(ComparisonError::Impossible);
            }
        } else if p.less(h, l) {
            return Err(ComparisonError::Impossible);
        }
    }
    Ok(())
}

impl Forest {
    // Index by the two original representative IDs in ascending
    // order, distinguishing r − t from r + t.
    fn gaps(&self, s: &State, p: &mut Pool, start: usize) -> Gaps {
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
        gaps
    }
}

impl Projection {
    // a=f(x), b=g(y). Move the sign of a+b onto g. If h=f⁻¹∘g,
    // the new gap is sign(f) times the old gap plus h(0). Only
    // differences change sign on exchanging the new representatives.
    fn contract(
        &mut self,
        p: &mut Pool,
        gaps: Gaps,
        left: &mut usize,
    ) -> Result<Gaps, ComparisonError> {
        let mut remaining = Gaps::new();
        for ((a, b, plus), d) in gaps {
            if d.endpoints().is_some_and(|(l, h)| l == h) {
                continue; // already enforced by the forest
            }
            // Neither endpoint can be the image of a linked vertex.
            if !self.forest.nodes.contains_key(&a) && !self.forest.nodes.contains_key(&b) {
                remaining.insert((a, b, plus), d);
                continue;
            }
            pay(left, 1 + d.extent().2)?;
            let (mut x, f) = self.forest.find(p, a);
            let (mut y, mut g) = self.forest.find(p, b);
            if plus {
                g.reflected = !g.reflected;
                g.offset = negate(p, g.offset);
            }
            let h = f.relative(p, g);
            let mut map = View {
                reflected: f.reflected,
                offset: h.offset,
            };
            if x > y {
                std::mem::swap(&mut x, &mut y);
                if !h.reflected {
                    map.reflected = !map.reflected;
                    map.offset = negate(p, map.offset);
                }
            }
            if x != y {
                remaining
                    .entry((x, y, h.reflected))
                    .or_default()
                    .intersect_image(p, map, &d);
            } else if h.reflected {
                self.roots.get_mut(&x).unwrap().intersect_twice(p, map, &d);
            } else {
                // A difference on the diagonal must admit zero.
                let fixed = map.inverse(p).offset;
                if !d.allows(p, fixed) {
                    return Err(ComparisonError::Impossible);
                }
            }
        }
        for d in remaining.values() {
            check(p, d, left)?;
        }
        Ok(remaining)
    }

    fn available<'a>(&'a self, bounds: &'a Domains, id: Id) -> Option<&'a Domain> {
        self.roots.get(&id).or_else(|| bounds.get(&id))
    }

    fn has_bound(&self, bounds: &Domains, id: Id, upper: bool) -> bool {
        self.available(bounds, id).is_some_and(|d| {
            if upper {
                d.bounded_above()
            } else {
                d.bounded_below()
            }
        })
    }

    // With one sign use the other wire's explicit bounds on the
    // chosen class. With both signs also check the doubled roots.
    fn reduce_pairs(
        &self,
        p: &mut Pool,
        gaps: &Gaps,
        bounds: &Domains,
        joined: &Projection,
        choice: &mut Option<(Id, Window)>,
        left: &mut usize,
    ) -> Result<(), ComparisonError> {
        let free = Domain::default();
        let at = |id| {
            joined
                .roots
                .get(&id)
                .or_else(|| self.available(bounds, id))
                .unwrap_or(&free)
        };
        let mut projected = Domains::new();
        let selected = choice.as_ref().map(|(id, _)| {
            let (a, f) = self.forest.find(p, *id);
            let (b, g) = joined.forest.find(p, a);
            (b, f.compose(p, g))
        });
        for (&(a, b, plus), domain) in gaps {
            let (delta, sum, both) = match (plus, gaps.get(&(a, b, !plus))) {
                (true, Some(_)) => continue,
                (true, None) => (&free, domain, false),
                (false, Some(sum)) => (domain, sum, true),
                (false, None) => (domain, &free, false),
            };
            let negative = delta.negated_bounds(p);
            for (x, y, difference) in [(a, b, delta), (b, a, &negative)] {
                if both || selected.is_some_and(|(root, _)| root == x) {
                    let d = match projected.entry(x) {
                        Entry::Occupied(e) => e.into_mut(),
                        Entry::Vacant(e) => {
                            let own = at(x);
                            pay(left, own.extent().2)?;
                            e.insert(own.clone())
                        }
                    };
                    let peer = at(y);
                    d.project_pair(p, peer, sum, difference);
                    if selected.is_some_and(|(root, _)| root == x) {
                        for (band, positive) in [(difference, false), (sum, true)] {
                            d.exclude_band(p, peer, band, positive, left)
                                .ok_or(ComparisonError::Exhausted)?;
                        }
                    }
                }
            }
        }
        for d in projected.values() {
            check(p, d, left)?;
        }
        if let (Some((_, w)), Some((root, view))) = (choice.as_mut(), selected) {
            if let Some(d) = projected.get(&root).or_else(|| joined.roots.get(&root)) {
                w.restrict(p, view, d, left)?;
            }
        } else if projected.values().any(|d| d.endpoints().is_some()) {
            for d in projected.values() {
                pay(left, d.window_cost())?;
            }
            let projection = if joined.roots.is_empty() {
                self
            } else {
                joined
            };
            *choice = projection.refine_domains(p, &projected, None)?;
        }
        Ok(())
    }

    // Tight opposing inequalities imply signed equalities among the
    // current roots. Use a separate forest so listener state, original
    // equations and priority of existing arithmetic choices are intact.
    fn join_points(
        &self,
        p: &mut Pool,
        gaps: Gaps,
        bounds: &Domains,
        choice: &mut Option<(Id, Window)>,
        left: &mut usize,
    ) -> Result<(), ComparisonError> {
        let mut joined = Projection::default();
        pay(left, gaps.len())?;
        for (&(a, b, reflected), d) in &gaps {
            if let Some((offset, _)) = d.endpoints().filter(|(l, h)| l == h) {
                joined.forest.relate(p, a, View { reflected, offset }, b)?;
            }
        }
        let mut restrictions = Domains::new();
        for &id in joined.forest.nodes.keys() {
            if let Some(d) = self.available(bounds, id).filter(|d| d.constrains_image()) {
                pay(left, d.extent().2)?;
                restrictions.insert(id, d.clone());
            }
        }
        joined.roots = joined.forest.root_domains(p, &restrictions)?;
        let residual = joined.contract(p, gaps, left)?;
        for d in joined.roots.values() {
            check(p, d, left)?;
        }
        if choice.is_none() && joined.roots.values().any(|d| d.endpoints().is_some()) {
            for d in joined.roots.values() {
                pay(left, d.window_cost())?;
            }
            *choice = joined.refine(p, None)?;
            if residual.is_empty() {
                return Ok(());
            }
        }
        self.reduce_pairs(p, &residual, bounds, &joined, choice, left)
    }

    // Crossed bounds can reject even when both classes are unbounded.
    // Otherwise keep the selected coordinate and candidate order.
    pub(in crate::solver) fn check_comparisons(
        &mut self,
        s: &State,
        p: &mut Pool,
        (start, report): (usize, Option<Id>),
        bounds: &Domains,
        choice: &mut Option<(Id, Window)>,
        left: &mut usize,
    ) -> Result<(), ComparisonError> {
        let mut checked = false;
        let selected = choice.as_ref().map(|(id, _)| {
            self.forest
                .polarity(*id, self.forest.nodes.get(id).copied())
                .0
        });
        let mut transfer = false;
        let mut changed = false;
        let mut affected = false;
        // A signed gap can pass on an explicit endpoint, meet an
        // opposite bound, or combine with a sum. Check signs first.
        let mut directions = [[false; 2]; 2];
        for Comparison { ports: [x, y], op } in Comparison::active(s, start) {
            let [a, b] = [x, y].map(|id| self.forest.nodes.get(&id).copied());
            if self.roots.len() > 1 || a.is_none() || b.is_none() {
                let (u, f) = self.forest.polarity(x, a);
                let (v, g) = self.forest.polarity(y, b);
                if u != v {
                    if op != "!=" {
                        let flipped = if u < v { f } else { !g };
                        let less = matches!(op, "<" | "<=");
                        let upper = less != flipped;
                        directions[usize::from(f != g)][usize::from(upper)] = true;
                        // x < y transmits y's upper endpoint to x
                        // and x's lower endpoint to y. Reflection
                        // swaps the endpoint read at the peer.
                        transfer = transfer
                            || (selected == Some(u) && self.has_bound(bounds, v, less != g))
                            || (selected == Some(v) && self.has_bound(bounds, u, less == f));
                    }
                    continue;
                }
            }
            // The suspended pass already propagates same-root tests.
            let (Some(a), Some(b), Some(root)) = (a, b, selected) else {
                continue;
            };
            if !checked {
                if !s.comparison_frontier(report) {
                    return Ok(());
                }
                checked = true;
            }
            let (u, f) = self.forest.find_from(p, a);
            let (_, g) = self.forest.find_from(p, b);
            if f.reflected == g.reflected {
                if !compare_numbers(p, op, f.offset, g.offset) {
                    return Err(ComparisonError::Impossible);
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
                return Err(ComparisonError::Impossible);
            }
            changed = true;
            affected |= root == u;
        }
        if let (true, Some((id, window))) = (changed, choice.as_mut()) {
            // An existing hole can now coincide with a newly fixed
            // class, even if this branch plans to choose another one.
            for d in self.roots.values() {
                check(p, d, left)?;
            }
            if affected {
                let (root, view) = self.forest.find(p, *id);
                window.restrict(p, view, &self.roots[&root], left)?;
            }
        }
        let paired = directions.iter().all(|s| s.contains(&true));
        let opposed = directions.contains(&[true, true]);
        // With just one bound direction of each sign, all inferred
        // root bounds point the same way. A cut needs an existing
        // endpoint or an already selected finite window.
        let constrained = || {
            choice.is_some()
                || bounds
                    .values()
                    .any(|d| d.bounded_below() || d.bounded_above())
        };
        if (transfer || opposed || (paired && constrained()))
            && (checked || s.comparison_frontier(report))
        {
            let mark = p.mark();
            let gaps = self.forest.gaps(s, p, start);
            let result = (|| -> Result<(), ComparisonError> {
                let mut points = false;
                let mut bands = false;
                for d in gaps.values() {
                    check(p, d, left)?;
                    if let Some((l, h)) = d.endpoints() {
                        points |= l == h;
                        bands |= l != h;
                    }
                }
                // Preserve an earlier finite pair choice. Otherwise project
                // once, after tight links have collected all peer holes.
                if (!points || choice.is_none())
                    && (transfer || paired || (bands && choice.is_some()))
                {
                    self.reduce_pairs(p, &gaps, bounds, &Projection::default(), choice, left)?;
                }
                if points {
                    self.join_points(p, gaps, bounds, choice, left)?;
                }
                Ok(())
            })();
            if result.is_err() {
                *choice = None;
            }
            // Only the base of a resulting window can escape the local table.
            if let Some((_, w)) = choice {
                p.rewind_keep(mark, &mut w.base);
            } else {
                p.rewind(mark);
            }
            result?;
        }
        Ok(())
    }
}

#[test]
fn only_the_selected_root_is_an_observer() {
    use crate::frontend::Query;
    let marker = Term::Call(crate::scalar::VALUES.into(), vec![0]);
    let q = Query::new(vec![Term::Free, marker.clone(), marker], vec![], 1, false);
    let mut s = State {
        heap: q.instantiate().0,
        delayed: vec![Goal::Run(q.root)],
        ..State::default()
    };
    let report = s.report_root(&q);
    assert!(s.comparison_frontier(report));
    assert!(!s.comparison_frontier(None));
    s.delayed.push(Goal::Run(2));
    assert!(!s.comparison_frontier(report));
    s.heap[q.root] = Term::Call("values".into(), vec![0]);
    assert!(s.report_root(&q).is_none());
}
