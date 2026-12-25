//! Each edge records child = view(parent), with an exact integer isometry.
//! The forest only refines a choice. Binding one original coordinate lets
//! the ordinary solver recover the others and check every original goal.
//! Nothing is written to the heap or checkpoints, so restoring a branch
//! and collecting again gives exactly the forest of its active equations.
use super::{
    one, zero, BTreeMap, Candidates, Domain, Domains, Equation, Id, Incidence, Op, Pool,
    RankedRuns, State, Term, Window, Word,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct View {
    pub reflected: bool,
    offset: Word,
}

pub(super) fn negate(p: &mut Pool, n: Word) -> Word {
    let mut x = zero();
    p.sub(&mut x, n);
    x
}

impl View {
    fn translation(offset: Word) -> Self {
        Self {
            reflected: false,
            offset,
        }
    }
    fn reflection(offset: Word) -> Self {
        Self {
            reflected: true,
            offset,
        }
    }
    pub fn eval(self, p: &mut Pool, x: Word) -> Word {
        let mut n = self.offset;
        if self.reflected {
            p.sub(&mut n, x);
        } else {
            p.add(&mut n, x);
        }
        n
    }
    fn interval(self, p: &mut Pool, (lo, hi): (Word, Word)) -> (Word, Word) {
        let (a, b) = if self.reflected { (hi, lo) } else { (lo, hi) };
        (self.eval(p, a), self.eval(p, b))
    }

    pub(super) fn inverse(self, p: &mut Pool) -> Self {
        if self.reflected {
            self
        } else {
            Self::translation(negate(p, self.offset))
        }
    }
    // If y = f(x) = ±(x-u), x*y=z iff (2*x-u)² = u² ± 4*z.
    pub(super) fn discriminant(self, p: &mut Pool, mut z: Word) -> (Word, Word) {
        let u = self.inverse(p).eval(p, zero());
        let mut disc = u;
        p.mul(&mut disc, u);
        p.mul(&mut z, Word::small(4));
        if self.reflected {
            p.sub(&mut disc, z);
        } else {
            p.add(&mut disc, z);
        }
        (u, disc)
    }
    // See AffineView.View.roots_iff. Keep the two original x values,
    // even when an interval spanning them would be far too wide.
    fn product_roots(self, p: &mut Pool, d: &Domain, z: Word) -> Candidates {
        let (u, disc) = self.discriminant(p, z);
        let mut roots = vec![];
        if let Some(r) = p.square_root(disc) {
            for mut n in [negate(p, r), r] {
                p.add(&mut n, u);
                let (x, rest) = p.divide(n, Word::small(2)).unwrap();
                if rest == zero() && d.allows(p, x) && !roots.contains(&x) {
                    roots.push(x);
                }
            }
        }
        Candidates::Roots(roots)
    }

    // (f ∘ g)(x) = f(g(x)).
    fn compose(self, p: &mut Pool, g: Self) -> Self {
        Self {
            reflected: self.reflected != g.reflected,
            offset: self.eval(p, g.offset),
        }
    }
}

struct Node {
    parent: Id,
    edge: View,
    size: usize,
}

#[derive(Default)]
struct Forest {
    nodes: BTreeMap<Id, Node>,
    fixed: Vec<(Id, Word)>,
}

impl Forest {
    fn find(&self, p: &mut Pool, mut x: Id) -> (Id, View) {
        let mut view = View::translation(zero());
        while let Some(n) = self.nodes.get(&x) {
            if n.parent == x {
                break;
            }
            view = view.compose(p, n.edge);
            x = n.parent;
        }
        (x, view)
    }

    // A successful union reports the root that acquired a parent.
    fn relate(&mut self, p: &mut Pool, x: Id, h: View, y: Id) -> Result<Option<Id>, ()> {
        let (mut a, f) = self.find(p, x);
        let (mut b, g) = self.find(p, y);
        // f(a) = h(g(b)) iff a = (f⁻¹ ∘ h ∘ g)(b).
        let mut edge = f.inverse(p).compose(p, h).compose(p, g);
        for i in [a, b] {
            self.nodes.entry(i).or_insert_with(|| Node {
                parent: i,
                edge: View::translation(zero()),
                size: 1,
            });
        }
        if a == b {
            if !edge.reflected {
                return if edge.offset == zero() {
                    Ok(None)
                } else {
                    Err(())
                };
            }
            let (v, remainder) = p.divide(edge.offset, Word::small(2)).unwrap();
            if remainder != zero() {
                return Err(());
            }
            self.fixed.push((a, v));
            return Ok(None);
        }
        if self.nodes[&a].size > self.nodes[&b].size {
            std::mem::swap(&mut a, &mut b);
            edge = edge.inverse(p);
        }
        let size = self.nodes[&a].size;
        self.nodes.get_mut(&b).unwrap().size += size;
        let child = self.nodes.get_mut(&a).unwrap();
        child.parent = b;
        child.edge = edge;
        Ok(Some(a))
    }

    // One known summand, difference, or sum determines the entire map
    // between the other two coordinates. Multiplication must be invertible.
    fn edge(s: &State, p: &mut Pool, equation: Equation) -> Option<(Id, View, Id)> {
        use Term::{Free, Num};
        let [x, y, z] = equation.ports;
        Some(match (equation.op, &s.heap[x], &s.heap[y], &s.heap[z]) {
            (Op::Add, Free, Num(k), Free) => (z, View::translation(*k), x),
            (Op::Add, Num(k), Free, Free) => (z, View::translation(*k), y),
            (Op::Add, Free, Free, Num(k)) => (x, View::reflection(*k), y),
            (Op::Sub, Free, Num(k), Free) => (x, View::translation(*k), z),
            (Op::Sub, Num(k), Free, Free) => (z, View::reflection(*k), y),
            (Op::Sub, Free, Free, Num(k)) => (x, View::translation(*k), y),
            (Op::Mul, Free, Num(k), Free) | (Op::Mul, Num(k), Free, Free)
                if *k == one() || (p.negative(*k) && *k == negate(p, one())) =>
            {
                (
                    z,
                    View {
                        reflected: *k != one(),
                        offset: zero(),
                    },
                    if s.free(x) { x } else { y },
                )
            }
            _ => return None,
        })
    }

    fn root_domains(&self, p: &mut Pool, bounds: &Domains) -> Result<Domains, ()> {
        let mut roots = BTreeMap::new();
        for &id in self.nodes.keys() {
            let (root, view) = self.find(p, id);
            let domain = roots.entry(root).or_insert_with(Domain::default);
            if let Some(d) = bounds.get(&id) {
                let inverse = view.inverse(p);
                domain.intersect_image(p, inverse, d);
            }
        }
        self.finish(p, roots)
    }

    fn finish(&self, p: &mut Pool, mut roots: Domains) -> Result<Domains, ()> {
        // A root fixed by a reflection may have been attached again.
        for &(id, value) in &self.fixed {
            let (root, view) = self.find(p, id);
            let n = view.inverse(p).eval(p, value);
            let d = roots.get_mut(&root).unwrap();
            d.lower(p, n);
            d.upper(p, n);
        }
        if roots.values().any(|d| d.empty(p)) {
            return Err(());
        }
        Ok(roots)
    }
}

// A translated factor keeps its original slot. Pull each inferred
// restriction back through the view before it enters the root domain.
struct Operand {
    id: Id,
    root: Id,
    view: View,
    domain: Domain,
}

impl Operand {
    // x*y = t*x + b iff x*(y-t) = b, for either unit slope t.
    fn shift_target(&mut self, p: &mut Pool, x: View, z: View) -> Domain {
        let inv = x.inverse(p);
        let target = z.compose(p, inv);
        let shift = View::translation(if target.reflected {
            one()
        } else {
            negate(p, one())
        });
        self.view = shift.compose(p, self.view);
        let old = std::mem::take(&mut self.domain);
        self.domain.intersect_image(p, shift, &old);
        Domain::point(target.offset)
    }
}

#[derive(Default)]
pub(super) struct Projection {
    forest: Forest,
    roots: BTreeMap<Id, Domain>,
    #[cfg(all(test, feature = "bench"))]
    leased: bool,
}

impl Projection {
    pub(super) fn coordinate(&self, p: &mut Pool, id: Id) -> (Id, View, Option<&Domain>) {
        let (root, view) = self.forest.find(p, id);
        (root, view, self.roots.get(&root))
    }

    // If z=k*x and z=f(r) for a signed unit-affine view, then
    // r ≡ f⁻¹(0) modulo |k|. Query the representative in place.
    pub(super) fn forced_product(
        &self,
        s: &State,
        p: &mut Pool,
        bounds: &Domains,
        equations: &[Equation],
    ) -> Result<Option<(Id, Word)>, ()> {
        for &Equation {
            op,
            ports: [x, y, z],
            ..
        } in equations
        {
            if op != Op::Mul || !s.free(z) || s.free(x) == s.free(y) {
                continue;
            }
            let Some(k) = s.num(if s.free(x) { y } else { x }, p) else {
                continue;
            };
            if k == zero() || k == one() || (p.negative(k) && k == negate(p, one())) {
                continue;
            }
            let (root, view) = self.forest.find(p, z);
            let Some(domain) = self.roots.get(&root).or_else(|| bounds.get(&root)) else {
                continue;
            };
            let origin = view.inverse(p).eval(p, zero());
            if let Some(r) = domain.unique_residue(p, origin, k)? {
                return Ok(Some((z, view.eval(p, r))));
            }
        }
        Ok(None)
    }

    pub fn collect(
        s: &State,
        p: &mut Pool,
        bounds: &Domains,
        equations: &[Equation],
    ) -> Result<Self, ()> {
        #[cfg(all(test, feature = "bench"))]
        if let Some(result) = observers::search::collect(s, p, bounds, equations) {
            return result;
        }
        let mut forest = Forest::default();
        for &eq in equations {
            if let Some((a, h, b)) = Forest::edge(s, p, eq) {
                forest.relate(p, a, h, b)?;
            }
        }
        let roots = forest.root_domains(p, bounds)?;
        Ok(Self {
            forest,
            roots,
            #[cfg(all(test, feature = "bench"))]
            leased: false,
        })
    }

    // Calculate the true lower endpoint before the untyped enumerator
    // falls back to zero. Only negative values could be lost by default.
    // Keeping an existing nonnegative range preserves its decoder edges.
    pub fn recover_lower_bounds(&self, p: &mut Pool, bounds: &mut Domains) {
        for &id in self.forest.nodes.keys() {
            let Some(d) = bounds.get_mut(&id) else {
                continue;
            };
            if d.defaults_to_zero() {
                let (root, view) = self.forest.find(p, id);
                if let Some(low) = self.roots[&root].image_low(p, view) {
                    if p.negative(low) {
                        d.lower(p, low);
                    }
                }
            }
        }
    }

    // Read an operand in its original coordinates. The root may have
    // acquired one endpoint or a translated exclusion from another slot.
    fn operand(&self, s: &State, p: &mut Pool, id: Id) -> Option<Operand> {
        let (root, view, bounds) = self.coordinate(p, id);
        let domain = if s.free(id) {
            let mut local = Domain::default();
            if let Some(d) = bounds {
                local.intersect_image(p, view, d);
            }
            local
        } else {
            Domain::point(s.num(id, p)?)
        };
        Some(Operand {
            id,
            root,
            view,
            domain,
        })
    }

    // Consider only explicit windows and break ties in source order.
    fn consider(
        p: &mut Pool,
        best: &mut Option<(Id, Window)>,
        id: Id,
        d: &Domain,
    ) -> Result<(), ()> {
        if d.empty(p) {
            return Err(());
        }
        if !d.bounded_below() {
            return Ok(());
        }
        if let Some(w) = d.window(p) {
            if w.len() == 0 {
                return Err(());
            }
            if best.as_ref().is_none_or(|(_, old)| w.len() < old.len()) {
                *best = Some((id, w));
            }
        }
        Ok(())
    }

    // Only a suspended frontier may acquire a new choice here. A wide
    // intermediate can still yield a short window on another input.
    pub(super) fn product_choice(
        mut self,
        s: &State,
        p: &mut Pool,
        bounds: Domains,
        equations: &[Equation],
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let products = equations.iter().filter(|e| e.op == Op::Mul);
        let mut queue = Incidence::new(products, |id| self.forest.find(p, id).0);
        for (id, d) in bounds {
            self.roots.entry(id).or_insert(d);
        }
        let mut candidates = std::collections::BTreeSet::new();
        while let Some(e) = queue.todo.pop() {
            let [Some(mut x), Some(mut y), Some(z)] = e.ports.map(|id| self.operand(s, p, id))
            else {
                continue;
            };
            let out = if x.root == z.root {
                y.shift_target(p, x.view, z.view)
            } else if y.root == z.root {
                x.shift_target(p, y.view, z.view)
            } else {
                z.domain
            };
            for (a, b) in [(&x, &y), (&y, &x)] {
                if !s.free(a.id) {
                    continue;
                }
                let inv = a.view.inverse(p);
                let mut hint = Domain::default();
                if a.root == b.root {
                    let relative = b.view.compose(p, inv);
                    if let Some((target, _)) = out.endpoints().filter(|(lo, hi)| lo == hi) {
                        return Ok(Some((a.id, relative.product_roots(p, &a.domain, target))));
                    }
                    hint.quadratic(p, &out, relative)?;
                } else {
                    hint.factor(p, &out, &b.domain)?;
                }
                if !out.allows(p, zero()) && a.domain.allows(p, zero()) {
                    hint.exclude(&[zero()]);
                }
                let d = self.roots.entry(a.root).or_default();
                let before = d.progress(p);
                d.intersect_image(p, inv, &hint);
                if d.empty(p) {
                    return Err(());
                }
                if before != d.progress(p) {
                    queue.wake(a.root);
                }
                candidates.insert(a.id);
                if a.root == b.root {
                    break;
                }
            }
        }
        let mut best = None;
        for id in candidates {
            let local = self.operand(s, p, id).unwrap().domain;
            Self::consider(p, &mut best, id, &local)?;
        }
        if let Some((id, w)) = best {
            return Ok(Some((id, Candidates::Offsets(w.base, w.offsets()))));
        }
        self.sparse_products(s, p, equations)
    }

    // Only when every enclosing window failed, subtract the intervals
    // ruled out by lower square bounds. Work in the common root for
    // intersection, then rank in the same coordinate as affine refinement.
    fn sparse_products(
        &self,
        s: &State,
        p: &mut Pool,
        equations: &[Equation],
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let mut groups = BTreeMap::new();
        for e in equations.iter().filter(|e| e.op == Op::Mul) {
            let [x, y, z] = e.ports;
            if !s.free(x) || !s.free(y) {
                continue;
            }
            let (root, f, d) = self.coordinate(p, x);
            if d.and_then(Domain::endpoints).is_none() {
                continue;
            }
            let (r, g) = self.forest.find(p, y);
            if r != root {
                continue;
            }
            let Some(out) = self.operand(s, p, z) else {
                continue;
            };
            let inv = f.inverse(p);
            let relative = g.compose(p, inv);
            let Some(cut) = out.domain.quadratic_gap(p, relative) else {
                continue;
            };
            groups
                .entry(root)
                .or_insert_with(|| (root, Vec::new()))
                .1
                .push(inv.interval(p, cut));
        }
        if groups.is_empty() {
            return Ok(None);
        }
        // A product port can be a translated temporary. Restore the
        // least original ID before assigning labels, weights and ranks.
        for &id in self.forest.nodes.keys() {
            if let Some((first, _)) = groups.get_mut(&self.forest.find(p, id).0) {
                *first = (*first).min(id);
            }
        }
        let mut best: Option<(Id, RankedRuns)> = None;
        for (id, mut cuts) in groups.into_values() {
            let operand = self.operand(s, p, id).unwrap();
            for cut in &mut cuts {
                *cut = operand.view.interval(p, *cut);
            }
            let Some(runs) = operand.domain.ranked(p, cuts) else {
                continue;
            };
            if runs.len() == 0 {
                return Err(());
            }
            if best
                .as_ref()
                .is_none_or(|(slot, prev)| (runs.len(), id) < (prev.len(), *slot))
            {
                best = Some((id, runs));
            }
        }
        Ok(best.map(|(id, runs)| (id, Candidates::Runs(runs))))
    }

    pub fn refine(
        &self,
        p: &mut Pool,
        best: Option<(Id, Window)>,
    ) -> Result<Option<(Id, Window)>, ()> {
        // Keep the selected coordinate and direction. With no individual
        // finite choice, measure each component in its least original ID,
        // independently of union order or parent orientation.
        let mut answer = None;
        let mut seen = std::collections::BTreeSet::new();
        for &id in self.forest.nodes.keys() {
            if best.as_ref().is_some_and(|(chosen, _)| *chosen != id) {
                continue;
            }
            let (root, view) = self.forest.find(p, id);
            if best.is_none() && !seen.insert(root) {
                continue;
            }
            let mut local = Domain::default();
            local.intersect_image(p, view, &self.roots[&root]);
            Self::consider(p, &mut answer, id, &local)?;
        }
        Ok(answer.or(best))
    }
}

#[cfg(test)]
#[path = "affine/observers.rs"]
mod observers;
