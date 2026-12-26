//! Propagate live arithmetic bounds across an existing finite choice
//! or a suspended frontier. A symbolic sum may acquire its first endpoint
//! from another product after the first read of its operands.
use super::super::{ComparisonError, Constraints, Incidence, RankedRuns};
use super::comparisons::Comparison;
use super::*;

#[path = "forms.rs"]
mod forms;
#[path = "secants.rs"]
mod secants;

// Each key is an affine representative. The final rank uses an original slot.
type RootCuts = BTreeMap<Id, (Id, Vec<(Word, Word)>)>;

// A translated factor keeps its original slot. Pull each inferred
// restriction back through the view before it enters the root domain.
struct Operand {
    id: Id,
    root: Id,
    view: View,
    domain: Domain,
}

type Hint = (Option<Id>, Id, View, Domain);

impl Operand {
    fn record(&self, s: &State, hints: &mut Vec<Hint>, hint: Domain) {
        if s.free(self.id) {
            hints.push((Some(self.id), self.root, self.view, hint));
        }
    }

    // A literal k is the value of the expression 0 - (-k). A
    // grounded peer contributes its offset but never has a root that
    // could be chosen or mistaken for a wire on the heap.
    fn axis(&self, s: &State, p: &mut Pool) -> (Option<Id>, Word) {
        if s.free(self.id) {
            (Some(self.root), self.view.inverse(p).eval(p, zero()))
        } else {
            let (value, upper) = self.domain.endpoints().unwrap();
            debug_assert!(value == upper);
            (None, negate(p, value))
        }
    }

    // x*y = t*x + b iff x*(y-t) = b, for either unit slope t.
    fn shift_target(&mut self, p: &mut Pool, x: View, z: View) -> Domain {
        let inv = x.inverse(p);
        let target = z.compose(p, inv);
        self.shift(p, target.reflected);
        Domain::point(target.offset)
    }

    fn shift(&mut self, p: &mut Pool, reflected: bool) {
        let shift = View::translation(if reflected { one() } else { negate(p, one()) });
        self.view = shift.compose(p, self.view);
        let old = std::mem::take(&mut self.domain);
        self.domain.intersect_image(p, shift, &old);
    }
}

// A guard contributes fixed endpoints. A difference such as xy − x
// also reads the current domain of the slot that holds that difference.
// Store these dependencies in root coordinates, along with the view
// that transports each value to the coordinates of the product.
#[derive(Default)]
struct Restrictions {
    fixed: Domain,
    sources: Vec<(Id, View)>,
}

type Differences = BTreeMap<(Id, Id, bool), Restrictions>;

impl Restrictions {
    fn include_sources(&mut self, p: &mut Pool, view: View, source: &Self) {
        for &(root, f) in &source.sources {
            let link = (root, view.compose(p, f));
            if self.sources.last() != Some(&link) {
                self.sources.push(link);
            }
        }
    }
}

// Multiple descriptions of the same difference share one local
// intersection. Its address lies beyond the heap and can never be
// chosen or appear in a witness.
struct Intersection {
    root: Id,
    sources: Vec<(Id, View)>,
}

struct Product {
    ports: [Id; 3],
    // For a comparison x*y ⋈ t*x + b, the same relation holds
    // between x*(y-t) and b. The original equation remains active.
    shifted: Option<bool>,
    extra: Option<Box<Restrictions>>,
}

// The free output of an unshifted product carries its exact view of
// a third root. Keep that identity in addition to its current bounds.
struct Reading {
    x: Operand,
    y: Operand,
    out: Domain,
    target: Option<(Id, View)>,
}

impl Product {
    fn read(&self, projection: &Projection, s: &State, p: &mut Pool) -> Option<Reading> {
        let [a, b, z] = self.ports;
        let mut x = projection.operand(s, p, a)?;
        let mut y = projection.operand(s, p, b)?;
        let mut target = None;
        let mut out = if let Some(reflected) = self.shifted {
            y.shift(p, reflected);
            Domain::default()
        } else {
            let z = projection.operand(s, p, z)?;
            if x.root == z.root {
                y.shift_target(p, x.view, z.view)
            } else if y.root == z.root {
                x.shift_target(p, y.view, z.view)
            } else {
                target = s.free(z.id).then_some((z.root, z.view));
                z.domain
            }
        };
        if let Some(extra) = &self.extra {
            out.intersect_image(p, View::translation(zero()), &extra.fixed);
            for &(root, view) in &extra.sources {
                if let Some(current) = projection.roots.get(&root) {
                    out.intersect_image(p, view, current);
                }
            }
        }
        Some(Reading { x, y, out, target })
    }
}

enum Transfer<'a> {
    Product(&'a Product),
    Sum(&'a Equation),
    Order(&'a Comparison<'a>),
    Intersect(&'a Intersection),
}
impl Transfer<'_> {
    fn ports(&self) -> impl Iterator<Item = Id> + '_ {
        let (ports, extra): (&[Id], &[(Id, View)]) = match self {
            Self::Product(e) => (
                &e.ports,
                e.extra.as_ref().map_or(&[], |d| d.sources.as_slice()),
            ),
            Self::Sum(e) => (&e.ports, &[]),
            Self::Order(e) => (&e.ports, &[]),
            Self::Intersect(e) => (&[], &e.sources),
        };
        ports
            .iter()
            .copied()
            .chain(extra.iter().map(|&(root, _)| root))
    }
}

// The optional pass pays for both transfers and reader notifications.
// Hitting the graph quota just leaves some endpoints unknown. Running
// out of actual search steps instead propagates to the caller.
struct Sweep<'a> {
    quota: usize,
    left: &'a mut usize,
}

impl Sweep<'_> {
    fn pay(&mut self, n: usize) -> bool {
        if self.quota < n {
            return false;
        }
        self.quota -= n;
        *self.left = self.left.saturating_sub(n);
        *self.left != 0
    }
}

impl Projection {
    // Read an operand in its original coordinates. The root may have
    // acquired one endpoint or a translated exclusion from another slot.
    fn operand(&self, s: &State, p: &mut Pool, id: Id) -> Option<Operand> {
        debug_assert!(id < s.heap.len());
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

    // Compare f(r) with g(s). Applying f⁻¹ reverses a reflected
    // comparison. Collect bounds on r - σ*s, where f⁻¹ ∘ g has slope σ.
    // Looking up this difference by root pair avoids a Cartesian join.
    fn comparison_products(
        &self,
        s: &State,
        p: &mut Pool,
        products: &mut Vec<Product>,
        guards: &[Comparison<'_>],
        sums: &[Equation],
        intersections: &mut Vec<Intersection>,
    ) -> Differences {
        let mut differences = Differences::new();
        for guard in guards {
            let [a, b] = guard.ports;
            let left = self.forest.find(p, a);
            let right = self.forest.find(p, b);
            for (a, b, rev) in [(left, right, false), (right, left, true)] {
                guard.impose(p, a, b, rev, |key| {
                    &mut differences.entry(key).or_default().fixed
                });
            }
        }
        // A bounded third term in a+b=c is also a bound on a
        // difference. Use c−a=b, c−b=a, and a−(−b)=c.
        for e in sums {
            let mut ports = e.ports;
            if e.op == Op::Sub {
                ports.swap(0, 2);
            }
            let [Some(a), Some(b), Some(c)] = ports.map(|i| self.operand(s, p, i)) else {
                continue;
            };
            let neg_b = View::reflection(zero()).compose(p, b.view);
            for (left, right, rview, bound) in [
                (&c, &a, a.view, &b),
                (&c, &b, b.view, &a),
                (&a, &b, neg_b, &c),
            ] {
                if !s.free(left.id) || !s.free(right.id) {
                    continue;
                }
                let x = (left.root, left.view);
                let y = (right.root, rview);
                for ((r, f), (t, g), rev) in [(x, y, false), (y, x, true)] {
                    let relative = f.relative(p, g);
                    let move_by = View {
                        reflected: rev != f.reflected,
                        offset: relative.offset,
                    };
                    let d = differences.entry((r, t, relative.reflected)).or_default();
                    if s.free(bound.id) {
                        d.sources.push((bound.root, move_by.compose(p, bound.view)));
                    } else {
                        d.fixed.intersect_image(p, move_by, &bound.domain);
                    }
                }
            }
        }
        if differences.is_empty() {
            return differences;
        }
        // Seed the initial endpoints once. The same difference can
        // feed both a shifted factor and a common-target observation.
        for d in differences.values_mut() {
            for &(id, view) in &d.sources {
                if let Some(source) = self.roots.get(&id) {
                    d.fixed.intersect_bounds(p, view, source);
                }
            }
        }
        for i in 0..products.len() {
            let [x, y, z] = products[i].ports;
            if !s.free(z) {
                continue;
            }
            let (r, f) = self.forest.find(p, z);
            for (a, b) in [(x, y), (y, x)] {
                if !s.free(a) {
                    continue;
                }
                let (t, g) = self.forest.find(p, a);
                for reflected in [false, true] {
                    let Some(d) = differences.get_mut(&(r, t, reflected)) else {
                        continue;
                    };
                    if d.sources.len() > 1 {
                        let root = s.heap.len() + intersections.len();
                        intersections.push(Intersection {
                            root,
                            sources: std::mem::take(&mut d.sources),
                        });
                        d.sources.push((root, View::translation(zero())));
                    }
                    // At r = σ*s the output f(r) is h(g(s)), with
                    // h = f ∘ σ ∘ g⁻¹. Away from equality the difference
                    // is transported by the sign of f alone.
                    let sign = View {
                        reflected,
                        offset: zero(),
                    };
                    let inv = g.inverse(p);
                    let h = f.compose(p, sign).compose(p, inv);
                    let transform = View {
                        reflected: f.reflected,
                        offset: h.offset,
                    };
                    let mut extra = Box::<Restrictions>::default();
                    extra.fixed.intersect_image(p, transform, &d.fixed);
                    extra.include_sources(p, transform, d);
                    products.push(Product {
                        ports: [a, b, z],
                        shifted: Some(h.reflected),
                        extra: Some(extra),
                    });
                }
                if x == y {
                    break;
                }
            }
        }
        differences
    }

    // f(r) = ±(r−f⁻¹(0)). Sorting the two (root,zero) pairs leaves
    // only the product sign to transport between equivalent occurrences.
    fn share_products(
        &mut self,
        s: &State,
        p: &mut Pool,
        products: &mut [Product],
        differences: Differences,
    ) -> Result<Option<secants::Secants>, ()> {
        let mut slopes = secants::Secants::new(differences);
        let mut first = std::collections::HashMap::new();
        for i in 0..products.len() {
            let Some(Reading {
                x,
                y,
                out: d,
                target,
            }) = products[i].read(self, s, p)
            else {
                continue;
            };
            let a = x.axis(s, p);
            let b = y.axis(s, p);
            let key = if a.0 > b.0 || (a.0 == b.0 && p.less(b.1, a.1)) {
                [b, a]
            } else {
                [a, b]
            };
            let sign = x.view.reflected != y.view.reflected;
            // The comparison slot bounds a shifted product. Only an
            // original output can witness equality of signed targets.
            let source = target.map(secants::Source::Output).or_else(|| {
                let extra = products[i].extra.as_ref()?;
                debug_assert!(extra.sources.len() <= 1);
                extra.sources.first().copied().map(secants::Source::Shift)
            });
            slopes.observe(p, key, sign, &d, source);
            let (j, orientation) = *first.entry(key).or_insert((i, sign));
            if i != j {
                let change = View {
                    reflected: sign != orientation,
                    offset: zero(),
                };
                let (old, new) = products.split_at_mut(i);
                let shared = old[j].extra.get_or_insert_with(Default::default);
                shared.fixed.intersect_image(p, change, &d);
                let other = &new[0];
                if let Some(extra) = &other.extra {
                    shared.include_sources(p, change, extra);
                }
                if let Some((root, view)) = target {
                    shared.sources.push((root, change.compose(p, view)));
                }
            }
        }
        slopes.apply(p, &mut self.roots)
    }

    fn relations(
        &mut self,
        s: &State,
        p: &mut Pool,
        bounds: Domains,
        equations: &[Equation],
    ) -> (Vec<Product>, Vec<Equation>) {
        let products: Vec<_> = equations
            .iter()
            .filter(|e| e.op == Op::Mul)
            .map(|e| Product {
                ports: e.ports,
                shifted: None,
                extra: None,
            })
            .collect();
        for (id, d) in bounds {
            self.roots.entry(id).or_insert(d);
        }
        // A sum with a known port is already represented by the forest.
        // Keep the original equations for the separate region pass.
        let sums: Vec<_> = equations
            .iter()
            .copied()
            .filter(|e| e.op != Op::Mul && Forest::edge(s, p, *e).is_none())
            .collect();
        (products, sums)
    }

    // Before first-answer enumeration, shrink only the chosen window.
    // No projected coordinate or optional transfer enters the address.
    pub(in crate::solver) fn narrow(
        mut self,
        s: &State,
        p: &mut Pool,
        c: Constraints,
        id: Id,
        w: &mut Window,
        left: &mut usize,
    ) -> Result<(), ComparisonError> {
        let tests = c.first_comparison.map_or(0, |i| s.delayed.len() - i);
        *left = left
            .checked_sub(c.equations.len() + c.bounds.len() + tests)
            .ok_or(ComparisonError::Exhausted)?;
        // Stay within the ordinary inline seed width. Avoid repeatedly
        // translating long exclusion lists when a shared root wakes.
        let limit = Domain::limb_limit(p, std::iter::empty(), std::iter::empty());
        let small = |n| Domain::fits(p, n, limit / 2);
        if !small(w.base)
            || !self.forest.slots.iter().all(|node| small(node.edge.offset))
            || !c
                .equations
                .iter()
                .flat_map(|e| e.ports)
                .all(|i| match s.heap[i] {
                    Term::Free => true,
                    Term::Num(x) => small(x),
                    _ => false,
                })
        {
            return Ok(());
        }
        let default_low = c.bounds.get(&id).is_some_and(Domain::defaults_to_zero);
        let (products, sums) = self.relations(s, p, c.bounds, &c.equations);
        for d in self.roots.values_mut() {
            d.retain_bounds();
            d.limit(p, limit / 2);
        }
        let guards: Vec<_> = c
            .first_comparison
            .into_iter()
            .flat_map(|i| Comparison::active(s, i))
            .filter(|g| g.op != "!=")
            .collect();
        let rules: Vec<_> = products
            .iter()
            .map(Transfer::Product)
            .chain(sums.iter().map(Transfer::Sum))
            .chain(guards.iter().map(Transfer::Order))
            .collect();
        let mut queue = Incidence::new(&rules, |e| e.ports(), |x| self.forest.find(p, x).0);
        // A pass plus one notification and revisit per reader for each endpoint.
        let readers = queue.readers.values().map(Vec::len).sum::<usize>();
        let quota = rules.len() + 2 * (readers + readers);
        let mut sweep = Sweep { quota, left };
        let hit = self.drain(
            s,
            p,
            &mut queue,
            limit,
            &mut BTreeMap::new(),
            Some(&mut sweep),
        );
        if *left == 0 {
            return Err(ComparisonError::Exhausted);
        }
        hit.map_err(|_| ComparisonError::Impossible)?;
        if let (_, view, Some(d)) = self.coordinate(p, id) {
            // A default lower endpoint is an enumeration convention.
            if !default_low || d.image_low(p, view).is_some_and(|x| !p.negative(x)) {
                w.restrict(p, view, d, left)?;
            }
        }
        Ok(())
    }

    // Only a suspended frontier may acquire a new choice here. A wide
    // intermediate can still yield a short window on another input.
    pub fn arithmetic_choice(
        mut self,
        s: &State,
        p: &mut Pool,
        bounds: Domains,
        equations: &[Equation],
    ) -> Result<Arithmetic, ()> {
        let (mut products, sums) = self.relations(s, p, bounds, equations);
        let guards: Vec<_> = Comparison::active(s, 0).collect();
        let mut intersections = Vec::new();
        let differences = if !products.is_empty()
            && (!guards.is_empty() || !sums.is_empty())
            && products.iter().any(|e| s.free(e.ports[2]))
        {
            self.comparison_products(s, p, &mut products, &guards, &sums, &mut intersections)
        } else {
            Differences::new()
        };
        let late = if products.len() > 1 {
            self.share_products(s, p, &mut products, differences)?
        } else {
            None
        };
        let rules: Vec<_> = products
            .iter()
            .map(Transfer::Product)
            .chain(sums.iter().map(Transfer::Sum))
            .chain(guards.iter().map(Transfer::Order))
            .chain(intersections.iter().map(Transfer::Intersect))
            .collect();
        let mut queue = Incidence::new(&rules, |e| e.ports(), |id| self.forest.find(p, id).0);
        // A cycle can narrow a very wide interval one unit at a time.
        // Limit extra numerical notifications per root by the initial
        // integer size, independent of the width of the search space.
        // Exhaustion never removes a value or suppresses a new sign.
        let values = s
            .heap
            .iter()
            .filter_map(|t| if let Term::Num(n) = t { Some(*n) } else { None });
        let limit = Domain::limb_limit(p, values, self.roots.values());
        let mut remaining = BTreeMap::new();
        if let Some((id, choice)) = self.drain(s, p, &mut queue, limit, &mut remaining, None)? {
            return Ok(Arithmetic::Choice(id, choice));
        }
        if let Some((id, choice)) = self.sparse_products(s, p, &products)? {
            return Ok(Arithmetic::Choice(id, choice));
        }
        if let Some((id, choice)) = self.additive_choice(s, p, equations, &guards)? {
            return Ok(Arithmetic::Choice(id, choice));
        }
        // A scale or sum can supply an endpoint long after the first
        // secant observations. Only an otherwise unresolved frontier
        // pays for the affected groups. Keep the same queue and credit.
        if let Some(late) = late {
            let changed = late.refresh(p, &mut self.roots, limit)?;
            if !changed.is_empty() {
                for root in changed {
                    queue.wake(root);
                }
                if let Some((id, choice)) =
                    self.drain(s, p, &mut queue, limit, &mut remaining, None)?
                {
                    return Ok(Arithmetic::Choice(id, choice));
                }
            }
        }
        // Keep the original signed views and the same coefficient
        // limit. Only the caller knows which waits are scalar goals.
        Ok(Arithmetic::Suspended(self, limit))
    }

    fn drain(
        &mut self,
        s: &State,
        p: &mut Pool,
        queue: &mut Incidence<'_, Transfer<'_>>,
        limit: usize,
        remaining: &mut BTreeMap<Id, usize>,
        mut sweep: Option<&mut Sweep>,
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let mut candidates = std::collections::BTreeSet::new();
        let mut hints = Vec::with_capacity(3);
        while let Some(rule) = queue.pop() {
            if sweep.as_deref_mut().is_some_and(|w| !w.pay(1)) {
                return Ok(None);
            }
            match rule {
                Transfer::Intersect(group) => {
                    let mut current = Domain::default();
                    for &(id, view) in &group.sources {
                        if let Some(domain) = self.roots.get(&id) {
                            current.intersect_image(p, view, domain);
                        }
                    }
                    hints.push((None, group.root, View::translation(zero()), current));
                }
                Transfer::Order(g) => {
                    let [Some(a), Some(b)] = g.ports.map(|id| self.operand(s, p, id)) else {
                        continue;
                    };
                    let [left, right] = Domain::exchange(p, g.op, &a.domain, &b.domain);
                    a.record(s, &mut hints, left);
                    b.record(s, &mut hints, right);
                }
                Transfer::Sum(eq) => {
                    let mut ids = eq.ports;
                    if eq.op == Op::Sub {
                        ids.swap(0, 2);
                    }
                    let [Some(a), Some(b), Some(z)] = ids.map(|id| self.operand(s, p, id)) else {
                        continue;
                    };
                    let [left, right, out] = Domain::addition(p, &a.domain, &b.domain, &z.domain);
                    a.record(s, &mut hints, left);
                    b.record(s, &mut hints, right);
                    z.record(s, &mut hints, out);
                }
                Transfer::Product(e) => {
                    let Some(Reading { x, y, out, target }) = e.read(self, s, p) else {
                        continue;
                    };
                    if out.empty(p) {
                        return Err(());
                    }
                    if let Some((root, view)) = target {
                        // Invert a terminal quadratic directly. Forming
                        // its image first can enumerate impossible values
                        // only to solve each for the same input again.
                        if x.root != y.root || queue.shared(root) {
                            let relative = (x.root == y.root).then(|| {
                                let inv = x.view.inverse(p);
                                y.view.compose(p, inv)
                            });
                            let image = Domain::product(p, &x.domain, &y.domain, relative);
                            hints.push((Some(e.ports[2]), root, view, image));
                        }
                    }
                    for (a, b) in [(&x, &y), (&y, &x)] {
                        if !s.free(a.id) {
                            continue;
                        }
                        let mut hint = Domain::default();
                        if a.root == b.root {
                            let inv = a.view.inverse(p);
                            let relative = b.view.compose(p, inv);
                            if let Some((target, _)) = out.endpoints().filter(|(lo, hi)| lo == hi) {
                                if sweep.is_some() {
                                    return Ok(None);
                                }
                                return Ok(Some((
                                    a.id,
                                    relative.product_roots(p, &a.domain, target),
                                )));
                            }
                            hint.quadratic(p, &out, relative)?;
                        } else {
                            hint.factor(p, &out, &b.domain)?;
                        }
                        if sweep.is_none() && !out.allows(p, zero()) && a.domain.allows(p, zero()) {
                            hint.exclude(&[zero()]);
                        }
                        a.record(s, &mut hints, hint);
                        if a.root == b.root {
                            break;
                        }
                    }
                }
            }
            for (id, root, view, mut hint) in hints.drain(..) {
                let d = self.roots.entry(root).or_default();
                let before = d.progress(p);
                let extent = d.extent();
                if let Some(slot) = id {
                    debug_assert!(slot < s.heap.len() && root < s.heap.len());
                    hint.limit(p, limit);
                    let inv = view.inverse(p);
                    if sweep.is_some() {
                        d.intersect_bounds(p, inv, &hint);
                    } else {
                        d.intersect_image(p, inv, &hint);
                        candidates.insert(slot);
                    }
                } else {
                    debug_assert!(root >= s.heap.len());
                    *d = hint;
                }
                if d.empty(p) {
                    return Err(());
                }
                if before == d.progress(p) {
                    if extent == d.extent() {
                        continue;
                    }
                    let credit = remaining.entry(root).or_insert(limit);
                    if *credit == 0 {
                        continue;
                    }
                    *credit -= 1;
                }
                if sweep
                    .as_deref_mut()
                    .is_some_and(|w| !w.pay(queue.readers.get(&root).map_or(0, Vec::len)))
                {
                    return Ok(None);
                }
                queue.wake(root);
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
        Ok(None)
    }

    // Only when every enclosing window failed, subtract the intervals
    // ruled out by lower square bounds. Work in the common root for
    // intersection, then rank in the same coordinate as affine refinement.
    fn sparse_products(
        &self,
        s: &State,
        p: &mut Pool,
        products: &[Product],
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let mut groups = BTreeMap::new();
        for e in products {
            let Some(Reading {
                x: a, y: b, out, ..
            }) = e.read(self, s, p)
            else {
                continue;
            };
            if !s.free(a.id) || a.root != b.root || a.domain.endpoints().is_none() {
                continue;
            }
            let root = a.root;
            let inv = a.view.inverse(p);
            let relative = b.view.compose(p, inv);
            let Some(cut) = out.quadratic_gap(p, relative) else {
                continue;
            };
            groups
                .entry(root)
                .or_insert_with(|| (root, Vec::new()))
                .1
                .push(inv.interval(p, cut));
        }
        self.ranked_choice(s, p, groups)
    }

    fn ranked_choice(
        &self,
        s: &State,
        p: &mut Pool,
        mut groups: RootCuts,
    ) -> Result<Option<(Id, Candidates)>, ()> {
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
}
