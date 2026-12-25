//! Recover choices only after ordinary windows and signed affine
//! refinement have both failed. Start with inverse products, then
//! admit shifted comparisons and finally the mixed system. Each
//! expansion starts only if its predecessor had no finite choice.
use super::super::{scalar_op, Goal, Incidence, RankedRuns};
use super::*;

#[path = "forms.rs"]
mod forms;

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

struct Product {
    ports: [Id; 3],
    // For a comparison x*y ⋈ t*x + b, the same relation holds
    // between x*(y-t) and b. The original equation remains active.
    shifted: Option<(bool, Box<Domain>)>,
    // Other occurrences of the same signed product, in these coordinates.
    common: Option<Box<Domain>>,
}

impl Product {
    fn read(
        &self,
        projection: &Projection,
        s: &State,
        p: &mut Pool,
    ) -> Option<(Operand, Operand, Domain)> {
        let [a, b, z] = self.ports;
        let mut x = projection.operand(s, p, a)?;
        let mut y = projection.operand(s, p, b)?;
        let mut out = if let Some((reflected, d)) = &self.shifted {
            y.shift(p, *reflected);
            d.as_ref().clone()
        } else {
            let z = projection.operand(s, p, z)?;
            if x.root == z.root {
                y.shift_target(p, x.view, z.view)
            } else if y.root == z.root {
                x.shift_target(p, y.view, z.view)
            } else {
                z.domain
            }
        };
        if let Some(d) = &self.common {
            out.intersect_image(p, View::translation(zero()), d);
        }
        Some((x, y, out))
    }
}

// Each key is an affine representative. Its closed exclusions stay
// in root coordinates until ranked_choice restores the original slot.
type RootCuts = BTreeMap<Id, (Id, Vec<(Word, Word)>)>;

struct Comparison<'a> {
    ports: [Id; 2],
    op: &'a str,
}

impl<'a> Comparison<'a> {
    fn collect(s: &'a State) -> Vec<Self> {
        let mut guards = vec![];
        for job in &s.delayed {
            let Goal::Run(i) = *job else { continue };
            let Term::Call(name, args) = &s.heap[s.get(i)] else {
                continue;
            };
            let [a, b] = args[..] else { continue };
            let op = scalar_op(name);
            if matches!(op, "<" | ">" | "<=" | ">=" | "!=") && s.free(a) && s.free(b) {
                guards.push(Self {
                    ports: [s.get(a), s.get(b)],
                    op,
                });
            }
        }
        guards
    }
}

enum Transfer<'a> {
    Inverse(&'a Product),
    Equation(&'a Equation),
    Order(&'a Comparison<'a>),
}
impl Transfer<'_> {
    fn ports(&self) -> &[Id] {
        match self {
            Self::Inverse(e) => &e.ports,
            Self::Equation(e) => &e.ports,
            Self::Order(e) => &e.ports,
        }
    }
}

impl Projection {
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
    ) {
        let mut differences = BTreeMap::<_, Domain>::new();
        for &Comparison { ports: [a, b], op } in guards {
            let left = self.forest.find(p, a);
            let right = self.forest.find(p, b);
            for ((r, f), (t, g), rev) in [(left, right, false), (right, left, true)] {
                let relative = f.inverse(p).compose(p, g);
                differences
                    .entry((r, t, relative.reflected))
                    .or_default()
                    .compare(p, op, rev != f.reflected, relative.offset);
            }
        }
        // A bounded third term in a+b=c is also a bound on a
        // difference. Use c−a=b, c−b=a, and a−(−b)=c.
        for e in sums.iter().filter(|e| e.op != Op::Mul) {
            let mut ports = e.ports;
            if e.op == Op::Sub {
                ports.swap(0, 2);
            }
            let [Some(a), Some(b), Some(c)] = ports.map(|i| self.operand(s, p, i)) else {
                continue;
            };
            let neg_b = View::reflection(zero()).compose(p, b.view);
            for (left, right, rview, bound) in [
                (&c, &a, a.view, &b.domain),
                (&c, &b, b.view, &a.domain),
                (&a, &b, neg_b, &c.domain),
            ] {
                if !s.free(left.id)
                    || !s.free(right.id)
                    || (!bound.bounded_below() && !bound.bounded_above() && bound.allows(p, zero()))
                {
                    continue;
                }
                let x = (left.root, left.view);
                let y = (right.root, rview);
                for ((r, f), (t, g), rev) in [(x, y, false), (y, x, true)] {
                    let relative = f.inverse(p).compose(p, g);
                    let move_by = View {
                        reflected: rev != f.reflected,
                        offset: relative.offset,
                    };
                    differences
                        .entry((r, t, relative.reflected))
                        .or_default()
                        .intersect_image(p, move_by, bound);
                }
            }
        }
        if differences.is_empty() {
            return;
        }
        for i in 0..products.len() {
            if products[i].shifted.is_some() {
                continue;
            }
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
                    let Some(d) = differences.get(&(r, t, reflected)) else {
                        continue;
                    };
                    // At r = σ*s the output f(r) is h(g(s)), with
                    // h = f ∘ σ ∘ g⁻¹. Away from equality the difference
                    // is transported by the sign of f alone.
                    let sign = View {
                        reflected,
                        offset: zero(),
                    };
                    let inv = g.inverse(p);
                    let h = f.compose(p, sign).compose(p, inv);
                    let mut out = Domain::default();
                    out.intersect_image(
                        p,
                        View {
                            reflected: f.reflected,
                            offset: h.offset,
                        },
                        d,
                    );
                    products.push(Product {
                        ports: [a, b, z],
                        shifted: Some((h.reflected, Box::new(out))),
                        common: None,
                    });
                }
                if x == y {
                    break;
                }
            }
        }
    }

    // f(r) = ±(r−f⁻¹(0)). Sorting the two (root,zero) pairs leaves
    // only the product sign to transport between equivalent occurrences.
    fn share_products(&self, s: &State, p: &mut Pool, products: &mut [Product]) {
        let mut first = std::collections::HashMap::new();
        for i in 0..products.len() {
            let Some((x, y, d)) = products[i].read(self, s, p) else {
                continue;
            };
            let a = (x.root, x.view.inverse(p).eval(p, zero()));
            let b = (y.root, y.view.inverse(p).eval(p, zero()));
            let key = if a.0 > b.0 || (a.0 == b.0 && p.less(b.1, a.1)) {
                [b, a]
            } else {
                [a, b]
            };
            let sign = x.view.reflected != y.view.reflected;
            let (j, orientation) = *first.entry(key).or_insert((i, sign));
            if i != j {
                let change = View {
                    reflected: sign != orientation,
                    offset: zero(),
                };
                products[j]
                    .common
                    .get_or_insert_with(Default::default)
                    .intersect_image(p, change, &d);
            }
        }
    }

    // Only a suspended frontier may acquire a new choice here. A wide
    // intermediate can still yield a short window on another input.
    pub fn arithmetic_choice(
        mut self,
        s: &State,
        p: &mut Pool,
        bounds: Domains,
        equations: &[Equation],
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let mut products: Vec<_> = equations
            .iter()
            .filter(|e| e.op == Op::Mul)
            .map(|e| Product {
                ports: e.ports,
                shifted: None,
                common: None,
            })
            .collect();
        for (id, d) in bounds {
            self.roots.entry(id).or_insert(d);
        }
        if !products.is_empty() {
            if let Some(choice) = self.propagate(s, p, &products, &[], &[])? {
                return Ok(Some(choice));
            }
        }
        let guards = Comparison::collect(s);
        if !products.is_empty() && !guards.is_empty() {
            let original = products.len();
            self.comparison_products(s, p, &mut products, &guards, &[]);
            if products.len() != original {
                if let Some(choice) = self.propagate(s, p, &products, &[], &[])? {
                    return Ok(Some(choice));
                }
            }
        }
        if !products.is_empty() {
            self.comparison_products(s, p, &mut products, &[], equations);
            self.share_products(s, p, &mut products);
        }
        if let Some(choice) = self.propagate(s, p, &products, equations, &guards)? {
            return Ok(Some(choice));
        }
        self.additive_choice(s, p, equations, &guards)
    }

    fn propagate(
        &mut self,
        s: &State,
        p: &mut Pool,
        products: &[Product],
        equations: &[Equation],
        guards: &[Comparison<'_>],
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let rules: Vec<_> = products
            .iter()
            .map(Transfer::Inverse)
            .chain(equations.iter().map(Transfer::Equation))
            .chain(guards.iter().map(Transfer::Order))
            .collect();
        let mut queue = Incidence::new(rules.iter(), |e| e.ports(), |id| self.forest.find(p, id).0);
        let mut candidates = std::collections::BTreeSet::new();
        // Only the forward pass can grow an endpoint by repeatedly
        // multiplying inferred values. Preserve all original bounds.
        let limit = (!equations.is_empty() || !guards.is_empty()).then(|| {
            let values =
                s.heap
                    .iter()
                    .filter_map(|t| if let Term::Num(n) = t { Some(*n) } else { None });
            Domain::limb_limit(p, values, self.roots.values())
        });
        let mut hints = Vec::with_capacity(3);
        while let Some(rule) = queue.todo.pop() {
            let mut record = |a: &Operand, hint: Domain| {
                if s.free(a.id) {
                    hints.push((a.id, a.root, a.view, hint));
                }
            };
            match rule {
                Transfer::Order(g) => {
                    let [Some(a), Some(b)] = g.ports.map(|id| self.operand(s, p, id)) else {
                        continue;
                    };
                    let [left, right] = Domain::exchange(p, g.op, &a.domain, &b.domain);
                    record(&a, left);
                    record(&b, right);
                }
                Transfer::Equation(eq) => {
                    let mut ids = eq.ports;
                    if eq.op == Op::Sub {
                        ids.swap(0, 2);
                    }
                    let [Some(a), Some(b), Some(z)] = ids.map(|id| self.operand(s, p, id)) else {
                        continue;
                    };
                    if eq.op == Op::Mul {
                        let relative = (a.root == b.root).then(|| {
                            let inv = a.view.inverse(p);
                            b.view.compose(p, inv)
                        });
                        record(&z, Domain::product(p, &a.domain, &b.domain, relative));
                    } else {
                        let [left, right, out] =
                            Domain::addition(p, &a.domain, &b.domain, &z.domain);
                        record(&a, left);
                        record(&b, right);
                        record(&z, out);
                    }
                }
                Transfer::Inverse(e) => {
                    let Some((x, y, out)) = e.read(self, s, p) else {
                        continue;
                    };
                    if out.empty(p) {
                        return Err(());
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
                                return Ok(Some((
                                    a.id,
                                    relative.product_roots(p, &a.domain, target),
                                )));
                            }
                            hint.quadratic(p, &out, relative)?;
                        } else {
                            hint.factor(p, &out, &b.domain)?;
                        }
                        if !out.allows(p, zero()) && a.domain.allows(p, zero()) {
                            hint.exclude(&[zero()]);
                        }
                        record(a, hint);
                        if a.root == b.root {
                            break;
                        }
                    }
                }
            }
            for (id, root, view, mut hint) in hints.drain(..) {
                if let Some(n) = limit {
                    hint.limit(p, n);
                }
                let d = self.roots.entry(root).or_default();
                let before = d.progress(p);
                let inv = view.inverse(p);
                d.intersect_image(p, inv, &hint);
                if d.empty(p) {
                    return Err(());
                }
                if before != d.progress(p) {
                    queue.wake(root);
                }
                candidates.insert(id);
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
        self.sparse_products(s, p, products)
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
            let Some((a, b, out)) = e.read(self, s, p) else {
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
