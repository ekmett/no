//! Recover choices from multiplication only after ordinary windows
//! and signed affine refinement have both failed.
use super::super::{scalar_op, Goal, Incidence, RankedRuns};
use super::*;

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
        let out = if let Some((reflected, d)) = &self.shifted {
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
        Some((x, y, out))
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
    fn comparison_products(&self, s: &State, p: &mut Pool, products: &mut Vec<Product>) {
        let mut differences = BTreeMap::<_, Domain>::new();
        for job in &s.delayed {
            let Goal::Run(i) = *job else { continue };
            let Term::Call(name, args) = &s.heap[s.get(i)] else {
                continue;
            };
            let [a, b] = args[..] else { continue };
            let op = scalar_op(name);
            if !matches!(op, "<" | ">" | "<=" | ">=" | "!=") || !s.free(a) || !s.free(b) {
                continue;
            }
            let left = self.forest.find(p, s.get(a));
            let right = self.forest.find(p, s.get(b));
            for ((r, f), (t, g), rev) in [(left, right, false), (right, left, true)] {
                let relative = f.inverse(p).compose(p, g);
                differences
                    .entry((r, t, relative.reflected))
                    .or_default()
                    .compare(p, op, rev != f.reflected, relative.offset);
            }
        }
        if differences.is_empty() {
            return;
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
                    });
                }
                if x == y {
                    break;
                }
            }
        }
    }

    // Only a suspended frontier may acquire a new choice here. A wide
    // intermediate can still yield a short window on another input.
    pub fn product_choice(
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
            })
            .collect();
        if products.is_empty() {
            return Ok(None);
        }
        for (id, d) in bounds {
            self.roots.entry(id).or_insert(d);
        }
        if let Some(choice) = self.propagate(s, p, &products)? {
            return Ok(Some(choice));
        }
        let original = products.len();
        self.comparison_products(s, p, &mut products);
        if products.len() == original {
            return Ok(None);
        }
        self.propagate(s, p, &products)
    }

    fn propagate(
        &mut self,
        s: &State,
        p: &mut Pool,
        products: &[Product],
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let mut queue = Incidence::new(products.iter(), |e| {
            e.ports.map(|id| self.forest.find(p, id).0)
        });
        let mut candidates = std::collections::BTreeSet::new();
        while let Some(e) = queue.todo.pop() {
            let Some((x, y, out)) = e.read(self, s, p) else {
                continue;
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
