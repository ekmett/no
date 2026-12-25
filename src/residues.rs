//! One forward sweep before DFS branches. Every solution v must retain
//! bit (v[i] mod 64) in mask i. Reduction commutes with +, - and *, so
//! a signed unit relation pairs each left residue with one right
//! residue. Definitions of the same output meet by intersection.
//! Only emptiness refutes.
use super::{affine::Projection, Equation, Id, Pool, State, Term};
use crate::scalar::{pull_residues, Op};
use std::collections::{BTreeMap, HashMap};

pub(super) const PERIOD: usize = u64::BITS as usize;

#[derive(Default)]
pub(super) struct Support(HashMap<Id, u64>);

impl Support {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    // Translating an interval rotates its mask. Delete holes before
    // rotating, while each offset still has a unique representative.
    pub fn seed(&mut self, id: Id, base: u32, high: usize, excluded: &[usize]) {
        if high >= PERIOD {
            return;
        }
        let mut mask = u64::MAX >> (PERIOD - 1 - high);
        for &i in excluded {
            if i <= high {
                mask &= !(1 << i);
            }
        }
        self.0.insert(id, mask.rotate_left(base));
    }

    fn lookup(&self, s: &State, p: &Pool, id: Id) -> u64 {
        match s.heap[id] {
            Term::Num(n) => 1 << p.residue64(n),
            _ => self.0.get(&id).copied().unwrap_or(u64::MAX),
        }
    }
}

// Only a mix of literal scalings and products of distinct variables
// can benefit. Bound the whole join before allocating or sorting it.
#[derive(Default)]
pub(super) struct Shape {
    scales: u8,
    pairs: u8,
}

enum Row {
    Scale(Id, Id, super::Word),
    Product(Id, Id, Id),
}

impl Row {
    fn read(s: &State, [x, y, z]: [Id; 3]) -> Option<Self> {
        use Term::{Free, Num};
        match (&s.heap[x], &s.heap[y], &s.heap[z]) {
            (Free, Num(k), Free) => Some(Self::Scale(x, z, *k)),
            (Num(k), Free, Free) => Some(Self::Scale(y, z, *k)),
            (Free, Free, Free) if x != y => Some(Self::Product(x, y, z)),
            _ => None,
        }
    }
}

impl Shape {
    pub(super) fn note(&mut self, s: &State, ports: [Id; 3]) {
        let count = match Row::read(s, ports) {
            Some(Row::Scale(..)) => &mut self.scales,
            Some(Row::Product(..)) => &mut self.pairs,
            None => return,
        };
        *count = count.saturating_add(1);
    }

    fn reserve(&self) -> Option<Vec<Occurrence>> {
        let n = usize::from(self.scales) + usize::from(self.pairs);
        if self.scales == 0 || self.pairs == 0 || n > PERIOD {
            return None;
        }
        let mut rows = Vec::new();
        rows.try_reserve_exact(n).ok()?;
        Some(rows)
    }
}

#[derive(Ord, PartialOrd, Eq, PartialEq)]
struct Occurrence {
    roots: [Id; 2],
    position: usize,
}

// Given a = left(x), b = k*a and y = right(b), one value of x
// determines y even for an even k. Never invert the multiplier.
fn image(k: u32, (flip, a): (bool, u32), (reverse, b): (bool, u32)) -> u64 {
    let scale = if reverse { k.wrapping_neg() } else { k };
    let slope = if flip { scale.wrapping_neg() } else { scale };
    let offset = b.wrapping_add(scale.wrapping_mul(a));
    let mut out = 0;
    for x in 0..u64::BITS {
        let y = slope.wrapping_mul(x).wrapping_add(offset);
        out |= 1u64.rotate_left(x.wrapping_mul(y));
    }
    out
}

// Intersect products at their common output root. A seeded sweep
// consumes this table. Otherwise the existing product pass uses it.
// The first root stays inline. Nothing survives the current branch.
#[derive(Default)]
pub(super) struct Products {
    first: Option<(Id, u64)>,
    others: BTreeMap<Id, u64>,
    rows: Option<Vec<Occurrence>>,
}

impl Products {
    pub(super) fn start(shape: Option<&Shape>) -> Self {
        Self {
            rows: shape.and_then(Shape::reserve),
            ..Self::default()
        }
    }

    pub(super) fn note(&mut self, s: &State, ports: [Id; 3], position: usize) {
        if let Some(rows) = self.rows.as_mut() {
            if Row::read(s, ports).is_some() {
                // Decline the whole join if the count no longer agrees.
                if rows.len() == rows.capacity() || rows.len() >= PERIOD {
                    self.rows = None;
                    return;
                }
                rows.push(Occurrence {
                    roots: [0; 2],
                    position,
                });
            }
        }
    }

    // Wait for the cheaper signed-root tests. Each remaining product
    // gets at most one additional 64-residue image. For each pair take the
    // first scale in equation order. This can miss contradictions on
    // other edges, but every solution must satisfy the chosen one.
    pub(super) fn finish(
        mut self,
        s: &State,
        p: &Pool,
        equations: &[Equation],
        projection: &Projection,
    ) -> Result<(), ()> {
        let Some(mut rows) = self.rows.take() else {
            return Ok(());
        };
        let entry = |o: &Occurrence| Row::read(s, equations[o.position].ports);
        let mut scales = 0;
        rows.retain_mut(|o| {
            let (x, y, output) = match entry(o) {
                Some(Row::Scale(x, z, _)) => (x, z, None),
                Some(Row::Product(x, y, z)) => (x, y, Some(z)),
                None => return false,
            };
            let Some(key) = projection.product_roots(x, y, output) else {
                return false;
            };
            o.roots = key;
            scales += usize::from(output.is_none());
            true
        });
        if scales == 0 || scales == rows.len() {
            return Ok(());
        }
        rows.sort_unstable();
        for group in rows.chunk_by(|a, b| a.roots == b.roots) {
            let Some((a, b, k)) = group.iter().find_map(|o| match entry(o)? {
                Row::Scale(a, b, k) => Some((a, b, p.residue64(k))),
                _ => None,
            }) else {
                continue;
            };
            for o in group {
                let Some(Row::Product(x, y, z)) = entry(o) else {
                    continue;
                };
                let Some(view) = projection.residue_view(p, z) else {
                    continue;
                };
                let by = |x, y| {
                    Some((
                        projection.residue_link(p, x, a)?,
                        projection.residue_link(p, b, y)?,
                    ))
                };
                if let Some((left, right)) = by(x, y).or_else(|| by(y, x)) {
                    self.meet(view, image(k, left, right))?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn meet(
        &mut self,
        (root, reflected, shift): (Id, bool, u32),
        mask: u64,
    ) -> Result<(), ()> {
        let pulled = pull_residues(mask, reflected, shift);
        let (id, first) = self.first.get_or_insert((root, u64::MAX));
        let prior = if *id == root {
            first
        } else {
            self.others.entry(root).or_insert(u64::MAX)
        };
        *prior &= pulled;
        (*prior != 0).then_some(()).ok_or(())
    }
}

impl State {
    pub(super) fn residue_support(
        &self,
        p: &Pool,
        mut masks: Support,
        equations: &[Equation],
        projection: &Projection,
        mut products: Option<Products>,
    ) -> Result<(), ()> {
        for (i, eq) in equations.iter().enumerate() {
            let [left, right, id] = eq.ports;
            let x = masks.lookup(self, p, left);
            let y = masks.lookup(self, p, right);
            let link = if left != right
                && matches!(self.heap[left], Term::Free)
                && matches!(self.heap[right], Term::Free)
            {
                projection.residue_link(p, left, right)
            } else {
                None
            };
            let image = match link {
                Some((flip, shift)) => eq.op.linked_residues(x, y, flip, shift),
                None => eq.op.wire_residues(x, y, left == right),
            };
            let mask = image & masks.lookup(self, p, id);
            if mask == 0 {
                return Err(());
            }
            if let (Op::Mul, Some(table)) = (eq.op, products.as_mut()) {
                table.note(self, eq.ports, i);
            }
            if mask != u64::MAX && self.free(id) {
                if let (Op::Mul, Some(table)) = (eq.op, products.as_mut()) {
                    if let Some(view) = projection.residue_view(p, id) {
                        table.meet(view, mask)?;
                    }
                }
                masks.0.insert(id, mask);
            }
        }
        if let Some(table) = products {
            table.finish(self, p, equations, projection)?;
        }
        Ok(())
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../tests/bench/residues.rs"]
mod comparison;
