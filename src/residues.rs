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

// Intersect products at their common output root. A seeded sweep
// consumes this table. Otherwise the existing product pass uses it.
// One root needs no allocation. Nothing survives the current branch.
#[derive(Default)]
pub(super) struct Products {
    first: Option<(Id, u64)>,
    others: BTreeMap<Id, u64>,
}

impl Products {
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
        for eq in equations {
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
            if mask != u64::MAX && self.free(id) {
                if let (Op::Mul, Some(table)) = (eq.op, products.as_mut()) {
                    if let Some(view) = projection.residue_view(p, id) {
                        table.meet(view, mask)?;
                    }
                }
                masks.0.insert(id, mask);
            }
        }
        Ok(())
    }
}
