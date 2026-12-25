//! A single forward sweep of delayed arithmetic before DFS branches.
//! For every solution v, bit (v[i] mod 64) belongs to the mask of i.
//! Reduction commutes with + and *, so taking the Cartesian image preserves
//! this invariant, even for aliased operands. Every definition of an output
//! must hold, hence masks meet by intersection. Only emptiness refutes.
use super::{Domain, Goal, Id, State, Term};
use std::collections::HashMap;

fn bit(v: usize) -> u64 {
    1u64.rotate_left(v as u32)
}

fn interval(d: &Domain) -> u64 {
    let Some(lo) = d.low else {
        return u64::MAX;
    };
    if lo > d.high {
        return 0;
    }
    if d.high - lo >= 64 {
        return u64::MAX;
    }
    // A hole removes a residue only if its representative is unique.
    let mut mask = (u64::MAX >> (63 - (d.high - lo))).rotate_left(lo as u32);
    for &v in &d.excluded {
        if lo <= v && v <= d.high {
            mask &= !bit(v);
        }
    }
    mask
}

fn image(product: bool, mut x: u64, y: u64) -> u64 {
    // Limit work on dense products to one word's worth of pairs.
    if product && x.count_ones() * y.count_ones() > 64 {
        return u64::MAX;
    }
    let mut out = 0;
    while x != 0 {
        let a = x.trailing_zeros();
        x &= x - 1;
        if product {
            let mut ys = y;
            while ys != 0 {
                out |= 1u64.rotate_left(a * ys.trailing_zeros());
                ys &= ys - 1;
            }
        } else {
            out |= y.rotate_left(a);
        }
    }
    out
}

impl State {
    pub(super) fn residue_support(&self, bounds: &[Domain], intervals: &[Id]) -> bool {
        // Only explicit, nonnegative intervals can seed a mask. The default
        // lower bound used to enumerate a free variable is not a constraint.
        let mut masks = HashMap::new();
        for &id in intervals {
            masks.entry(id).or_insert_with(|| interval(&bounds[id]));
        }
        for &goal in &self.delayed {
            let Goal::Run(i) = goal else { continue };
            let Term::Define(output, rhs) = self.heap[i] else {
                continue;
            };
            let Term::Call(op, args) = &self.heap[rhs] else {
                continue;
            };
            if args.len() != 2 || !matches!(op.as_str(), "+" | "*") {
                continue;
            }
            let lookup = |id| match self.heap[id] {
                Term::Num(n) => n.index_value().map(bit),
                _ => masks.get(&id).copied(),
            };
            let (Some(x), Some(y)) = (lookup(self.get(args[0])), lookup(self.get(args[1]))) else {
                continue;
            };
            let id = self.get(output);
            let mask = image(op == "*", x, y) & lookup(id).unwrap_or(u64::MAX);
            if mask == 0 {
                return false;
            }
            if self.free(id) {
                masks.insert(id, mask);
            }
        }
        true
    }
}
