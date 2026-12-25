//! One forward sweep before DFS branches. Every solution v must retain
//! bit (v[i] mod 64) in mask i. Reduction commutes with +, - and *, so
//! the Cartesian image is sound even for shared inputs. Definitions of
//! the same output meet by intersection. Only emptiness refutes.
use super::{arithmetic, Goal, Id, Pool, State, Term};
use std::collections::HashMap;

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

fn image(op: &str, x: u64, mut y: u64) -> u64 {
    // Limit work on dense products to one word's worth of pairs.
    if op == "*" && x.count_ones() * y.count_ones() > u64::BITS {
        return u64::MAX;
    }
    let mut out = 0;
    while y != 0 {
        let b = y.trailing_zeros();
        y &= y - 1;
        match op {
            "+" => out |= x.rotate_left(b),
            "-" => out |= x.rotate_right(b),
            "*" => {
                let mut xs = x;
                while xs != 0 {
                    out |= 1u64.rotate_left(b * xs.trailing_zeros());
                    xs &= xs - 1;
                }
            }
            _ => unreachable!(),
        }
        if out == u64::MAX {
            break;
        }
    }
    out
}

impl State {
    pub(super) fn residue_support(&self, p: &Pool, mut masks: Support) -> bool {
        for &goal in &self.delayed {
            let Goal::Run(i) = goal else { continue };
            let Term::Define(output, rhs) = self.heap[i] else {
                continue;
            };
            let Term::Call(name, args) = &self.heap[rhs] else {
                continue;
            };
            let [left, right] = args[..] else { continue };
            let Some(op @ ("+" | "-" | "*")) = arithmetic(name, args.len()) else {
                continue;
            };
            let x = masks.lookup(self, p, self.get(left));
            let y = masks.lookup(self, p, self.get(right));
            let id = self.get(output);
            let mask = image(op, x, y) & masks.lookup(self, p, id);
            if mask == 0 {
                return false;
            }
            if mask != u64::MAX && self.free(id) {
                masks.0.insert(id, mask);
            }
        }
        true
    }
}
