//! Exact prefixes keep their rational window in the caller's number pool.
//! Solver choices use a separate pool with the checked program's interned
//! prefix. Move the window across that boundary and back before reporting.
use super::{Decoder, Pool};

impl Decoder {
    pub(crate) fn transfer(&mut self, from: &Pool, to: &mut Pool) {
        if self.range.is_none() {
            for w in [&mut self.left, &mut self.scale, &mut self.lo, &mut self.den] {
                *w = to.import(from, *w);
            }
        }
    }
}
