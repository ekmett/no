//! Feasibility of one allDifferent goal with finite natural domains.
//! A successful matching supplies no assignments or LF evidence.
use super::{db::Support, Constraints, Id};

// Check the proposed Hall witness against the original domains. Count
// every wire whose whole domain lies inside the cut, independent of
// which owners the matching search visited. A tie proves nothing.
fn shortage(rows: &[u64], seen: u64) -> Option<Support> {
    let confined = rows.iter().filter(|&&bits| bits & !seen == 0).count();
    (confined > seen.count_ones() as usize).then_some(Support::Missing)
}

impl Constraints {
    // Is there a matching covering every wire? Each occupied value
    // remembers its owner's entire domain. On a successful augmenting
    // path, reassign those owners as the recursion unwinds. Failure
    // leaves the matching unchanged: all visited values are occupied,
    // and their owners plus the new wire can only use those values.
    fn match_rows(rows: &[u64]) -> Result<(), u64> {
        fn augment(bits: u64, owners: &mut [u64; 64], used: &mut u64, seen: &mut u64) -> bool {
            let vacant = bits & !*used;
            if vacant != 0 {
                let i = vacant.trailing_zeros() as usize;
                owners[i] = bits;
                *used |= 1 << i;
                return true;
            }
            // Each descent visits a fresh value. Even on a long chain
            // an insertion takes at most 64 descents across all retries.
            while bits & !*seen != 0 {
                let i = (bits & !*seen).trailing_zeros() as usize;
                *seen |= 1 << i;
                if augment(owners[i], owners, used, seen) {
                    owners[i] = bits;
                    return true;
                }
            }
            false
        }

        let mut owners = [0; 64];
        let mut used = 0;
        for &bits in rows {
            // Defer wide rows. Even if all other rows have already
            // been placed, at least one of their values will be vacant.
            let mut seen = 0;
            if (bits.count_ones() as usize) < rows.len()
                && !augment(bits, &mut owners, &mut used, &mut seen)
            {
                return Err(seen);
            }
        }
        Ok(())
    }

    // State::cells has rejected aliases and duplicate occupied values,
    // and every remaining wire excludes occupied values. A distinct
    // assignment injects these wires into the union of their domains.
    // At equal cardinality each bit must be used. Only then is a sole
    // support forced. Offset zero may itself denote the value zero.
    pub(super) fn injection(&self, free: &[Id]) -> Option<Support> {
        let mut base = usize::MAX;
        for id in free {
            base = base.min(self.bounds[id].endpoints()?.0.index_value()?);
        }
        let (mut union, mut shared) = (0u64, 0u64);
        let mut rows = [0; 64];
        for (i, id) in free.iter().enumerate() {
            let bits = self.bounds[id].exact_mask(base)?;
            // Only a 65th *exact* mask proves a shortage. An unbounded
            // wire could use a value outside this interval.
            let Some(row) = rows.get_mut(i) else {
                return Some(Support::Missing);
            };
            *row = bits;
            shared |= union & bits;
            union |= bits;
        }
        let rows = &rows[..free.len()];
        let count = union.count_ones() as usize;
        if count < free.len() {
            return Some(Support::Missing);
        }
        if let Err(seen) = Self::match_rows(rows) {
            return shortage(rows, seen);
        }
        let unique = union & !shared;
        if count > free.len() || unique == 0 {
            return None;
        }
        let offset = unique.trailing_zeros() as usize;
        let i = rows.iter().position(|bits| bits & (1 << offset) != 0)?;
        Some(Support::Forced(free[i], base + offset))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::number::{zero, Pool, Word};
    use crate::solver::Domain;

    #[test]
    fn only_strict_shortages_reject() {
        let rows = [0b001, 0b110, 0b001];
        assert_eq!(shortage(&rows, 0b001), Some(Support::Missing));
        // A disjoint cut, an extra value and a partial intersection
        // cannot certify failure, even for an infeasible group.
        for seen in [0, 0b010, 0b011, 0b101, 0b111] {
            assert_eq!(shortage(&rows, seen), None);
        }
        assert_eq!(shortage(&[0], 0), Some(Support::Missing));
        assert_eq!(shortage(&[u64::MAX; 64], u64::MAX), None);
        assert_eq!(shortage(&[u64::MAX; 65], u64::MAX), Some(Support::Missing));
    }

    #[test]
    fn agrees_with_injective_assignments() {
        fn enumerate(rows: &[u64], used: u64) -> bool {
            let Some((&row, rest)) = rows.split_first() else {
                return true;
            };
            (60..64).any(|i| {
                let bit = 1u64 << i;
                row & !used & bit != 0 && enumerate(rest, used | bit)
            })
        }
        // All relations between up to four wires and four values.
        for n in 1..=4 {
            for matrix in 0..1u64 << (4 * n) {
                let rows = std::array::from_fn::<_, 4, _>(|i| ((matrix >> (4 * i)) & 15) << 60);
                let rows = &rows[..n];
                let result = Constraints::match_rows(rows);
                assert_eq!(result.is_ok(), enumerate(rows, 0), "{rows:?}");
                if let Err(seen) = result {
                    assert_eq!(shortage(rows, seen), Some(Support::Missing));
                }
            }
        }
        // The last wire displaces every previous owner.
        let mut chain = std::array::from_fn::<_, 64, _>(|i| 3u64 << i);
        chain[63] = 1;
        assert!(Constraints::match_rows(&chain).is_ok());
        chain[62] = 1 << 62;
        let seen = Constraints::match_rows(&chain).unwrap_err();
        assert_eq!(shortage(&chain, seen), Some(Support::Missing));
    }

    #[test]
    fn requires_exact_domains_before_rejecting_overflow() {
        let mut c = Constraints::default();
        let p = Pool::new();
        let free: Vec<_> = (0..65).collect();
        for &id in &free {
            let d = c.bounds.entry(id).or_default();
            d.lower(&p, zero());
            d.upper(&p, Word::small(63));
        }
        assert_eq!(c.injection(&free), Some(Support::Missing));
        c.bounds.insert(64, Domain::point(Word::small(64)));
        assert_eq!(c.injection(&free), None);
    }
}
