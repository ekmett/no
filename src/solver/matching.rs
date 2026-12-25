//! Matching and support for finite natural domains of capacity one.
//! A successful matching supplies no assignments or LF evidence.
use super::{capacity, coordinates, db::Support, Domains, Id, Pool, Word};

// Check the proposed Hall witness against the original domains. Count
// every wire whose whole domain lies inside the cut, independent of
// which owners the matching search visited. A tie proves nothing.
fn shortage(rows: &[u64], seen: u64) -> Option<Support> {
    let confined = rows.iter().filter(|&&bits| bits & !seen == 0).count();
    (confined > seen.count_ones() as usize).then_some(Support::Missing)
}

struct Matching {
    owners: [u64; 64],
    used: u64,
}

impl Matching {
    // Is there a matching covering every wire? Each occupied value
    // remembers its owner's entire domain. On a successful augmenting
    // path, reassign those owners as the recursion unwinds. Failure
    // leaves the matching unchanged: all visited values are occupied,
    // and their owners plus the new wire can only use those values.
    fn find(rows: &[u64]) -> Result<Self, u64> {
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
        Ok(Self { owners, used })
    }

    // Direct each matched value to the domain of its owner. A path to
    // a vacancy can release the starting value. Otherwise the reached
    // values suggest a tight cut. Verify every such proposal against
    // the original masks before removing anything (Capacity.survives).
    fn filter(&self, rows: &[u64], shared: u64) -> Result<Option<[u64; 64]>, ()> {
        let mut pending = self.used & shared;
        if pending == 0 {
            return Ok(None);
        }
        // A useful cut has fewer than n values. Deferred rows have
        // at least n choices, so none can be confined to such a cut.
        let n = rows.len();
        let matched = self.used.count_ones() as usize;
        let mut bound = matched.min(n - 1);
        if matched == n && pending == self.used {
            // Every occupied value occurs at least twice. Any proper
            // tight set leaves a matched value with two outside rows.
            bound = n - 2;
            // With two choices apiece all edges lie on alternating cycles.
            if rows.iter().all(|r| r.count_ones() == 2) {
                return Ok(None);
            }
        }
        if !rows.iter().any(|r| r.count_ones() as usize <= bound) {
            return Ok(None);
        }
        // At most one proposal per matched value. Each traversal
        // expands each owner at most once, including on a decline.
        let mut cuts = [0; 64];
        let mut count = 0;
        let mut escape = !self.used;
        while pending != 0 {
            let start = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            let mut cut = self.owners[start];
            let mut done = 1u64 << start;
            while cut & escape == 0 && cut & !done != 0 {
                let i = (cut & !done).trailing_zeros() as usize;
                done |= 1 << i;
                cut |= self.owners[i];
            }
            if cut & escape != 0 {
                // Only the start is known to have a path to a vacancy.
                escape |= 1u64 << start;
            } else if cut.count_ones() as usize <= bound {
                cuts[count] = cut;
                count += 1;
            }
        }
        if count == 0 {
            return Ok(None);
        }
        capacity::filter(1, rows, &cuts[..count]).map(Some)
    }
}

fn coverage(rows: &[u64]) -> (u64, u64) {
    let (mut union, mut shared) = (0, 0);
    for &r in rows {
        shared |= union & r;
        union |= r;
    }
    (union, shared)
}

// Check feasibility even after the last interacting constraint has
// discharged. Only another constraint needs the extra support pass.
pub(super) fn unit(rows: &[u64], filter: bool) -> Result<Option<[u64; 64]>, ()> {
    match Matching::find(rows) {
        Ok(m) if filter => m.filter(rows, coverage(rows).1),
        Ok(_) => Ok(None),
        Err(cut) if shortage(rows, cut).is_some() => Err(()),
        Err(_) => Ok(None),
    }
}

fn indexed(bounds: &Domains, free: &[Id], rows: &mut [u64; 65]) -> Option<usize> {
    let mut base = usize::MAX;
    for id in free {
        base = base.min(bounds[id].endpoints()?.0.index_value()?);
    }
    // Before an expensive scan, establish that no later high endpoint
    // will invalidate it. Keep all successful indexed scans.
    let head = &free[..free.len().min(rows.len())];
    let mut left = 64 * head.len();
    for (i, id) in head.iter().enumerate() {
        let d = &bounds[id];
        if let Some(rest) = left.checked_sub(d.extent().2) {
            left = rest;
        } else {
            for id in &head[i..] {
                if bounds[id].endpoints()?.1.index_value()? > base.saturating_add(63) {
                    return None;
                }
            }
            left = usize::MAX;
        }
        rows[i] = d.exact_mask(base)?;
    }
    Some(base)
}

// State::cells has rejected aliases and duplicate occupied values,
// and every remaining wire excludes occupied values. A distinct
// assignment injects these wires into the union of their domains.
// At equal cardinality each bit must be used. Only then is a sole
// support forced. Offset zero may itself denote the value zero.
pub(super) fn injection(
    bounds: &mut Domains,
    free: &[Id],
    p: Option<&mut Pool>,
    filter: bool,
) -> Option<Support> {
    let mut rows = [0; 65];
    let Some(base) = indexed(bounds, free, &mut rows) else {
        return coordinates::restrict(p?, bounds, free, &[], 1, filter)
            .err()
            .map(|()| Support::Missing);
    };
    // Only a 65th exact mask proves a shortage.
    if free.len() > 64 {
        return Some(Support::Missing);
    }
    let rows = &rows[..free.len()];
    let (union, shared) = coverage(rows);
    let count = union.count_ones() as usize;
    if count < free.len() {
        return Some(Support::Missing);
    }
    let m = match Matching::find(rows) {
        Ok(m) => m,
        Err(seen) => return shortage(rows, seen),
    };
    let unique = union & !shared;
    if count == free.len() && unique != 0 {
        let offset = unique.trailing_zeros() as usize;
        let i = rows.iter().position(|bits| bits & (1 << offset) != 0)?;
        return Some(Support::Forced(free[i], base + offset));
    }
    if filter {
        match m.filter(rows, shared) {
            Ok(Some(allowed)) => {
                capacity::publish(bounds, free, rows, &allowed, |i| Word::small(base + i))
            }
            Ok(None) => (),
            Err(()) => return Some(Support::Missing),
        }
    }
    None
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
        fn enumerate(rows: &[u64], used: u64, supported: &mut [u64]) -> bool {
            let Some((&row, rest)) = rows.split_first() else {
                return true;
            };
            let mut live = false;
            for i in 60..64 {
                let bit = 1u64 << i;
                if row & !used & bit != 0 && enumerate(rest, used | bit, &mut supported[1..]) {
                    supported[0] |= bit;
                    live = true;
                }
            }
            live
        }
        // All relations between up to four wires and four values.
        for n in 1..=4 {
            for matrix in 0..1u64 << (4 * n) {
                let rows = std::array::from_fn::<_, 4, _>(|i| ((matrix >> (4 * i)) & 15) << 60);
                let rows = &rows[..n];
                let mut expected = [0; 4];
                let live = enumerate(rows, 0, &mut expected);
                let result = unit(rows, true);
                assert_eq!(unit(rows, false).is_ok(), live);
                assert_eq!(result.is_ok(), live, "{rows:?}");
                if let Ok(allowed) = result {
                    let kept = allowed.as_ref().map_or(rows, |a| &a[..n]);
                    assert_eq!(kept, &expected[..n], "{rows:?}");
                } else {
                    let seen = Matching::find(rows).err().unwrap();
                    assert_eq!(shortage(rows, seen), Some(Support::Missing));
                }
            }
        }
        // The last wire displaces every previous owner.
        let mut chain = std::array::from_fn::<_, 64, _>(|i| 3u64 << i);
        chain[63] = 1;
        assert!(Matching::find(&chain).is_ok());
        chain[62] = 1 << 62;
        let seen = Matching::find(&chain).err().unwrap();
        assert_eq!(shortage(&chain, seen), Some(Support::Missing));
    }

    #[test]
    fn no_cuts_for_cycles_or_paths_to_vacancies() {
        let cycle = std::array::from_fn::<_, 64, _>(|i| 3u64.rotate_left(i as u32));
        assert_eq!(unit(&cycle, true), Ok(None));
        // A chain ending in an unmatched value can shift along its
        // whole length. Keeping just the matched edges would be wrong.
        assert_eq!(unit(&cycle[..63], true), Ok(None));
    }

    #[test]
    fn missing_endpoint_is_not_a_finite_domain() {
        let mut bounds = Domains::default();
        let mut p = Pool::new();
        for id in 0..3 {
            let d = bounds.entry(id).or_default();
            d.upper(&p, Word::small(1));
            if id != 2 {
                d.lower(&p, zero());
            }
        }
        // A default zero origin would manufacture a three-for-two shortage.
        assert_eq!(injection(&mut bounds, &[0, 1, 2], Some(&mut p), true), None);
    }

    #[test]
    fn requires_exact_domains_before_rejecting_overflow() {
        let mut bounds = Domains::default();
        let mut p = Pool::new();
        let free: Vec<_> = (0..65).collect();
        for &id in &free {
            let d = bounds.entry(id).or_default();
            d.lower(&p, zero());
            d.upper(&p, Word::small(63));
        }
        // A long redundant prefix still permits a fully indexed
        // shortage, but cannot hide an out-of-range final row.
        bounds
            .get_mut(&0)
            .unwrap()
            .exclude(&vec![Word::small(64); 65 * 64 + 1]);
        assert_eq!(
            injection(&mut bounds, &free, Some(&mut p), true),
            Some(Support::Missing)
        );
        bounds.insert(64, Domain::point(Word::small(64)));
        assert_eq!(injection(&mut bounds, &free, Some(&mut p), true), None);
    }
}
