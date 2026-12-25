//! Exact local coordinates for a finite group outside the indexed
//! window. Bits denote distinct original values, never trial assignments.
use super::{capacity, integer_domain::distance, matching, Domains, Id, Pool, Word};
use std::cmp::Ordering;

struct Column {
    base: Word,
    offset: usize,
    owners: u64,
}

impl Column {
    fn value(&self, p: &mut Pool) -> Word {
        let mut x = self.base;
        p.add(&mut x, Word::small(self.offset));
        x
    }
}

fn columns(p: &mut Pool, bounds: &Domains, free: &[Id], pinned: bool) -> Option<Vec<Column>> {
    let n = free.len();
    let mut holes = 64 * n;
    let mut useful = pinned;
    let mut order = Vec::with_capacity(n);
    for (i, id) in free.iter().enumerate() {
        let d = &bounds[id];
        let (lo, hi) = d.endpoints()?;
        let count = d.extent().2;
        holes = holes.checked_sub(count)?;
        let span = distance(p, lo, hi)?;
        // Even removing every recorded hole must leave at most 64
        // candidates. Duplicate and exterior holes only weaken this test.
        if span >= 64 + count {
            return None;
        }
        useful |= span + 1 < n + count;
        order.push((lo, hi, i));
    }
    // With no pins and at least n choices per row any proposed edge
    // extends greedily in the relaxed injection.
    if !useful {
        return None;
    }
    order.sort_unstable_by(|a, b| {
        if a.0 == b.0 {
            Ordering::Equal
        } else if p.less(a.0, b.0) {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    });
    // Overlapping intervals share an origin. Their total span is at
    // most 64n plus the hole allowance. Never step across a gap.
    let mut table: Vec<Column> = Vec::new();
    let (mut base, mut end, _) = *order.first()?;
    let mut first = 0;
    for (lo, hi, i) in order {
        if lo != base && p.less(end, lo) {
            first = table.len();
            base = lo;
        }
        if end != hi && p.less(end, hi) {
            end = hi;
        }
        let delta = distance(p, base, lo)?;
        let mark = p.mark();
        let window = bounds[&free[i]].window(p)?;
        p.rewind(mark);
        if window.len() > 64 {
            return None;
        }
        for x in window.offsets() {
            let offset = delta + x;
            match table[first..].binary_search_by_key(&offset, |c| c.offset) {
                Ok(j) => table[first + j].owners |= 1 << i,
                Err(j) => {
                    if table.len() == 64 {
                        return None;
                    }
                    table.insert(
                        first + j,
                        Column {
                            base,
                            offset,
                            owners: 1 << i,
                        },
                    );
                }
            }
        }
    }
    Some(table)
}

pub(super) fn restrict(
    p: &mut Pool,
    bounds: &mut Domains,
    free: &[Id],
    fixed: &[Word],
    limit: usize,
    filter: bool,
) -> Result<(), ()> {
    let positions = free.len() + fixed.len();
    if positions > 64 || limit >= positions {
        return Ok(());
    }
    let mark = p.mark();
    let table = columns(p, bounds, free, !fixed.is_empty());
    // Only original bases and small offsets survive scratch arithmetic.
    p.rewind(mark);
    let Some(table) = table else { return Ok(()) };
    let mut rows = [0; 64];
    let mut n = free.len();
    for (j, c) in table.iter().enumerate() {
        let mut owners = c.owners;
        while owners != 0 {
            rows[owners.trailing_zeros() as usize] |= 1 << j;
            owners &= owners - 1;
        }
        // Exterior pins cannot consume an active value. Suspension
        // already checked their multiplicities.
        if !fixed.is_empty() {
            let value = c.value(p);
            for &x in fixed {
                if x == value {
                    rows[n] = 1 << j;
                    n += 1;
                }
            }
        }
    }
    p.rewind(mark);
    let rows = &rows[..n];
    let allowed = if limit == 1 {
        let Some(allowed) = matching::unit(rows, filter)? else {
            return Ok(());
        };
        allowed
    } else {
        capacity::filter(limit, rows, rows)?
    };
    capacity::publish(bounds, free, rows, &allowed, |i| table[i].value(p));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::Domain;

    #[test]
    fn distant_blocks_preserve_membership_until_the_union_overflows() {
        let mut p = Pool::new();
        let far = p.limb_mask(12);
        let mut bounds = Domains::default();
        bounds.insert(4, Domain::point(far));
        bounds.insert(6, Domain::point(Word::small(7)));
        let d = bounds.entry(8).or_default();
        d.lower(&p, Word::small(0));
        d.upper(&p, Word::small(63));
        let free = [4, 8, 6];
        assert!(columns(&mut p, &bounds, &free, false).is_none());
        bounds.get_mut(&8).unwrap().exclude(&[Word::small(8)]);
        let table = columns(&mut p, &bounds, &free, false).unwrap();
        assert_eq!(table.len(), 64);
        let mut last = None;
        for c in table {
            let value = c.value(&mut p);
            assert!(last.is_none_or(|v| p.less(v, value)));
            last = Some(value);
            for (i, id) in free.iter().enumerate() {
                assert_eq!(c.owners & (1 << i) != 0, bounds[id].allows(&p, value));
            }
        }
    }
}
