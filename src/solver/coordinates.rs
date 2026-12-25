//! A solution of the full group restricts to every sublist of occurrences.
//! A shortage or a deletion checked there is therefore valid globally.
//! No assignment is inferred for the other positions.
use super::{capacity, integer_domain::distance, matching, Domains, Id, Pool, Word};
use std::cmp::Ordering;

#[derive(Clone, Copy)]
struct Interval {
    lo: Word,
    hi: Word,
    id: Id,
}

struct Column {
    offset: usize,
    owners: u64,
}

impl Column {
    fn value(&self, p: &mut Pool, mut x: Word) -> Word {
        p.add(&mut x, Word::small(self.offset));
        x
    }
}

fn intervals(p: &mut Pool, bounds: &Domains, free: &[Id], pinned: bool) -> Option<Vec<Interval>> {
    let n = free.len();
    let mut holes = 64 * n;
    let mut smallest = usize::MAX;
    let mut order = Vec::with_capacity(n);
    for id in free {
        let d = &bounds[id];
        let Some((lo, hi)) = d.endpoints() else {
            continue;
        };
        let count = d.extent().2;
        let Some(span) = distance(p, lo, hi) else {
            continue;
        };
        // Even removing every recorded hole must leave at most 64
        // candidates. Duplicate and exterior holes only weaken this test.
        let least = span.saturating_add(1).saturating_sub(count);
        if least > 64 {
            continue;
        }
        holes = holes.checked_sub(count)?;
        smallest = smallest.min(least);
        order.push(Interval { lo, hi, id: *id });
    }
    // Without pins, n choices per row let us extend every edge
    // greedily in the relaxation that treats occurrences separately.
    if !pinned && smallest >= order.len() {
        return None;
    }
    order.sort_unstable_by(|a, b| {
        if a.lo == b.lo {
            Ordering::Equal
        } else if p.less(a.lo, b.lo) {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    });
    Some(order)
}

// All intervals overlap the preceding union. Their combined span
// is bounded by 64 per occurrence plus the hole allowance.
fn columns(p: &mut Pool, bounds: &Domains, block: &[Interval]) -> Option<(Vec<Id>, Vec<Column>)> {
    let mut free = Vec::with_capacity(block.len());
    let mut table: Vec<Column> = Vec::new();
    for &Interval { lo, id, .. } in block {
        let mark = p.mark();
        let window = bounds[&id].window(p)?;
        p.rewind(mark);
        if window.len() > 64 {
            continue;
        }
        let delta = distance(p, block[0].lo, lo)?;
        let i = free.len();
        // Keep a genuine empty domain as a zero row. Omitted
        // occurrences must have no row at all.
        free.push(id);
        for x in window.offsets() {
            let offset = delta + x;
            match table.binary_search_by_key(&offset, |c| c.offset) {
                Ok(j) => table[j].owners |= 1 << i,
                Err(j) => {
                    if table.len() == 64 {
                        return None;
                    }
                    table.insert(
                        j,
                        Column {
                            offset,
                            owners: 1 << i,
                        },
                    );
                }
            }
        }
    }
    Some((free, table))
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
    let order = intervals(p, bounds, free, !fixed.is_empty());
    p.rewind(mark);
    let Some(order) = order else { return Ok(()) };
    let mut rest = order.as_slice();
    // Disjoint ranges cannot use each other's values. Give each its
    // own columns so an unrelated range cannot crowd out a tight set.
    while let Some(first) = rest.first() {
        let mut end = first.hi;
        let mut n = 1;
        for row in &rest[1..] {
            if p.less(end, row.lo) {
                break;
            }
            if end != row.hi && p.less(end, row.hi) {
                end = row.hi;
            }
            n += 1;
        }
        let (block, tail) = rest.split_at(n);
        rest = tail;
        restrict_block(p, bounds, block, fixed, limit, filter)?;
    }
    Ok(())
}

fn restrict_block(
    p: &mut Pool,
    bounds: &mut Domains,
    block: &[Interval],
    fixed: &[Word],
    limit: usize,
    filter: bool,
) -> Result<(), ()> {
    let base = block[0].lo;
    let mark = p.mark();
    let data = columns(p, bounds, block);
    p.rewind(mark);
    let Some((free, table)) = data else {
        return Ok(());
    };
    // Decode only original bases and offsets across the pool rewind.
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
            let value = c.value(p, base);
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
    capacity::publish(bounds, &free, rows, &allowed, |i| table[i].value(p, base));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::Domain;

    #[test]
    fn overlapping_intervals_preserve_membership_until_the_union_overflows() {
        let mut p = Pool::new();
        let mut bounds = Domains::default();
        let d = bounds.entry(4).or_default();
        d.lower(&p, Word::small(63));
        d.upper(&p, Word::small(64));
        bounds.insert(6, Domain::point(Word::small(7)));
        let d = bounds.entry(8).or_default();
        d.lower(&p, Word::small(0));
        d.upper(&p, Word::small(63));
        let block = intervals(&mut p, &bounds, &[4, 8, 6], false).unwrap();
        assert!(columns(&mut p, &bounds, &block).is_none());
        bounds.get_mut(&8).unwrap().exclude(&[Word::small(8)]);
        let (free, table) = columns(&mut p, &bounds, &block).unwrap();
        assert_eq!(table.len(), 64);
        let mut last = None;
        for c in table {
            let value = c.value(&mut p, block[0].lo);
            assert!(last.is_none_or(|v| p.less(v, value)));
            last = Some(value);
            for (i, id) in free.iter().enumerate() {
                assert_eq!(c.owners & (1 << i) != 0, bounds[id].allows(&p, value));
            }
        }
    }

    #[test]
    fn only_complete_rows_consume_slots() {
        let mut p = Pool::new();
        let far = p.limb_mask(12);
        let mut bounds = Domains::default();
        for (id, hi) in [(1, 1), (2, 1), (3, 2), (4, 64), (5, 63)] {
            let d = bounds.entry(id).or_default();
            d.lower(&p, Word::small(0));
            d.upper(&p, Word::small(hi));
        }
        // Duplicate exterior holes leave all 65 values available.
        bounds.get_mut(&4).unwrap().exclude(&[far, far]);
        bounds.insert(6, Domain::point(far));
        bounds.entry(7).or_default().lower(&p, Word::small(0));
        let before = bounds.clone();
        let free = [6, 1, 4, 2, 7, 3, 5];
        restrict(&mut p, &mut bounds, &free, &[], 1, true).unwrap();
        for id in [4, 6, 7] {
            assert!(bounds[&id] == before[&id]);
        }
        // The first two rows fill 0 and 1. Together with the third
        // they fill 0 through 2, even with a distant singleton.
        for v in 0..=3 {
            assert_eq!(bounds[&3].allows(&p, Word::small(v)), v == 2);
            assert_eq!(bounds[&5].allows(&p, Word::small(v)), v == 3);
        }
        bounds.get_mut(&3).unwrap().exclude(&[Word::small(2)]);
        assert!(restrict(&mut p, &mut bounds, &free, &[], 1, false).is_err());
    }
}
