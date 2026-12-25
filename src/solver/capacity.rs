//! Necessary conditions for the checked atMost relation. One position
//! per occurrence, including repeated reads of the same wire.
use super::{coordinates, matching, zero, Constraints, Domains, Id, Pool, State, Step, Term, Word};

pub(super) struct Group {
    limit: usize,
    free: Vec<Id>,
    fixed: Vec<Word>,
}

impl Group {
    fn read(s: &State, args: &[Id], p: &Pool) -> Option<Self> {
        let Term::Num(k) = s.heap[s.get(args[0])] else {
            return None;
        };
        let limit = k.index_value()?;
        let mut list = args[1];
        let mut free = Vec::new();
        let mut fixed = Vec::new();
        loop {
            match s.heap[s.get(list)] {
                Term::Nil(_) => return Some(Self { limit, free, fixed }),
                Term::Cons(_, x, tail) if free.len() + fixed.len() < 64 => {
                    let id = s.get(x);
                    match s.heap[id] {
                        Term::Free => free.push(id),
                        Term::Num(v) if !p.negative(v) => fixed.push(v),
                        _ => return None,
                    }
                    list = tail;
                }
                _ => return None,
            }
        }
    }

    fn masks(&self, bounds: &Domains) -> Option<(usize, usize, [u64; 64])> {
        if self.limit >= self.free.len() + self.fixed.len() {
            return None;
        }
        let mut base = usize::MAX;
        // Bound even the scan of redundant exclusions by the volume
        // of a dense matrix with 64 possible values per occurrence.
        let mut holes = self.free.len() * 64;
        for id in &self.free {
            let d = &bounds[id];
            holes = holes.checked_sub(d.extent().2)?;
            base = base.min(d.endpoints()?.0.index_value()?);
        }
        let mut masks = [0u64; 64];
        for (row, id) in masks.iter_mut().zip(&self.free) {
            *row = bounds[id].exact_mask(base)?;
        }
        // Exterior pins cannot consume any of these values. All pins,
        // including exterior ones, already passed the multiplicity test.
        let mut n = self.free.len();
        for x in &self.fixed {
            if let Some(i) = x
                .index_value()
                .and_then(|v| v.checked_sub(base))
                .filter(|&i| i < 64)
            {
                masks[n] = 1 << i;
                n += 1;
            }
        }
        Some((base, n, masks))
    }

    pub(super) fn restrict(
        &self,
        p: &mut Pool,
        bounds: &mut Domains,
        interact: bool,
    ) -> Result<(), ()> {
        let Some((base, n, rows)) = self.masks(bounds) else {
            return coordinates::restrict(p, bounds, &self.free, &self.fixed, self.limit, interact);
        };
        let rows = &rows[..n];
        let allowed = if interact && self.limit == 1 {
            let Some(allowed) = matching::unit(rows, true)? else {
                return Ok(());
            };
            allowed
        } else {
            filter(self.limit, rows, rows)?
        };
        publish(bounds, &self.free, rows, &allowed, |i| {
            Word::small(base + i)
        });
        Ok(())
    }
}

// Publish only deletions at the original wire addresses. All reads of
// one wire have the same domain and receive the same restrictions.
pub(super) fn publish(
    bounds: &mut Domains,
    free: &[Id],
    rows: &[u64],
    allowed: &[u64],
    mut value: impl FnMut(usize) -> Word,
) {
    for (i, id) in free.iter().enumerate() {
        let mut removed = rows[i] & !allowed[i];
        if removed != 0 && !free[..i].contains(id) {
            let d = bounds.get_mut(id).unwrap();
            while removed != 0 {
                d.exclude(&[value(removed.trailing_zeros() as usize)]);
                removed &= removed - 1;
            }
        }
    }
}

// Count positions on the original masks, including singleton pins.
// A tight cut spends every slot inside it on the confined positions.
// Every other position must therefore use a value outside the cut.
pub(super) fn filter(limit: usize, rows: &[u64], cuts: &[u64]) -> Result<[u64; 64], ()> {
    let mut allowed = [0; 64];
    allowed[..rows.len()].copy_from_slice(rows);
    let union = rows.iter().fold(0, |a, b| a | b);
    for (i, cut) in cuts
        .iter()
        .copied()
        .chain(std::iter::once(union))
        .enumerate()
    {
        if cuts[..i].contains(&cut) {
            continue;
        }
        let confined = rows.iter().filter(|&&r| r & !cut == 0).count();
        let places = limit * cut.count_ones() as usize;
        if confined > places {
            return Err(());
        }
        if confined == places && confined < rows.len() {
            for (&row, keep) in rows.iter().zip(allowed.iter_mut()) {
                if row & !cut != 0 {
                    *keep &= !cut;
                }
            }
        }
    }
    Ok(allowed)
}

// The last of k+1 equal positions has k earlier matches. A bounded
// caller can decline a comparison without certifying a conflict.
pub(super) fn excess<T>(
    xs: &[T],
    k: usize,
    mut same: impl FnMut(&T, &T) -> Option<bool>,
) -> Option<bool> {
    if k == 0 {
        return Some(!xs.is_empty());
    }
    for (i, x) in xs.iter().enumerate().skip(k) {
        let mut remaining = k;
        for y in &xs[..i] {
            if same(x, y)? {
                remaining -= 1;
                if remaining == 0 {
                    return Some(true);
                }
            }
        }
    }
    Some(false)
}

pub(super) fn suspend(s: &State, args: &[Id], p: &Pool) -> Option<Step> {
    let g = Group::read(s, args, p)?;
    if excess(&g.free, g.limit, |x, y| Some(x == y))?
        || excess(&g.fixed, g.limit, |x, y| Some(x == y))?
    {
        return Some(Step::Fail);
    }
    // Even a trivially sufficient capacity needs the original LF proof.
    (!g.free.is_empty()).then_some(Step::Wait)
}

impl Constraints {
    pub(super) fn capacity(&mut self, s: &State, args: &[Id], p: &Pool) {
        if let Some(g) = Group::read(s, args, p) {
            for &id in &g.free {
                self.bounds.entry(id).or_default().lower(p, zero());
            }
            self.capacities.push(g);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_legal_assignment_survives() {
        // All four-position relations on three values, including
        // empty domains, holes, pins and the top bit of the mask.
        for matrix in 0..1u64 << 12 {
            let rows = std::array::from_fn::<_, 4, _>(|i| ((matrix >> (3 * i)) & 7) << 61);
            for k in 1..=3 {
                let result = filter(k, &rows, &rows);
                for mut assignment in 0..81 {
                    let mut count = [0; 3];
                    let chosen = std::array::from_fn::<_, 4, _>(|_| {
                        let v = assignment % 3;
                        assignment /= 3;
                        count[v] += 1;
                        1u64 << (61 + v)
                    });
                    if count.iter().all(|&n| n <= k) && (0..4).all(|i| rows[i] & chosen[i] != 0) {
                        let kept = result.as_ref().unwrap();
                        assert!((0..4).all(|i| kept[i] & chosen[i] != 0));
                    }
                }
            }
        }
    }

    #[test]
    fn checks_subsets_against_original_occurrences() {
        assert!(filter(2, &[5, 5, 5, 1, 4, 15], &[5]).is_err());
        let rows = [5, 5, 1, 4, 15];
        // An arbitrary larger proposal has slack and proves no deletion.
        assert_eq!(&filter(2, &rows, &[7]).unwrap()[..5], &rows);
        let kept = filter(2, &rows, &[5]).unwrap();
        assert_eq!(&kept[..5], &[5, 5, 1, 4, 10]);
        assert!(filter(1, &[u64::MAX; 64], &[]).is_ok());
    }

    #[test]
    fn sparse_positions_keep_their_values_across_rewind() {
        for base in ["10", "18446744073709551612", &"1".repeat(100)] {
            let mut p = Pool::new();
            let origin = p.integer(base);
            let day = |p: &mut Pool, i| {
                let mut x = origin;
                p.add(&mut x, Word::small(i));
                x
            };
            let mut bounds = Domains::default();
            let high = day(&mut p, 65);
            let outside = day(&mut p, 128);
            // Two repeated wires fill the two available dates 0 and
            // 64. An exterior exclusion shares the low bits of both.
            for id in [7, 3] {
                let d = bounds.entry(id).or_default();
                d.lower(&p, origin);
                d.upper(&p, high);
                for i in 1..64 {
                    d.exclude(&[day(&mut p, i)]);
                }
                d.exclude(&[high, high, outside]);
            }
            let lo = day(&mut p, 63);
            let pin = day(&mut p, 66);
            let d = bounds.entry(5).or_default();
            d.lower(&p, lo);
            d.upper(&p, pin);
            d.exclude(&[lo]);
            let group = Group {
                limit: 2,
                free: vec![5, 7, 3, 7, 3],
                fixed: vec![pin, outside, pin],
            };
            group.restrict(&mut p, &mut bounds, true).unwrap();
            // Exercise pool slot reuse before reading back the new
            // exclusion at offset 64, which was never supplied as a literal.
            let _ = day(&mut p, 200);
            let x = day(&mut p, 64);
            assert!(bounds[&3].allows(&p, x) && bounds[&7].allows(&p, origin));
            assert!(!bounds[&5].allows(&p, x) && !bounds[&5].allows(&p, pin));
            assert!(bounds[&5].allows(&p, high));
        }
    }
}
