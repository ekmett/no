//! Bipartite feasibility. Each row needs a distinct column. A failed
//! augmentation only proposes a cut; rejection checks the input again.

// Check the proposed Hall witness against the original domains. Count
// every wire whose whole domain lies inside the cut, independent of
// which owners the matching search visited. A tie proves nothing.
pub(crate) fn shortage(rows: &[u64], seen: u64) -> bool {
    let confined = rows.iter().filter(|&&bits| bits & !seen == 0).count();
    confined > seen.count_ones() as usize
}

pub(crate) struct Matching {
    pub(crate) owners: [u64; 64],
    pub(crate) used: u64,
}

impl Matching {
    // Is there a matching covering every wire? Each occupied value
    // remembers its owner's entire domain. On a successful augmenting
    // path, reassign those owners as the recursion unwinds. Failure
    // leaves the matching unchanged: all visited values are occupied,
    // and their owners plus the new wire can only use those values.
    pub(crate) fn find(rows: &[u64]) -> Result<Self, u64> {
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
}

// Keep a discretionary trial limit separate from the enclosing proof
// budget. Declining an unaffordable trial never certifies a shortage.
pub(crate) struct Work {
    quota: usize,
    left: usize,
    spent: usize,
    exhausted: bool,
}

impl Work {
    pub(crate) fn new(quota: usize, left: usize) -> Self {
        Self {
            quota,
            left,
            spent: 0,
            exhausted: false,
        }
    }

    pub(crate) fn take(&mut self, n: usize) -> Option<()> {
        if n > self.quota {
            return None;
        }
        if n > self.left {
            self.exhausted = true;
            return None;
        }
        self.quota -= n;
        self.left -= n;
        self.spent += n;
        Some(())
    }

    pub(crate) fn spent(&self) -> usize {
        self.spent
    }

    pub(crate) fn exhausted(&self) -> bool {
        self.exhausted
    }
}

// Each resource needs one port. A port may be unused, even one with
// no listed choices. A successful relaxation supplies no LF evidence.
// Missing budget, invalid indices or an unverified cut are inconclusive.
pub(crate) fn assign(linear: usize, ports: &[&[usize]], work: &mut Work) -> Option<bool> {
    work.take(1)?;
    if linear > ports.len() {
        return Some(false);
    }
    work.take(ports.len())?;
    if ports.len() > 64 {
        return wide(linear, ports, work);
    }
    let rows = &mut [0u64; 64][..linear];
    for (j, &port) in ports.iter().enumerate() {
        work.take(port.len())?;
        for &i in port {
            *rows.get_mut(i)? |= 1 << j;
        }
    }
    // The ith insertion can only descend through the i earlier owners.
    // Include the initial visit to each row and a full cut check.
    work.take(linear * (linear + 1) / 2 + linear)?;
    match Matching::find(rows) {
        Ok(_) => Some(true),
        Err(seen) => shortage(rows, seen).then_some(false),
    }
}

// Above one machine word use an iterative alternating tree. Pay for
// both the sparse transpose and its storage before allocating either.
// In particular, shared port slices still count at every occurrence.
fn wide(linear: usize, ports: &[&[usize]], work: &mut Work) -> Option<bool> {
    let entries = ports
        .iter()
        .try_fold(0usize, |n, p| n.checked_add(p.len()))?;
    let space = ports
        .len()
        .checked_add(entries)?
        .checked_add(linear.checked_mul(3)?)?;
    if space > 2_000_000 {
        return None;
    }
    work.take(space)?;
    let mut rows = vec![Vec::new(); linear];
    for (j, &port) in ports.iter().enumerate() {
        for &i in port {
            rows.get_mut(i)?.push(j);
        }
    }
    let mut owner: Vec<Option<usize>> = vec![None; ports.len()];
    let mut parent = vec![None; linear];
    let mut queue = Vec::new();
    'next: for root in 0..linear {
        for i in queue.drain(..) {
            parent[i] = None;
        }
        queue.push(root);
        let mut cursor = 0;
        while let Some(&i) = queue.get(cursor) {
            cursor += 1;
            work.take(1)?;
            for &j in &rows[i] {
                work.take(1)?;
                if let Some(k) = owner[j] {
                    if k != root && parent[k].is_none() {
                        parent[k] = Some((i, j));
                        queue.push(k);
                    }
                    continue;
                }
                // Flip the path from the vacancy back to the root.
                let mut edge = (i, j);
                loop {
                    work.take(1)?;
                    owner[edge.1] = Some(edge.0);
                    let Some(prev) = parent[edge.0] else {
                        continue 'next;
                    };
                    edge = prev;
                }
            }
        }
        // Count distinct reached resources and every original port
        // adjacent to them. A tie or interrupted scan proves nothing.
        work.take(space)?;
        let seen = |i: usize| i == root || parent[i].is_some();
        let confined = (0..linear).filter(|&i| seen(i)).count();
        let available = ports.iter().filter(|p| p.iter().any(|&i| seen(i))).count();
        return (confined > available).then_some(false);
    }
    Some(true)
}

#[cfg(test)]
mod tests {
    use super::{assign, Work};

    fn coverable(ports: &[&[usize]], remaining: usize) -> bool {
        if remaining == 0 {
            return true;
        }
        let Some((port, rest)) = ports.split_first() else {
            return false;
        };
        coverable(rest, remaining)
            || port.iter().any(|&id| {
                let bit = 1 << id;
                remaining & bit != 0 && coverable(rest, remaining ^ bit)
            })
    }

    #[test]
    fn optional_ports_agree_with_enumeration() {
        // All 4×4 incidence patterns. Padding on the left places the
        // last port outside one machine word without changing feasibility.
        let rows: Vec<Vec<_>> = (0..16)
            .map(|mask| (0..4).filter(|i| mask & (1 << i) != 0).collect())
            .collect();
        let mut padded = [&[][..]; 65];
        for pattern in 0..65536 {
            for i in 0..4 {
                padded[61 + i] = &rows[(pattern >> (4 * i)) & 15];
            }
            let plain = &padded[61..];
            let answer = Some(coverable(plain, 15));
            assert_eq!(assign(4, plain, &mut Work::new(1000, 1000)), answer);
            assert_eq!(assign(4, &padded, &mut Work::new(1000, 1000)), answer);
        }
        assert_eq!(assign(0, &[], &mut Work::new(1, 1)), Some(true));
        assert_eq!(assign(1, &[], &mut Work::new(1, 1)), Some(false));
        assert_eq!(assign(1, &[&[1]], &mut Work::new(100, 100)), None);
        assert_eq!(
            assign(2, &[&[0, 0], &[1]], &mut Work::new(100, 100)),
            Some(true)
        );
    }

    #[test]
    fn only_completed_search_can_refute() {
        // The last resource either displaces the entire chain or
        // collides with a tight component. The final port may be empty.
        for n in [8, 64, 129] {
            let mut rows = vec![vec![0, n - 1]];
            rows.extend((1..n - 1).map(|i| vec![i - 1, i]));
            for possible in [false, true] {
                let mut ports: Vec<_> = rows.iter().map(Vec::as_slice).collect();
                let last = [n - 2];
                ports.push(if possible { &last } else { &[] });
                let mut work = Work::new(100_000, 100_000);
                assert_eq!(assign(n, &ports, &mut work), Some(possible));
                let cost = work.spent();
                for credit in 0..cost {
                    let mut trial = Work::new(credit, cost);
                    assert_eq!(assign(n, &ports, &mut trial), None);
                    assert!(!trial.exhausted() && trial.spent() <= credit);
                    let mut limited = Work::new(cost, credit);
                    assert_eq!(assign(n, &ports, &mut limited), None);
                    assert!(limited.exhausted() && limited.spent() == trial.spent());
                }
                let mut exact = Work::new(cost, cost);
                assert_eq!(assign(n, &ports, &mut exact), Some(possible));
                assert_eq!(exact.spent(), cost);
            }
        }
    }
}
