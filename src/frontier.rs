//! A prefix-free binary tree of the live part of the unit interval.
//! Each leaf is a whole dyadic cylinder. An excluded region has no nodes.
//! Removing adjacent intervals thus leaves no internal boundary between them.
use super::{Draw, Tape};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
pub(super) struct Frontier {
    live: BTreeMap<Vec<u8>, usize>,
    // Root draws need only the number of prefixes at each depth.
    // The reverse index lets a cut remove a prefix by swap-and-pop.
    levels: Vec<Vec<Vec<u8>>>,
    // Ordinary walks index the same leaves by (depth, prefix) instead
    // of keeping sampling rows. Splitting a leaf updates both orders.
    priority: Option<BTreeSet<(usize, Vec<u8>)>>,
}

impl Frontier {
    pub fn new() -> Self {
        Self::root(None)
    }
    pub fn ordered() -> Self {
        Self::root(Some(BTreeSet::new()))
    }
    fn root(priority: Option<BTreeSet<(usize, Vec<u8>)>>) -> Self {
        let mut tree = Self {
            live: BTreeMap::new(),
            levels: Vec::new(),
            priority,
        };
        tree.add(Vec::new());
        tree
    }
    fn add(&mut self, key: Vec<u8>) {
        let d = key.len();
        if let Some(order) = &mut self.priority {
            self.live.insert(key.clone(), 0);
            order.insert((d, key));
            return;
        }
        if self.levels.len() <= d {
            self.levels.resize_with(d + 1, Vec::new)
        }
        let row = &mut self.levels[d];
        self.live.insert(key.clone(), row.len());
        row.push(key);
    }
    fn drop_leaf(&mut self, key: &[u8]) {
        if let Some(order) = &mut self.priority {
            let (key, _) = self.live.remove_entry(key).unwrap();
            let removed = order.remove(&(key.len(), key));
            debug_assert!(removed);
            return;
        }
        let row = &mut self.levels[key.len()];
        let slot = self.live.remove(key).unwrap();
        row.swap_remove(slot);
        if let Some(moved) = row.get(slot) {
            *self.live.get_mut(moved).unwrap() = slot;
        }
        while self.levels.last().is_some_and(Vec::is_empty) {
            self.levels.pop();
        }
    }
    pub fn empty(&self) -> bool {
        self.live.is_empty()
    }
    // A deep failure leaves its siblings live. Visit larger cylinders
    // first, breaking ties from the left, without changing any address.
    pub fn first(&self) -> Vec<u8> {
        self.priority.as_ref().unwrap().first().unwrap().1.clone()
    }

    // Recheck the active tree at dispatch. A paid interval is only a
    // search key. Take an actual leaf, never manufacture its suffix.
    // Inspect both edges because a non-dyadic cut can leave many fine
    // leaves between the previous choice and its broadest sibling.
    pub fn nearby(&self, lo: Vec<u8>, hi: Option<Vec<u8>>) -> Option<Vec<u8>> {
        use std::ops::Bound::{Excluded, Included, Unbounded};
        if let Some((key, _)) = self.live.range::<Vec<u8>, _>(..=&lo).next_back() {
            if lo.starts_with(key) {
                return Some(key.clone());
            }
        }
        let rows = self
            .live
            .range((Included(lo), hi.map_or(Unbounded, Excluded)));
        rows.clone()
            .take(super::EDGE)
            .chain(rows.rev().take(super::EDGE))
            .filter(|(bits, _)| bits.len() <= super::PRECISION)
            .min_by_key(|(bits, _)| bits.len())
            .map(|(bits, _)| bits.clone())
    }

    pub fn len(&self) -> usize {
        self.live.len()
    }

    // The cut point has no trailing zeroes. Only split the leaf containing
    // it. Subtrees which the cut misses remain compressed.
    fn cut(&mut self, point: &[u8]) {
        let Some((lo, _)) = self.live.range(..=point.to_vec()).next_back() else {
            return;
        };
        if lo.len() >= point.len() || !point.starts_with(lo) {
            return;
        }
        let mut prefix = lo.clone();
        self.drop_leaf(&prefix);
        for &bit in &point[prefix.len()..] {
            prefix.push(bit ^ 1);
            self.add(prefix.clone());
            *prefix.last_mut().unwrap() = bit;
        }
        self.add(prefix);
    }
    // Whether any live cylinder extends outside this cut. Endpoints
    // have no trailing zeroes. The last leaf extends past a finite hi
    // if it starts there or later, or contains hi in its interior.
    pub fn survives(&self, lo: &[u8], hi: Option<&[u8]>) -> bool {
        self.live
            .first_key_value()
            .is_some_and(|(k, _)| k.as_slice() < lo)
            || hi.is_some_and(|end| {
                self.live
                    .last_key_value()
                    .is_some_and(|(k, _)| k.as_slice() >= end || end.starts_with(k))
            })
    }

    pub fn remove(&mut self, lo: &[u8], hi: Option<&[u8]>) {
        self.cut(lo);
        if let Some(h) = hi {
            self.cut(h)
        }
        let keys: Vec<_> = self
            .live
            .range(lo.to_vec()..)
            .map(|(k, _)| k)
            .take_while(|s| hi.is_none_or(|h| s.as_slice() < h))
            .cloned()
            .collect();
        for key in keys {
            self.drop_leaf(&key);
        }
    }

    // At level i a leaf has weight 2^-i. Pack pairs of children into
    // parent-sized slots, rounding up only for the proposal envelope.
    // A draw hitting an unpaired empty half retries the *entire* draw.
    // Counts are bounded by the number of leaves, regardless of depth.
    pub fn draw(&self, base: &[u8], tape: &mut Tape, rng: &mut Draw) -> Vec<u8> {
        if base.is_empty() {
            let (d, i) = Self::pick(&self.levels, tape, rng);
            return self.levels[d][i].clone();
        }
        let mut levels: Vec<Vec<&Vec<u8>>> = Vec::new();
        for (leaf, _) in self
            .live
            .range(base.to_vec()..)
            .take_while(|(k, _)| k.starts_with(base))
        {
            let d = leaf.len() - base.len();
            if levels.len() <= d {
                levels.resize_with(d + 1, Vec::new)
            }
            levels[d].push(leaf);
        }
        if levels.is_empty() {
            if self
                .live
                .range(..=base.to_vec())
                .next_back()
                .is_some_and(|(p, _)| base.starts_with(p))
            {
                return base.to_vec();
            }
            return self.draw(&[], tape, rng);
        }
        let (d, i) = Self::pick(&levels, tape, rng);
        levels[d][i].clone()
    }
    fn pick<T>(levels: &[Vec<T>], tape: &mut Tape, rng: &mut Draw) -> (usize, usize) {
        let first = levels.iter().position(|r| !r.is_empty()).unwrap();
        let mut counts = vec![0usize; levels.len() + 1];
        for i in (first..levels.len()).rev() {
            counts[i] = levels[i].len() + counts[i + 1].div_ceil(2);
        }
        loop {
            let mut slot = tape.below(counts[first], rng);
            for i in first..levels.len() {
                if slot < levels[i].len() {
                    return (i, slot);
                }
                slot = 2 * (slot - levels[i].len()) + usize::from(tape.bit(rng));
                if slot >= counts[i + 1] {
                    break;
                }
            }
        }
    }

    // Each prefix occupies a contiguous interval of the ordered
    // live cylinders. A neighbour on either side of the path witnesses
    // the longest prefix that intersects the live set.
    pub fn local_prefix(&self, path: &Vec<u8>) -> usize {
        use std::ops::Bound::{Excluded, Included, Unbounded};
        let last = path.len().saturating_sub(1);
        if last == 0 {
            return 0;
        }
        let left = self
            .live
            .range::<Vec<u8>, _>((Unbounded, Included(path)))
            .next_back();
        let right = self
            .live
            .range::<Vec<u8>, _>((Excluded(path), Unbounded))
            .next();
        let mut deepest = 0;
        let mut positive = 0;
        for (leaf, _) in left.into_iter().chain(right) {
            let i = shared(leaf, path);
            if i == leaf.len() {
                return last;
            }
            let k = i.min(last);
            deepest = deepest.max(k);
            // 2^-(depth-k) is a normal f64. Even a leaf below
            // the whole path has at most one halving to reach k.
            if leaf.len() - k <= (1 - f64::MIN_EXP) as usize {
                positive = positive.max(k);
            }
        }
        if deepest == positive {
            return deepest;
        }

        // The nearest witness may round to zero. Preserve the exact
        // profile decision in this case. The deepest positive bucket
        // wins, except that the full-path bucket must first be halved
        // into the last proper prefix, after summing in key order.
        let mut children = 0.0;
        for leaf in self.live.keys() {
            let i = shared(leaf, path);
            if i == leaf.len() {
                return last;
            }
            let mass = weight(leaf.len() - i);
            if i == path.len() {
                children += mass;
            } else if mass > 0.0 {
                positive = positive.max(i);
            }
        }
        if children * 0.5 > 0.0 {
            last
        } else {
            positive
        }
    }

    // Live fractions under each ancestor of the observed bit path.
    // These scores guide locality only. Sampling and exclusion above
    // never depend on a rounded floating point mass.
    pub fn profile(&self, path: &[u8]) -> Vec<f64> {
        let mut mass = vec![0.0; path.len() + 1];
        let mut whole = path.len() + 1;
        for leaf in self.live.keys() {
            let i = shared(leaf, path);
            if i == leaf.len() {
                whole = i;
                mass[i..].fill(1.0);
            } else {
                mass[i] += weight(leaf.len() - i);
            }
        }
        for i in (0..whole.min(path.len())).rev() {
            mass[i] += mass[i + 1] * 0.5;
        }
        mass
    }
}

fn shared(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

fn weight(depth: usize) -> f64 {
    2.0f64.powi(-(depth.min(1075) as i32))
}

// Endpoints of a dyadic cylinder, in the same representation as the
// range coder. None denotes the right boundary 1.
pub(super) fn cylinder(bits: &[u8]) -> (Vec<u8>, Option<Vec<u8>>) {
    let mut lo = bits.to_vec();
    while lo.last() == Some(&b'0') {
        lo.pop();
    }
    let hi = bits.iter().rposition(|&b| b == b'0').map(|i| {
        let mut v = bits[..i].to_vec();
        v.push(b'1');
        v
    });
    (lo, hi)
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_live_set_and_coalescing() {
        let mut t = Frontier::new();
        let mut rng = Draw(42);
        for i in 0..256 {
            let word = format!("{:08b}", i);
            let (lo, hi) = cylinder(word.as_bytes());
            t.remove(&lo, hi.as_deref());
            // One contiguous hole at the left. The live suffix has at
            // most one maximal binary block at each depth.
            assert_eq!(t.len(), (255u32 - i).count_ones() as usize);
            if !t.empty() {
                let leaf = t.draw(&[], &mut Tape::new(), &mut rng);
                let value = leaf
                    .iter()
                    .fold(0u32, |a, &b| (a << 1) + u32::from(b - b'0'));
                assert!(value << (8 - leaf.len()) > i);
            }
        }
        assert!(t.empty());
    }

    #[test]
    fn ordinary_draws_choose_the_shortest_leftmost_live_prefix() {
        // For each subset of eighths, enumerate whole blocks in priority
        // order independently of the frontier representation.
        for mask in 1..256 {
            let mut t = Frontier::ordered();
            for i in 0..8 {
                if mask & (1 << i) == 0 {
                    let (lo, hi) = cylinder(format!("{i:03b}").as_bytes());
                    t.remove(&lo, hi.as_deref());
                }
            }
            let mut remaining = mask;
            for depth in 0..=3 {
                let width = 8 >> depth;
                for start in (0..8).step_by(width) {
                    let block = ((1 << width) - 1) << start;
                    if remaining & block == block {
                        let expected = format!("{start:03b}");
                        let first = t.first();
                        assert_eq!(first, &expected.as_bytes()[..depth], "live {remaining:08b}");
                        let (lo, hi) = cylinder(&first);
                        t.remove(&lo, hi.as_deref());
                        remaining &= !block;
                    }
                }
            }
            assert!(t.empty());
        }
    }

    #[test]
    fn survival_matches_partial_and_complete_cuts() {
        // Every subset of quarters, cut at all eighth boundaries.
        for mask in 0..16 {
            let mut live = Frontier::new();
            for i in 0..4 {
                if mask & (1 << i) != 0 {
                    let (lo, hi) = cylinder(format!("{i:02b}").as_bytes());
                    live.remove(&lo, hi.as_deref());
                }
            }
            for left in 0..8 {
                for right in left..8 {
                    let lo = cylinder(format!("{left:03b}").as_bytes()).0;
                    let hi = cylinder(format!("{right:03b}").as_bytes()).1;
                    let mut rest = live.clone();
                    rest.remove(&lo, hi.as_deref());
                    assert_eq!(live.survives(&lo, hi.as_deref()), !rest.empty());
                }
            }
        }
    }

    fn check_local(tree: &Frontier, path: &[u8]) {
        let scores = tree.profile(path);
        let n = (1..path.len())
            .rev()
            .find(|&i| scores[i] > 0.0)
            .unwrap_or(0);
        assert_eq!(tree.local_prefix(&path.to_vec()), n);
    }

    #[test]
    fn local_prefix_matches_profile() {
        for mask in 0..256 {
            let mut t = Frontier::new();
            for i in 0..8 {
                if mask & (1 << i) != 0 {
                    let (lo, hi) = cylinder(format!("{i:03b}").as_bytes());
                    t.remove(&lo, hi.as_deref());
                }
            }
            for code in 1..64 {
                check_local(&t, &format!("{code:b}").as_bytes()[1..]);
            }
        }
    }

    #[test]
    fn tiny_neighbour_can_hide_a_larger_live_cylinder() {
        for n in [1020, 1021, 1022, 1023, 1024, 1073, 1074, 1075, 4096] {
            for start in ["0100", "0101"] {
                let mut t = Frontier::new();
                t.remove(&[], None);
                t.add(b"00".to_vec());
                t.add(format!("{start}0{}", "1".repeat(n)).into_bytes());
                check_local(&t, b"0101");
                if n == 4096 {
                    assert_eq!(t.local_prefix(&b"0101".to_vec()), 1);
                }
                t.add(format!("{start}1").into_bytes());
                check_local(&t, b"0101");
                assert_eq!(t.local_prefix(&b"0101".to_vec()), 3);
            }
        }
    }

    #[test]
    fn sample_by_mass_not_block_count() {
        let mut t = Frontier::new();
        t.remove(b"111", None);
        let mut rng = Draw(1729);
        let mut count = [0i32; 4];
        for _ in 0..35000 {
            let leaf = t.draw(&[], &mut Tape::new(), &mut rng);
            count[leaf.len()] += 1;
        }
        for (x, n) in count.into_iter().zip([0, 20000, 10000, 5000]) {
            assert!((x - n).abs() < 400);
        }
        // Condition on the right half, where the ratio is now 2:1.
        let mut short = 0i32;
        for _ in 0..15000 {
            let leaf = t.draw(b"1", &mut Tape::new(), &mut rng);
            if leaf == b"10" {
                short += 1;
            } else {
                assert_eq!(leaf, b"110");
            }
        }
        assert!((short - 10000).abs() < 300);
    }

    #[test]
    fn short_replay_retains_unused_draws() {
        let mut rng = Draw(1);
        let mut t = Tape::new();
        let bits: Vec<_> = (0..131).map(|_| t.bit(&mut rng)).collect();
        t.used = 0;
        for bit in &bits[..7] {
            assert_eq!(t.bit(&mut rng), *bit);
        }
        let changed = t.restart(&mut rng).unwrap();
        assert!(changed < 7);
        for (i, bit) in bits.into_iter().enumerate() {
            let new = t.bit(&mut rng);
            assert!(changed == i || bit == new);
        }
    }

    #[test]
    fn reluctant_doubling() {
        let mut sequence = super::super::Luby::new();
        let actual: Vec<_> = (0..15).map(|_| sequence.next()).collect();
        assert_eq!(actual, [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }
}
