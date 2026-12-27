//! Integer arithmetic decoding of finite prefixes. Both intervals are
//! half-open, so the endpoint 2^32 needs one extra bit. The coder never
//! multiplies denominators along a path.
const FULL: u64 = 1 << 32;
const HALF: u64 = FULL / 2;
const QUARTER: u64 = HALF / 2;

#[derive(Clone)]
pub struct Range {
    low: u64,
    high: u64,
    // Every completion of the bits read so far lies in [a,b).
    a: u64,
    b: u64,
    emitted: usize,
    deferred: usize,
}
impl Range {
    pub fn new() -> Self {
        Self {
            low: 0,
            high: FULL,
            a: 0,
            b: FULL,
            emitted: 0,
            deferred: 0,
        }
    }

    fn boundary(&self, n: usize, i: usize) -> u64 {
        self.low + (self.high - self.low) * i as u64 / n as u64
    }

    // Project the original child before the supplied prefix resolves it.
    // The endpoints are still in the parent's scale.
    pub fn child(&self, n: usize, index: usize) -> Self {
        debug_assert!(index < n && n <= 1 << 30);
        let low = self.boundary(n, index);
        let high = self.boundary(n, index + 1);
        Self {
            low,
            high,
            a: low,
            b: high,
            ..self.clone()
        }
    }

    pub fn select(
        &mut self,
        n: usize,
        weights: &[u32],
        mut next: impl FnMut() -> Option<bool>,
    ) -> Option<usize> {
        let width = self.high - self.low;
        // After renormalization width exceeds 2^30. The caller checks
        // this bound before constructing a choice.
        let mut cuts = Vec::new();
        if !weights.is_empty() {
            let total: u64 = weights.iter().map(|&w| u64::from(w)).sum();
            let mut prefix = 0u64;
            let mut prev = self.low;
            for (i, &w) in weights.iter().enumerate() {
                prefix += u64::from(w);
                let rounded =
                    self.low + (u128::from(width) * u128::from(prefix) / u128::from(total)) as u64;
                // Leave at least one slot for each positive-weight child.
                prev = rounded.max(prev + 1).min(self.high - (n - i - 1) as u64);
                cuts.push(prev);
            }
        }
        let boundary = |i: usize| {
            if i == 0 {
                self.low
            } else if cuts.is_empty() {
                self.low + width * i as u64 / n as u64
            } else {
                cuts[i - 1]
            }
        };
        loop {
            let (mut l, mut r) = (0, n);
            while l + 1 < r {
                let m = (l + r) / 2;
                if boundary(m) <= self.a {
                    l = m
                } else {
                    r = m
                }
            }
            let high = boundary(r);
            if self.b <= high {
                self.low = boundary(l);
                self.high = high;
                self.renormalize(|_, _, _| {});
                return Some(l);
            }
            let mid = (self.a + self.b) / 2;
            if next()? {
                self.a = mid
            } else {
                self.b = mid
            }
        }
    }

    // The ordinary walk may choose an unforced child only inside the
    // supplied live cylinder [a,b). Keep its entire intersection open
    // for later choices. Extending the bit string with zeroes here can
    // prematurely exclude a viable grandchild at a non-dyadic split.
    pub fn prefer(&mut self, n: usize, preferred: usize, bits: &mut Vec<u8>) -> usize {
        debug_assert!(preferred < n && n <= 1 << 30);
        let width = self.high - self.low;
        let boundary = |i: usize| self.boundary(n, i);
        let choice = if boundary(preferred) < self.b && self.a < boundary(preferred + 1) {
            preferred
        } else {
            // Largest i such that floor(width * i / n) <= a - low.
            (((self.a - self.low + 1) * n as u64 - 1) / width) as usize
        };
        (self.low, self.high) = (boundary(choice), boundary(choice + 1));
        self.a = self.a.max(self.low);
        self.b = self.b.min(self.high);
        self.renormalize(|start, deferred, bit| {
            // Some high bits can already be present in the supplied
            // cylinder. Only append the part beyond its right edge.
            if bits.len() == start {
                bits.push(bit);
            }
            if bits.len() < start + 1 + deferred {
                bits.resize(start + 1 + deferred, bit ^ 1);
            }
        });
        choice
    }

    fn renormalize(&mut self, mut emit: impl FnMut(usize, usize, u8)) {
        loop {
            let shift = if self.high <= HALF {
                0
            } else if self.low >= HALF {
                HALF
            } else if self.low >= QUARTER && self.high <= 3 * QUARTER {
                QUARTER
            } else {
                break;
            };
            if shift == QUARTER {
                self.deferred += 1;
            } else {
                emit(
                    self.emitted,
                    self.deferred,
                    if shift == 0 { b'0' } else { b'1' },
                );
                self.emitted += 1 + self.deferred;
                self.deferred = 0;
            }
            self.low = (self.low - shift) * 2;
            self.high = (self.high - shift) * 2;
            self.a = (self.a - shift) * 2;
            self.b = (self.b - shift) * 2;
        }
    }

    // Either kind of renormalization doubles the local width.
    pub fn mass(&self) -> (u64, usize) {
        (self.high - self.low, 32 + self.emitted + self.deferred)
    }

    // Reconstruct the global dyadic endpoints only for display. A middle
    // half shift defers the complement of the next emitted leading bit.
    pub fn bound(&self, bits: &[u8], upper: bool) -> Option<Vec<u8>> {
        let v = if upper { self.high - 1 } else { self.low };
        let mut out = bits[..self.emitted].to_vec();
        let first = if v < HALF { b'0' } else { b'1' };
        out.push(first);
        out.resize(
            out.len() + self.deferred,
            if first == b'0' { b'1' } else { b'0' },
        );
        for i in (0..31).rev() {
            out.push(if v & (1 << i) == 0 { b'0' } else { b'1' });
        }
        if upper {
            while out.last() == Some(&b'1') {
                out.pop();
            }
            let last = out.last_mut()?;
            *last = b'1';
        }
        while out.last() == Some(&b'0') {
            out.pop();
        }
        Some(out)
    }
    pub fn endpoint(&self, bits: &[u8], upper: bool) -> String {
        let Some(out) = self.bound(bits, upper) else {
            return "0b1".to_string();
        };
        if out.is_empty() {
            return "0b0".to_string();
        }
        format!("0b0.{}", String::from_utf8(out).unwrap())
    }
}
