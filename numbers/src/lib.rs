//! Exact signed arithmetic. Escaped words belong to the pool that created them.
mod nat;

// Private execution words: no raw code is accepted from another pool.
// A frozen tape contains addresses into *its* value store only. Serialize the
// mathematical values, never the addresses. This evaluator is single-threaded.
use crate::nat::Nat;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Word([u64; 4]);

/// Little-endian magnitude. Only the pool can resolve an escaped word.
pub enum Digits<'a> {
    Inline([u64; 4]),
    Pooled(&'a [u32]),
}

/// Print a little-endian magnitude after its originating pool has gone away.
pub fn decimal_limbs(digits: Vec<u32>) -> String {
    Nat::from_digits(digits).decimal()
}

pub fn zero() -> Word {
    Word([0; 4])
}
pub fn one() -> Word {
    Word([1, 0, 0, 0])
}

#[test]
fn single_word_arithmetic_keeps_all_64_bits() {
    let mut p = Pool::new();
    let boundary = 1u64 << 32;
    for n in [boundary - 1, boundary, boundary + 1, u64::MAX] {
        let token = n.to_string();
        let w = p.integer(&token);
        assert_eq!(w.0, [n, 0, 0, 0]);
        assert_eq!(w.index_value(), usize::try_from(n).ok());
        assert_eq!(p.show(w), token);
    }
    let n = p.integer(&u64::MAX.to_string());
    let d = p.integer(&boundary.to_string());
    let (q, r) = p.divide(n, d).unwrap();
    assert_eq!(q.0, [boundary - 1, 0, 0, 0]);
    assert_eq!(r.0, [boundary - 1, 0, 0, 0]);
    let (q, r) = p.divide(n, Word::small(2)).unwrap();
    assert_eq!(q.0, [u64::MAX / 2, 0, 0, 0]);
    assert!(r.same(one()));
}

#[test]
fn compact_signs_agree_with_full_magnitudes() {
    let unit = Nat::word(1);
    let reserved = Nat::from_digits(vec![
        0,
        0,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
    ]);
    let magnitudes = [
        Nat::zero(),
        unit.clone(),
        Nat::word(2),
        Nat::from_digits(vec![u32::MAX; 2]),
        Nat::from_digits(vec![0, 0, 1]),
        Nat::from_digits(vec![u32::MAX; 7]),
        reserved.gap(&unit),
        reserved.clone(),
        reserved.add(&unit),
        Nat::from_digits(vec![u32::MAX; 8]),
        Nat::from_digits(vec![1; 9]),
    ];
    let mut pool = Pool::new();
    for x in &magnitudes {
        for y in &magnitudes {
            for sx in [false, true] {
                for sy in [false, true] {
                    let start = pool.mark();
                    let a = pool.signed(x, sx);
                    let b = pool.signed(y, sy);
                    let ready = pool.mark();
                    for sub in [false, true] {
                        let rhs = sy != sub;
                        let (mag, neg) = if sx == rhs {
                            (x.add(y), sx)
                        } else {
                            (x.gap(y), if x.smaller(y) { rhs } else { sx })
                        };
                        let mut reference = pool.clone();
                        let expected = reference.signed(&mag, neg);
                        let fits = [x, y, &mag].iter().all(|n| n.smaller(&reserved));
                        let fast = pool.combine_words(a, b, sub);
                        assert!(fast == fits.then_some(expected));
                        pool.rewind(ready);
                        let mut actual = a;
                        if sub {
                            pool.sub(&mut actual, b);
                        } else {
                            pool.add(&mut actual, b);
                        }
                        assert!(actual == expected);
                        assert_eq!(pool.mark(), reference.mark());
                        assert!(pool.signed(&mag, neg) == expected);
                        assert_eq!(pool.mark(), reference.mark());
                        pool.rewind(ready);
                    }
                    pool.rewind(start);
                }
            }
        }
    }
}

#[test]
fn signed_division_across_word_boundaries() {
    let mut p = Pool::new();
    let minus_one = p.integer("-1");
    assert!(p.divide(minus_one, zero()).is_none());
    // The first reserved inline pattern is 2^256 - 2^64. Straddle it
    // in the quotient, including the adjustment of a negative dividend.
    let low = p.limb_mask(2);
    let mut reserved = p.limb_mask(8);
    p.sub(&mut reserved, low);
    for d in [
        "1",
        "2",
        "10",
        "4294967295",
        "4294967296",
        "18446744073709551615",
        "18446744073709551617",
    ] {
        let divisor = p.integer(d);
        let negative = p.integer(&format!("-{d}"));
        for mut multiple in [zero(), one(), low, reserved] {
            p.mul(&mut multiple, divisor);
            for offset in [minus_one, zero(), one()] {
                let mut x = multiple;
                p.add(&mut x, offset);
                let mut opposite = zero();
                p.sub(&mut opposite, x);
                for a in [x, opposite] {
                    for b in [divisor, negative] {
                        let (mut q, r) = p.divide(a, b).unwrap();
                        assert!(!p.negative(r) && p.less(r, divisor));
                        p.mul(&mut q, b);
                        p.add(&mut q, r);
                        assert!(q.same(a));
                    }
                }
            }
        }
    }
}

#[test]
fn magnitude_never_exposes_a_pool_index() {
    let mut p = Pool::new();
    let limbs = [63, 0, 0, 1];
    let w = Word::from_limbs(limbs).unwrap();
    assert!(matches!(p.digits(w), Digits::Inline(x) if x == limbs));
    assert_eq!(p.residue64(w), 63);
    for tag in [0, 1, u64::MAX] {
        assert!(Word::from_limbs([tag, u64::MAX, u64::MAX, u64::MAX]).is_none());
    }
    let mut negative = zero();
    p.sub(&mut negative, w);
    assert!(matches!(
        p.digits(negative),
        Digits::Pooled([63, 0, 0, 0, 0, 0, 1])
    ));
    assert_eq!(p.residue64(negative), 1);
}

#[test]
fn small_integers_carry_the_sign_and_full_low_limb() {
    let mut p = Pool::new();
    for n in [
        0,
        1,
        i128::from(i64::MAX),
        1 << 63,
        i128::from(u64::MAX),
        1 << 64,
    ] {
        for value in [n, -n] {
            let w = p.integer(&value.to_string());
            assert_eq!(p.small_integer(w), (n < 1 << 64).then_some(value));
        }
    }
}

#[test]
fn magnitude_width_uses_every_limb() {
    let mut p = Pool::new();
    assert!(p.fits_bits(zero(), 0));
    for bit in [0, 1, 30, 31, 32, 33, 63, 64, 127, 128, 255, 256, 257] {
        let mut digits = vec![0; bit / 32 + 1];
        digits[bit / 32] = 1 << (bit % 32);
        let text = decimal_limbs(digits);
        for w in [p.integer(&text), p.integer(&format!("-{text}"))] {
            assert!(!p.fits_bits(w, bit));
            assert!(p.fits_bits(w, bit + 1));
            assert!(p.fits_bits(w, usize::MAX));
        }
    }
}

#[test]
fn roots_at_square_boundaries() {
    let p = &mut Pool::new();
    assert!(p.floor_square_root(zero()) == Some(zero()));
    assert!(p.square_root(zero()) == Some(zero()));
    for digits in ["1", "7", &"9".repeat(90)] {
        let x = p.integer(digits);
        let mut square = x;
        p.mul(&mut square, x);
        let mut before = square;
        p.sub(&mut before, one());
        let mut after = square;
        p.add(&mut after, one());
        let mut lower = x;
        p.sub(&mut lower, one());
        assert!(p.floor_square_root(before) == Some(lower));
        assert!(p.square_root(square) == Some(x));
        assert!(p.floor_square_root(after) == Some(x));
        assert!(p.square_root(after).is_none());
    }
    let negative = p.integer("-1");
    assert!(p.floor_square_root(negative).is_none());
    assert!(p.square_root(negative).is_none());
}

#[test]
fn import_resolves_the_source_before_interning() {
    // First reserved inline pattern, in the same slot in two pools.
    // The opposite signs also place both values in one hash bucket.
    let mut digits = vec![0, 0];
    digits.extend([u32::MAX; 6]);
    let value = decimal_limbs(digits);
    let opposite = format!("-{value}");
    let mut source = Pool::new();
    let mut target = Pool::new();
    let positive = source.integer(&value);
    let negative = target.integer(&opposite);
    assert!(positive.same(negative));
    let moved = target.import(&source, positive);
    assert_eq!(target.show(negative), opposite);
    assert_eq!(target.show(moved), value);
    assert!(target.import(&source, positive).same(moved));
}

#[test]
fn prefix_keeps_the_original_words_and_bucket_heads() {
    let mut p = Pool::new();
    let digits = "7".repeat(120);
    let opposite = format!("-{digits}");
    let value = p.integer(&digits);
    let mark = p.mark();
    // Equal magnitudes share a bucket. A head installed after the
    // mark must not remain in the independent prefix.
    let negative = p.integer(&opposite);
    let mut q = p.prefix(mark);
    assert!(q.integer(&digits).same(value));
    let fresh = q.integer("-19");
    assert!(!q.integer(&opposite).same(fresh));
    assert_eq!(p.show(negative), opposite);
    assert_eq!(q.show(fresh), "-19");
    q.rewind(mark);
    assert!(q.integer(&digits).same(value));
}

#[test]
fn rewind_keeps_one_live_value_across_slot_reuse() {
    let digits = "8".repeat(120);
    let negative = format!("-{digits}");
    let mut p = Pool::new();
    let prior = p.integer(&digits);
    let mark = p.mark();
    for text in ["0", "42", "-1", &digits, "-9", &negative] {
        let dropped = p.integer("-17");
        let mut saved = p.integer(text);
        let raw = saved;
        let transient = saved.escaped() && saved.0[0] as usize >= mark;
        p.integer("-21");
        p.rewind_keep(mark, &mut saved);
        assert_eq!(p.mark(), mark + usize::from(transient));
        assert_eq!(p.show(saved), text);
        assert!(p.integer(text).same(saved));
        assert!(p.integer(&digits).same(prior));
        if transient {
            assert!(saved.same(dropped));
            // The former handle now names an unrelated integer.
            assert!(raw.same(p.integer("-25")));
        } else {
            assert!(saved.same(raw));
        }
        assert_eq!(p.show(saved), text);
        p.rewind(mark);
    }
}

impl Word {
    /// Construct an unsigned inline value, rejecting reserved pool tags.
    pub fn from_limbs(limbs: [u64; 4]) -> Option<Self> {
        let w = Word(limbs);
        (!w.escaped()).then_some(w)
    }
    fn escaped(self) -> bool {
        self.0[1] == u64::MAX && self.0[2] == u64::MAX && self.0[3] == u64::MAX
    }
    fn index(i: usize) -> Self {
        Word([i as u64, u64::MAX, u64::MAX, u64::MAX])
    }

    fn inline(n: &Nat) -> Option<Self> {
        let limbs = n.digits();
        if limbs.len() > 8 {
            return None;
        }
        let mut out = zero();
        for (i, &limb) in limbs.iter().enumerate() {
            out.0[i / 2] |= (limb as u64) << ((i % 2) * 32);
        }
        Self::from_limbs(out.0)
    }
    fn limbs(self) -> [u32; 8] {
        assert!(!self.escaped());
        std::array::from_fn(|i| (self.0[i / 2] >> (32 * (i % 2))) as u32)
    }
    fn unpack(self) -> Nat {
        Nat::from_digits(self.limbs().to_vec())
    }
    fn less(self, b: Self) -> bool {
        let mut i = 4;
        while i > 0 {
            i -= 1;
            if self.0[i] != b.0[i] {
                return self.0[i] < b.0[i];
            }
        }
        false
    }
    fn add(self, b: Self) -> Option<Self> {
        let mut z = zero();
        let mut c = 0u128;
        for k in 0..4 {
            c += self.0[k] as u128 + b.0[k] as u128;
            z.0[k] = c as u64;
            c >>= 64;
        }
        if c != 0 || z.escaped() {
            None
        } else {
            Some(z)
        }
    }
    fn gap(self, b: Self) -> Self {
        let (x, y) = if self.less(b) { (b, self) } else { (self, b) };
        let mut z = zero();
        let mut borrow = 0u128;
        for i in 0..4 {
            let v = (1u128 << 64) + x.0[i] as u128 - y.0[i] as u128 - borrow;
            z.0[i] = v as u64;
            borrow = 1 - (v >> 64);
        }
        z
    }
    fn mul(self, b: Self) -> Option<Self> {
        let mut z = zero();
        for i in 0..4 {
            if self.0[i] == 0 {
                continue;
            }
            let mut c = 0u128;
            for j in 0..4 {
                if i + j >= 4 {
                    if b.0[j] != 0 {
                        return None;
                    }
                } else {
                    c += self.0[i] as u128 * b.0[j] as u128 + z.0[i + j] as u128;
                    z.0[i + j] = c as u64;
                    c >>= 64;
                }
            }
            if c != 0 {
                return None;
            }
        }
        if z.escaped() {
            None
        } else {
            Some(z)
        }
    }
}

#[derive(Clone)]
struct Big {
    negative: bool,
    value: Nat,
    next: Option<usize>,
}
#[derive(Clone)]
pub struct Pool {
    values: Vec<Big>,
    buckets: HashMap<u64, usize>,
}
impl Default for Pool {
    fn default() -> Self {
        Self::new()
    }
}
impl Pool {
    pub fn new() -> Self {
        let mut p = Self {
            values: Vec::new(),
            buckets: HashMap::new(),
        };
        // A cached ordinary integer, with no dependence on q.
        let neg_one = p.signed(&Nat::word(1), true);
        assert!(neg_one.0 == Word::index(0).0);
        p
    }

    fn signed(&mut self, n: &Nat, negative: bool) -> Word {
        if n.digits().is_empty() {
            return zero();
        }
        if !negative {
            if let Some(w) = Word::inline(n) {
                return w;
            }
        }
        self.intern(n.digits(), negative)
    }
    fn bucket(digits: &[u32]) -> u64 {
        let mut h = 0xcbf29ce484222325u64;
        for &limb in digits {
            h = (h ^ limb as u64).wrapping_mul(0x100000001b3);
        }
        h
    }
    pub fn mark(&self) -> usize {
        self.values.len()
    }
    /// Copy a saved prefix without cloning later limbs. Links between
    /// interned values point backwards, so only bucket heads need rebuilding.
    pub fn prefix(&self, mark: usize) -> Self {
        let values = self.values[..mark].to_vec();
        let mut buckets = HashMap::with_capacity(mark);
        for (i, v) in values.iter().enumerate() {
            buckets.insert(Self::bucket(v.value.digits()), i);
        }
        Self { values, buckets }
    }

    // Escaped words belong to the arena that allocated them. Pop the
    // hash-cons chains in reverse insertion order along with that arena.
    pub fn rewind(&mut self, mark: usize) {
        while self.values.len() > mark {
            let old = self.values.pop().unwrap();
            let h = Self::bucket(old.value.digits());
            if let Some(prev) = old.next {
                self.buckets.insert(h, prev);
            } else {
                self.buckets.remove(&h);
            }
        }
    }

    /// Rewind scratch arithmetic, keeping one live result. Only a word
    /// allocated after the mark can change its address.
    pub fn rewind_keep(&mut self, mark: usize, word: &mut Word) {
        let i = word.0[0] as usize;
        let keep = (word.escaped() && i >= mark).then(|| self.values[i].clone());
        self.rewind(mark);
        if let Some(old) = keep {
            *word = self.signed(&old.value, old.negative);
        }
    }

    // A fingerprint only selects a bucket. Full canonical limb comparison
    // is required, including when a collision was chosen deliberately.
    fn intern(&mut self, digits: &[u32], negative: bool) -> Word {
        debug_assert!(digits.last().is_some_and(|&top| top != 0));
        let h = Self::bucket(digits);
        let head = self.buckets.get(&h).copied();
        let mut walk = head;
        while let Some(i) = walk {
            let b = &self.values[i];
            if b.negative == negative && b.value.digits() == digits {
                return Word::index(i);
            }
            walk = b.next;
        }
        let i = self.values.len();
        self.values.push(Big {
            value: Nat::from_digits(digits.to_vec()),
            negative,
            next: head,
        });
        self.buckets.insert(h, i);
        Word::index(i)
    }
    /// Bring a checked integer into this pool. An escaped address belongs
    /// only to its original pool, even when the two prefixes have equal size.
    pub fn import(&mut self, from: &Self, w: Word) -> Word {
        if !w.escaped() {
            return w;
        }
        let value = &from.values[w.0[0] as usize];
        self.signed(&value.value, value.negative)
    }

    /// Largest unsigned magnitude in n little-endian 32-bit limbs.
    pub fn limb_mask(&mut self, n: usize) -> Word {
        self.signed(&Nat::from_digits(vec![u32::MAX; n]), false)
    }

    pub fn negative(&self, w: Word) -> bool {
        w.escaped() && self.values[w.0[0] as usize].negative
    }
    /// Borrow a word's magnitude without allocation. Obtain the sign with `negative`.
    pub fn digits(&self, w: Word) -> Digits<'_> {
        if w.escaped() {
            Digits::Pooled(self.values[w.0[0] as usize].value.digits())
        } else {
            Digits::Inline(w.0)
        }
    }
    // Only the low limb contributes modulo 64. A pooled word stores
    // an index, so read the signed magnitude without copying its limbs.
    pub fn residue64(&self, w: Word) -> u32 {
        let low = if w.escaped() {
            let big = &self.values[w.0[0] as usize];
            let digit = big.value.digits()[0]; // zero is always inline
            if big.negative {
                digit.wrapping_neg()
            } else {
                digit
            }
        } else {
            w.0[0] as u32
        };
        low % 64
    }
    fn magnitude(&self, w: Word) -> Nat {
        if w.escaped() {
            self.values[w.0[0] as usize].value.clone()
        } else {
            w.unpack()
        }
    }
    pub fn add(&mut self, dst: &mut Word, b: Word) {
        if b.0 == zero().0 {
            return;
        }
        if dst.0 == zero().0 {
            *dst = b;
            return;
        }
        if !dst.escaped() && !b.escaped() {
            if let Some(v) = dst.add(b) {
                *dst = v;
                return;
            }
        }
        self.combine(dst, b, false);
    }
    pub fn sub(&mut self, dst: &mut Word, b: Word) {
        if dst.0 == b.0 {
            *dst = zero();
            return;
        }
        if !dst.escaped() && !b.escaped() && !dst.less(b) {
            *dst = dst.gap(b);
            return;
        }
        self.combine(dst, b, true);
    }
    // A negative integer always lives in the pool, even when its
    // magnitude fits an ordinary word. Reject reserved encodings too.
    fn compact(&self, w: Word) -> Option<(Word, bool)> {
        if !w.escaped() {
            return Some((w, false));
        }
        let n = &self.values[w.0[0] as usize];
        Some((Word::inline(&n.value)?, n.negative))
    }

    /// Return a signed value with at most one limb of magnitude. No
    /// pool address crosses the boundary, even for a small negative.
    pub fn small_integer(&self, w: Word) -> Option<i128> {
        let (magnitude, negative) = self.compact(w)?;
        let n = i128::from(magnitude.single_value()?);
        Some(if negative { -n } else { n })
    }

    fn combine_words(&mut self, a: Word, b: Word, subtract: bool) -> Option<Word> {
        let (x, sx) = self.compact(a)?;
        let (y, sign) = self.compact(b)?;
        let sy = sign != subtract;
        let (value, negative) = if sx == sy {
            (x.add(y)?, sx)
        } else {
            (x.gap(y), if x.less(y) { sy } else { sx })
        };
        if !negative {
            return Some(value);
        }

        // Borrow canonical digits for the lookup. Only a genuinely new
        // magnitude needs storage, and cancellation always returns zero.
        let limbs = value.limbs();
        Some(match limbs.iter().rposition(|&d| d != 0) {
            Some(top) => self.intern(&limbs[..=top], true),
            None => zero(),
        })
    }

    fn combine(&mut self, dst: &mut Word, b: Word, subtract: bool) {
        if let Some(v) = self.combine_words(*dst, b, subtract) {
            *dst = v;
            return;
        }
        let x = self.magnitude(*dst);
        let y = self.magnitude(b);
        let sx = self.negative(*dst);
        let sy = self.negative(b) != subtract;
        *dst = if sx == sy {
            self.signed(&x.add(&y), sx)
        } else {
            self.signed(&x.gap(&y), if x.smaller(&y) { sy } else { sx })
        };
    }
    pub fn mul(&mut self, dst: &mut Word, b: Word) {
        if dst.0 == zero().0 || b.0 == zero().0 {
            *dst = zero();
            return;
        }
        if b.0 == one().0 {
            return;
        }
        if dst.0 == one().0 {
            *dst = b;
            return;
        }
        if !dst.escaped() && !b.escaped() {
            if let Some(v) = dst.mul(b) {
                *dst = v;
                return;
            }
        }
        let n = self.magnitude(*dst).mul(&self.magnitude(b));
        *dst = self.signed(&n, self.negative(*dst) != self.negative(b));
    }
    pub fn integer(&mut self, token: &str) -> Word {
        let minus = token.starts_with('-');
        let digits = if minus { &token[1..] } else { token };
        if let Ok(x) = digits.parse::<u64>() {
            if !minus || x == 0 {
                return Word::single(x);
            }
            if x == 1 {
                return Word::index(0);
            }
        }
        let n = Nat::parse(digits);
        self.signed(&n, minus)
    }
    pub fn fits_bits(&self, n: Word, bits: usize) -> bool {
        // Inspect the first partial limb and all higher ones. The
        // total bit length of a valid vector need not fit in usize.
        fn fits<T: Copy + Into<u64>>(limbs: &[T], bits: usize) -> bool {
            let width = std::mem::size_of::<T>() * 8;
            let Some((&low, high)) = limbs
                .get(bits / width..)
                .and_then(|tail| tail.split_first())
            else {
                return true;
            };
            low.into() >> (bits % width) == 0 && high.iter().rev().all(|&x| x.into() == 0)
        }
        match self.digits(n) {
            Digits::Inline(xs) => fits(&xs, bits),
            Digits::Pooled(xs) => fits(xs, bits),
        }
    }
    pub fn show(&self, n: Word) -> String {
        if let Some(x) = n.single_value() {
            return x.to_string();
        }
        let mut s = String::new();
        if self.negative(n) {
            s.push('-');
        }
        s.push_str(&self.magnitude(n).decimal());
        s
    }
}

impl Word {
    // Arithmetic uses the full low limb, even on a narrower host.
    fn single(n: u64) -> Self {
        Word([n, 0, 0, 0])
    }
    fn single_value(self) -> Option<u64> {
        match self.0 {
            [n, 0, 0, 0] => Some(n),
            _ => None,
        }
    }
    pub fn small(n: usize) -> Self {
        Self::single(n as u64)
    }
    pub fn index_value(self) -> Option<usize> {
        self.single_value()?.try_into().ok()
    }
    pub fn same(self, b: Self) -> bool {
        self.0 == b.0
    }
}

impl Pool {
    pub fn less(&self, a: Word, b: Word) -> bool {
        if !a.escaped() && !b.escaped() {
            return a.less(b);
        }
        let left = self.negative(a);
        if left != self.negative(b) {
            return left;
        }
        if left {
            self.magnitude(b).smaller(&self.magnitude(a))
        } else {
            self.magnitude(a).smaller(&self.magnitude(b))
        }
    }
    pub fn divide(&mut self, a: Word, b: Word) -> Option<(Word, Word)> {
        if b.same(zero()) {
            return None;
        }
        if let (Some(x), Some(y)) = (a.single_value(), b.single_value()) {
            return Some((Word::single(x / y), Word::single(x % y)));
        }
        let (q, r) = self.magnitude(a).divide(&self.magnitude(b));
        let minus = self.negative(a) != self.negative(b);
        let mut quo = self.signed(&q, minus);
        if self.negative(a) && !r.digits().is_empty() {
            if self.negative(b) {
                self.add(&mut quo, one())
            } else {
                self.sub(&mut quo, one())
            }
            let residual = self.magnitude(b).gap(&r);
            return Some((quo, self.signed(&residual, false)));
        }
        Some((quo, self.signed(&r, false)))
    }
}

impl Pool {
    /// Greatest integer r ≥ 0 with r*r ≤ n.
    pub fn floor_square_root(&mut self, n: Word) -> Option<Word> {
        let (root, _) = self.root(n)?;
        Some(self.signed(&root, false))
    }

    /// Exact nonnegative root for repeated operands such as x*x = 144.
    pub fn square_root(&mut self, n: Word) -> Option<Word> {
        let (root, remainder) = self.root(n)?;
        remainder
            .digits()
            .is_empty()
            .then(|| self.signed(&root, false))
    }

    fn root(&self, n: Word) -> Option<(Nat, Nat)> {
        if self.negative(n) {
            return None;
        }
        Some(self.magnitude(n).sqrt_rem())
    }
}
