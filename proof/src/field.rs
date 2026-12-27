//! Runtime Montgomery arithmetic for the experimental late-field replay.
//! q = k * 2^128 + 1 with k odd and 126 bits. Elements stay below q.
//! Variable-time operations on public test data. No hiding or succinctness.
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};

#[cfg(feature = "bench")]
#[path = "../bench/extension.rs"]
pub mod bench;
mod composition;
mod deep;
pub(crate) use deep::Projection;
#[cfg(any(test, feature = "experimental-gold"))]
mod entropy;
mod fold;
mod fri;
#[cfg(any(feature = "experimental-gold", all(test, feature = "comparison")))]
pub(crate) mod gold;
pub(crate) use fri::{Public, Trace};
mod link;
mod merkle;
mod padding;
pub(crate) use padding::{Extended, HORNER};
pub(crate) type Table = [Vec<Element>; 5];
type Limbs = [u64; 4];
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Element(Limbs);

pub struct Field {
    q: Limbs,
    r2: Limbs,
    one: Element,
    root: Element,
    pub attempts: u32,
}
pub(crate) const ZERO: Element = Element([0; 4]);

fn sub(a: Limbs, b: Limbs) -> (Limbs, bool) {
    let mut c = [0; 4];
    let mut borrow = false;
    for i in 0..4 {
        let (v, b1) = a[i].overflowing_sub(b[i]);
        let (v, b2) = v.overflowing_sub(u64::from(borrow));
        c[i] = v;
        borrow = b1 || b2;
    }
    (c, borrow)
}
fn plus(a: Limbs, b: Limbs) -> Limbs {
    let mut c = [0; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let v = u128::from(a[i]) + u128::from(b[i]) + carry;
        c[i] = v as u64;
        carry = v >> 64;
    }
    c
}
fn canonical(a: Limbs, q: Limbs) -> Limbs {
    let (z, borrow) = sub(a, q);
    if borrow {
        a
    } else {
        z
    }
}
/// Four-limb Montgomery reduction, exposed for the independent Lean check.
/// Requires q ≡ 1 mod 2^64, 2^253 ≤ q < 2^254 and y < q.
pub fn mont(a: Limbs, b: Limbs, q: Limbs) -> Limbs {
    debug_assert!(q[0] == 1 && q[1] == 0);
    // x + y*z + c never exceeds 2^128-1.
    #[inline(always)]
    fn mac(x: u64, y: u64, z: u64, c: u64) -> (u64, u64) {
        let v = u128::from(x) + u128::from(y) * u128::from(z) + u128::from(c);
        (v as u64, (v >> 64) as u64)
    }
    // t < 2q < 2^255 before and after every round, so t fits four limbs.
    let mut t = [0u64; 4];
    for x in a {
        let (t0, c) = mac(t[0], x, b[0], 0);
        let (t1, c) = mac(t[1], x, b[1], c);
        let (t2, c) = mac(t[2], x, b[2], c);
        let (t3, t4) = mac(t[3], x, b[3], c);
        // q = [1, 0, q2, q3]. Adding m = -t0 clears the low limb, with a
        // carry exactly when t0 is nonzero. The second limb takes no product.
        let m = t0.wrapping_neg();
        let (r0, c) = t1.overflowing_add(u64::from(t0 != 0));
        let (r1, c) = mac(t2, m, q[2], u64::from(c));
        let (r2, c) = mac(t3, m, q[3], c);
        t = [r0, r1, r2, t4 + c];
    }
    canonical(t, q)
}

pub(crate) const CANDIDATE_LIMIT: u32 = 100_000;
pub(crate) const FREE_BITS: u32 = 124;
pub(crate) const PRIME_LOWER_BITS: usize = 128 + FREE_BITS as usize + 1;

impl Field {
    pub fn select(commitment: &[u8; 32]) -> Result<Self, String> {
        for counter in 0u32..CANDIDATE_LIMIT {
            let mut h = Shake256::default();
            h.update(b"No/projection/254/v1");
            h.update(commitment);
            h.update(&counter.to_le_bytes());
            let mut bytes = [0; 32];
            h.finalize_xof().read(&mut bytes);
            let k = (u128::from_le_bytes(bytes[..16].try_into().unwrap())
                & ((1 << (FREE_BITS + 2)) - 1))
                | (1 << (FREE_BITS + 1))
                | 1;
            let a = u128::from_le_bytes(bytes[16..].try_into().unwrap());
            if a < 2 {
                continue;
            }
            let q = [1, 0, k as u64, (k >> 64) as u64];
            debug_assert_eq!(k.ilog2() as usize + 128, PRIME_LOWER_BITS);
            let mut r = [1, 0, 0, 0];
            for _ in 0..256 {
                r = canonical(plus(r, r), q);
            }
            let mut r2 = r;
            for _ in 0..256 {
                r2 = canonical(plus(r2, r2), q);
            }
            let mut f = Self {
                q,
                r2,
                one: Element(r),
                root: ZERO,
                attempts: counter + 1,
            };
            let base = f.encode(a);
            let w = f.pow(base, k);
            let mut test = w;
            for _ in 0..127 {
                test = f.mul(test, test);
            }
            // Proth's criterion. The same witness establishes that w
            // has order exactly 2^128, so every smaller radix-2 root follows.
            if f.add(test, f.one) == ZERO {
                f.root = w;
                return Ok(f);
            }
        }
        Err("prime selection exhausted".into())
    }
    pub fn canonical(&self, x: Element) -> [u64; 4] {
        mont(x.0, [1, 0, 0, 0], self.q)
    }
    pub fn modulus(&self) -> String {
        hex(self.q)
    }
    fn encode(&self, x: u128) -> Element {
        Element(mont([x as u64, (x >> 64) as u64, 0, 0], self.r2, self.q))
    }
    // Big-endian stream of 256-bit blocks, little-endian limbs within
    // each block. Converting a block below R with R² mod q is valid since
    // their product is below R*q. Multiplying an encoded value by R² via
    // REDC advances it one whole block.
    pub fn blocks(&self, blocks: impl Iterator<Item = Limbs>) -> Element {
        let mut acc = ZERO;
        for block in blocks {
            let piece = Element(mont(block, self.r2, self.q));
            acc = if acc == ZERO {
                piece
            } else {
                self.add(Element(mont(acc.0, self.r2, self.q)), piece)
            };
        }
        acc
    }
    pub fn project(&self, digits: &[u64]) -> Element {
        self.project_digits(digits)
    }
    pub(crate) fn project_digits<T: Copy + Into<u64>>(&self, digits: &[T]) -> Element {
        self.blocks(digits.chunks(16).rev().map(|block| {
            let mut limbs = [0; 4];
            for (j, &v) in block.iter().enumerate() {
                limbs[j / 4] |= v.into() << (16 * (j % 4));
            }
            limbs
        }))
    }
    // The emitter writes one little-endian word. Feed its high block
    // first, padding only the high end of a partial block with zeros.
    pub(crate) fn project_bytes(&self, word: &[u8]) -> Element {
        self.blocks(word.chunks(32).rev().map(|part| {
            let mut b = [0u8; 32];
            b[..part.len()].copy_from_slice(part);
            std::array::from_fn(|i| u64::from_le_bytes(b[i * 8..(i + 1) * 8].try_into().unwrap()))
        }))
    }
    pub fn add(&self, a: Element, b: Element) -> Element {
        Element(canonical(plus(a.0, b.0), self.q))
    }
    pub(crate) fn sub(&self, a: Element, b: Element) -> Element {
        let (r, borrow) = sub(a.0, b.0);
        Element(if borrow { plus(r, self.q) } else { r })
    }
    pub fn mul(&self, a: Element, b: Element) -> Element {
        Element(mont(a.0, b.0, self.q))
    }
    fn pow(&self, mut a: Element, mut k: u128) -> Element {
        let mut v = self.one;
        while k > 0 {
            if k & 1 == 1 {
                v = self.mul(v, a)
            }
            a = self.mul(a, a);
            k >>= 1;
        }
        v
    }
    fn inverse_size(&self, n: usize) -> Element {
        debug_assert!(n.is_power_of_two());
        // 1/2 mod q = (q+1)/2.
        let half = Element(mont(
            [
                1,
                self.q[2] << 63,
                (self.q[2] >> 1) | (self.q[3] << 63),
                self.q[3] >> 1,
            ],
            self.r2,
            self.q,
        ));
        self.pow(half, u128::from(n.ilog2()))
    }
    fn fft(&self, a: &mut [Element], inverse: bool) {
        let n = a.len();
        assert!(n.is_power_of_two() && n >= 2);
        let mut w = self.generator(n);
        if inverse {
            w = self.pow(w, (n - 1) as u128);
        }
        for i in 0..n {
            let j = i.reverse_bits() >> (usize::BITS - n.ilog2());
            if i < j {
                a.swap(i, j)
            }
        }
        // A size-m stage uses every (n/m)-th power of the same root.
        // Generate the powers once instead of restarting at each block.
        let mut powers = Vec::with_capacity(n / 2);
        let mut power = self.one;
        for _ in 0..n / 2 {
            powers.push(power);
            power = self.mul(power, w);
        }
        let mut size = 2;
        while size <= n {
            let step = n / size;
            for block in a.chunks_exact_mut(size) {
                let (left, right) = block.split_at_mut(size / 2);
                for ((x, y), &tw) in left.iter_mut().zip(right).zip(powers.iter().step_by(step)) {
                    let t = self.mul(*y, tw);
                    *y = self.sub(*x, t);
                    *x = self.add(*x, t);
                }
            }
            size *= 2;
        }
        if inverse {
            let scale = self.inverse_size(n);
            for x in a {
                *x = self.mul(*x, scale)
            }
        }
    }
    pub(crate) fn roundtrip(&self, input: &[Element]) -> Result<String, String> {
        let mut a = input.to_vec();
        a.resize(input.len().next_power_of_two().max(2), ZERO);
        self.fft(&mut a, true);
        let sample = hex(self.canonical(a[1]));
        self.fft(&mut a, false);
        if a[..input.len()] != *input || a[input.len()..].iter().any(|x| *x != ZERO) {
            return Err("projection FFT round trip failed".into());
        }
        Ok(sample)
    }
}
fn hex(limbs: Limbs) -> String {
    let [a, b, c, d] = limbs;
    format!("0x{d:016x}{c:016x}{b:016x}{a:016x}")
}

#[test]
fn canonical_data_montgomery_twiddles() {
    let f = Field::select(&[0x59; 32]).unwrap();
    // The transform only multiplies data by encoded twiddles and scales.
    // The common input scale thus propagates to every output coefficient.
    let mut encoded: Vec<_> = (0..256)
        .map(|x| f.blocks(std::iter::once([x, u64::MAX, x * 3, u64::MAX])))
        .collect();
    let mut plain: Vec<_> = encoded.iter().map(|&e| Element(f.canonical(e))).collect();
    for inverse in [true, false] {
        f.fft(&mut encoded, inverse);
        f.fft(&mut plain, inverse);
        for (&a, &b) in encoded.iter().zip(&plain) {
            assert_eq!(f.canonical(a), b.0);
        }
    }
}

#[test]
fn staged_fft_matches_horner_at_every_point() {
    for seed in [1, 31, 87] {
        let f = Field::select(&[seed; 32]).unwrap();
        for bits in 1..=7 {
            let n = 1usize << bits;
            let original: Vec<_> = (0..n)
                .map(|i| {
                    f.blocks(std::iter::once([
                        i as u64,
                        u64::MAX,
                        (!i) as u64,
                        seed as u64,
                    ]))
                })
                .collect();
            let mut actual = original.clone();
            f.fft(&mut actual, false);
            for (x, value) in f.points(n, f.one).zip(&actual) {
                let by_definition = original
                    .iter()
                    .rev()
                    .fold(ZERO, |a, &b| f.add(b, f.mul(x, a)));
                assert_eq!(*value, by_definition);
            }
            f.fft(&mut actual, true);
            assert_eq!(actual, original);
        }
    }
}

#[cfg(test)]
mod wire_tests;
