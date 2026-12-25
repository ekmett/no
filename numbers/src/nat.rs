// Canonical little-endian base-2^32 naturals. Zero has no digits.
// Only the digit and its carry are fixed-width. No external bigint library.
#[derive(Clone)]
pub struct Nat(Vec<u32>);

impl Nat {
    pub fn zero() -> Self {
        Nat(Vec::new())
    }

    pub fn word(x: u32) -> Self {
        if x == 0 {
            Self::zero()
        } else {
            Nat(vec![x])
        }
    }

    pub fn from_digits(mut digits: Vec<u32>) -> Self {
        while digits.last() == Some(&0) {
            digits.pop();
        }
        Nat(digits)
    }

    pub fn parse(s: &str) -> Self {
        assert!(!s.is_empty());
        // 10^9 fits in one limb. The input block and every propagated
        // carry are below scale, so the multiply-add fits in u64.
        let mut limbs: Vec<u32> = Vec::new();
        for block in s.as_bytes().chunks(9) {
            let scale = 10u64.pow(block.len() as u32);
            let mut carry = 0u64;
            for &b in block {
                assert!(b.is_ascii_digit());
                carry = carry * 10 + u64::from(b - b'0');
            }
            for limb in &mut limbs {
                carry += u64::from(*limb) * scale;
                *limb = carry as u32;
                carry >>= 32;
            }
            if carry != 0 {
                limbs.push(carry as u32);
            }
        }
        Nat(limbs)
    }

    pub fn digits(&self) -> &[u32] {
        &self.0
    }

    fn digit(&self, i: usize) -> u64 {
        if i < self.0.len() {
            self.0[i] as u64
        } else {
            0
        }
    }

    pub fn same(&self, other: &Self) -> bool {
        self.0 == other.0
    }

    pub fn smaller(&self, other: &Self) -> bool {
        let mut i = self.0.len();
        if i != other.0.len() {
            return i < other.0.len();
        }
        while i != 0 {
            i -= 1;
            if self.0[i] != other.0[i] {
                return self.0[i] < other.0[i];
            }
        }
        false
    }

    pub fn add(&self, b: &Self) -> Self {
        let mut d = Vec::new();
        let mut carry: u64 = 0;
        let mut i = 0;
        while i < self.0.len() || i < b.0.len() {
            let s = self.digit(i) + b.digit(i) + carry;
            d.push(s as u32);
            carry = s >> 32;
            i += 1;
        }
        if carry != 0 {
            d.push(carry as u32);
        }
        Nat(d)
    }

    // Compute |self-b| without ever subtracting a larger unsigned value.
    pub fn gap(&self, b: &Self) -> Self {
        let (hi, lo) = if self.smaller(b) {
            (b, self)
        } else {
            (self, b)
        };
        let mut d = Vec::new();
        let mut borrow: u64 = 0;
        for i in 0..hi.0.len() {
            let v = (1u64 << 32) + hi.digit(i) - lo.digit(i) - borrow;
            d.push(v as u32);
            borrow = 1 - (v >> 32);
        }
        assert!(borrow == 0);
        Self::from_digits(d)
    }

    pub fn mul(&self, b: &Self) -> Self {
        if self.0.is_empty() || b.0.is_empty() {
            return Self::zero();
        }
        let mut d = vec![0u32; self.0.len() + b.0.len()];
        for i in 0..self.0.len() {
            let mut carry: u64 = 0;
            for j in 0..b.0.len() {
                // (B-1)^2 + (B-1) + (B-1) = B^2-1, B = 2^32.
                let v = self.digit(i) * b.digit(j) + d[i + j] as u64 + carry;
                d[i + j] = v as u32;
                carry = v >> 32;
            }
            d[i + b.0.len()] = carry as u32;
        }
        Self::from_digits(d)
    }

    // Replace the magnitude by its quotient. At each limb the incoming
    // remainder is below d, so cur < d * 2^32 and the quotient fits in
    // the just-read slot. The divisor is a nonzero magnitude limb.
    fn divide_limb(&mut self, divisor: u32) -> u32 {
        let d = u64::from(divisor);
        let mut rem = 0u64;
        let mut i = self.0.len();
        while i > 0 {
            i -= 1;
            let cur = (rem << 32) + u64::from(self.0[i]);
            self.0[i] = (cur / d) as u32;
            rem = cur % d;
        }
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
        rem as u32
    }

    pub fn decimal(&self) -> String {
        if self.0.is_empty() {
            return String::from("0");
        }
        let mut n = self.clone();
        let mut reversed = Vec::new();
        while !n.0.is_empty() {
            let rem = n.divide_limb(10);
            reversed.push((b'0' + rem as u8) as char);
        }
        let mut result = String::new();
        while let Some(c) = reversed.pop() {
            result.push(c);
        }
        result
    }
}

impl Nat {
    // Append one bit at the low end of a canonical magnitude.
    fn push_bit(&mut self, mut carry: u32) {
        for digit in &mut self.0 {
            let hi = *digit >> 31;
            *digit = (*digit << 1) | carry;
            carry = hi;
        }
        if carry != 0 {
            self.0.push(carry);
        }
    }

    // The processed prefix is root² + rem with rem ≤ 2*root.
    // Bringing down two bits makes 2*root the next lower bound.
    // Raising it by one costs exactly 4*root + 1 of the new residual.
    pub fn sqrt_rem(&self) -> (Self, Self) {
        let mut root = Self::zero();
        let mut rem = Self::zero();
        let mut trial = Self::zero();
        for &limb in self.0.iter().rev() {
            for pair in (0..u32::BITS / 2).rev() {
                rem.push_bit((limb >> (2 * pair + 1)) & 1);
                rem.push_bit((limb >> (2 * pair)) & 1);
                trial.0.clone_from(&root.0);
                trial.push_bit(0);
                trial.push_bit(1);
                let next = !rem.smaller(&trial);
                if next {
                    rem = rem.gap(&trial);
                }
                root.push_bit(u32::from(next));
            }
        }
        (root, rem)
    }

    pub fn divide(mut self, d: &Self) -> (Self, Self) {
        assert!(!d.0.is_empty());
        if let [limb] = d.0[..] {
            let rem = self.divide_limb(limb);
            return (self, Self::word(rem));
        }
        // Process each input limb from its high bit down. Once consumed,
        // the limb can hold its quotient without a separate bit count.
        let mut r = Self::zero();
        for limb in self.0.iter_mut().rev() {
            let mut q = 0u32;
            for bit in (0..u32::BITS).rev() {
                r.push_bit((*limb >> bit) & 1);
                q <<= 1;
                if !r.smaller(d) {
                    r = r.gap(d);
                    q |= 1;
                }
            }
            *limb = q;
        }
        (Self::from_digits(self.0), r)
    }
}

#[test]
fn decimal_preserves_minimal_limbs() {
    // Vary the starting offset independently of each carry boundary.
    for value in [
        Nat::zero(),
        Nat::word(1),
        Nat::word(u32::MAX),
        Nat::from_digits(vec![0, 1]),
        Nat::from_digits(vec![u32::MAX; 8]),
        Nat::from_digits(vec![0, 0, u32::MAX, 0, 0, 0, 0, 0, 1]),
    ] {
        let digits = value.decimal();
        for zeros in 0..=10 {
            let padded = format!("{}{digits}", "0".repeat(zeros));
            assert!(Nat::parse(&padded).same(&value));
        }
    }
}
