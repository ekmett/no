//! Full-data FRI consistency test. Every value is available locally.
//! There are no query openings or succinct verification in this audit.
use super::{canonical, mont, Element, Field, ZERO};

// NO-FRI-4 and NO-FRI-5 keep the original unbounded field sampler.
// Gold uses the Lean driver's fuel separately for every challenge.
#[derive(Clone, Copy)]
pub(super) enum Sampler {
    Legacy,
    #[cfg(any(test, feature = "experimental-gold"))]
    Gold,
}

impl Sampler {
    pub(super) fn draw(self, f: &Field, h: &blake3::Hasher) -> Result<Element, String> {
        let mut stream = h.finalize_xof();
        self.sample(f, || {
            let mut bytes = [0; 32];
            stream.fill(&mut bytes);
            bytes
        })
    }

    fn sample(self, f: &Field, next: impl FnMut() -> [u8; 32]) -> Result<Element, String> {
        let mut words = std::iter::repeat_with(next);
        let decode = |word| f.candidate(word);
        match self {
            Self::Legacy => words.find_map(decode),
            #[cfg(any(test, feature = "experimental-gold"))]
            Self::Gold => words.take(256).find_map(decode),
        }
        .ok_or_else(|| "native field challenge exhausted".into())
    }
}

impl Field {
    // NativeFri.draw reads the low 254 bits of each consecutive
    // little-endian word and rejects values at or above the modulus.
    pub(super) fn candidate(&self, mut bytes: [u8; 32]) -> Option<Element> {
        bytes[31] &= 0x3f;
        let limbs = std::array::from_fn(|i| {
            u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap())
        });
        (canonical(limbs, self.q) == limbs).then(|| Element(mont(limbs, self.r2, self.q)))
    }

    #[cfg(test)]
    pub(super) fn challenge(&self, h: &blake3::Hasher) -> Element {
        Sampler::Legacy.draw(self, h).unwrap()
    }

    // Given f(x), f(-x), evaluate even(x²)+beta*odd(x²).
    pub(super) fn fold_evals(
        &self,
        ys: &[Element],
        beta: Element,
        inv_shift: Element,
    ) -> Vec<Element> {
        let n = ys.len();
        let mut g = self.root;
        for _ in n.ilog2()..128 {
            g = self.mul(g, g);
        }
        let inv_g = self.pow(g, (n - 1) as u128);
        let half = self.inverse(self.encode(2));
        let mut k = self.mul(beta, inv_shift);
        // Earlier layers stay live until the terminal determines the
        // queries. Store only the half-domain outputs in each new layer.
        let mut next = Vec::with_capacity(n / 2);
        let (left, right) = ys.split_at(n / 2);
        for (&a, &b) in left.iter().zip(right) {
            let sum = self.add(a, b);
            let diff = self.sub(a, b);
            next.push(self.mul(half, self.add(sum, self.mul(k, diff))));
            k = self.mul(k, inv_g);
        }
        next
    }

    pub(super) fn audit_folds(
        &self,
        integer_root: [u8; 32],
        table: blake3::Hash,
        mut evals: Vec<Element>,
        mut coeff: Vec<Element>,
        shift: Element,
        mut bound: usize,
    ) -> Result<String, String> {
        let mut h = blake3::Hasher::new();
        h.update(b"No/fold-test/v1");
        h.update(&integer_root);
        for limb in self.q {
            h.update(&limb.to_le_bytes());
        }
        for limb in self.canonical(shift) {
            h.update(&limb.to_le_bytes());
        }
        h.update(&(bound as u64).to_le_bytes());
        h.update(table.as_bytes());
        let mut inv_shift = self.inverse(shift);
        let mut rounds = 0;
        loop {
            let root = self.row_root(std::slice::from_ref(&evals));
            h.update(&(evals.len() as u64).to_le_bytes());
            h.update(root.as_bytes());
            if bound == 1 {
                if !evals.iter().all(|&v| v == coeff[0]) {
                    return Err("nonconstant terminal fold".into());
                }
                return Ok(format!(
                    "folds={rounds} fold_digest={}",
                    h.finalize().to_hex()
                ));
            }
            let beta = Sampler::Legacy.draw(self, &h)?;
            for limb in self.canonical(beta) {
                h.update(&limb.to_le_bytes());
            }
            evals = self.fold_evals(&evals, beta, inv_shift);
            // Interpolation of a shifted coset returns c_j*shift^j.
            // The odd terms therefore carry one additional factor of shift.
            let factor = self.mul(beta, inv_shift);
            for i in 0..coeff.len() / 2 {
                coeff[i] = self.add(coeff[2 * i], self.mul(factor, coeff[2 * i + 1]));
            }
            coeff.truncate(coeff.len() / 2);
            bound = bound.div_ceil(2);
            if coeff[bound..].iter().any(|&v| v != ZERO) {
                return Err("fold exceeds degree bound".into());
            }
            let mut reference = coeff.clone();
            self.fft(&mut reference, false);
            if reference != evals {
                return Err("coset and coefficient folds disagree".into());
            }
            inv_shift = self.mul(inv_shift, inv_shift);
            rounds += 1;
        }
    }
}

#[test]
fn folds_follow_squared_cosets_and_reject_changed_values() {
    let f = Field::select(&[17; 32]).unwrap();
    let mut coeff = vec![ZERO; 32];
    for (i, v) in coeff[..9].iter_mut().enumerate() {
        *v = f.encode(3 + i as u128);
    }
    let mut evals = coeff.clone();
    f.fft(&mut evals, false);
    let root = f.row_root(std::slice::from_ref(&evals));
    let ok = f
        .audit_folds([42; 32], root, evals.clone(), coeff.clone(), f.encode(7), 9)
        .unwrap();
    assert!(ok.starts_with("folds=4 "));
    evals[3] = f.add(evals[3], f.one);
    assert!(f
        .audit_folds([42; 32], root, evals, coeff, f.encode(7), 9)
        .is_err());
}

#[test]
fn gold_fuel_applies_to_each_field_challenge() {
    let f = Field::select(&[73; 32]).unwrap();
    let mut rejected = [0; 32];
    for (slot, limb) in rejected.chunks_exact_mut(8).zip(f.q) {
        slot.copy_from_slice(&limb.to_le_bytes());
    }
    // q is the first rejected value. Masking the high two bits of
    // this next word must recover q-1, the largest canonical scalar.
    let mut accepted = f.bytes(f.sub(ZERO, f.one));
    accepted[31] |= 0xc0;
    let trial = |sampler: Sampler, rejects: usize| {
        let mut read = 0;
        let result = sampler.sample(&f, || {
            read += 1;
            if read <= rejects {
                rejected
            } else {
                accepted
            }
        });
        (read, result)
    };
    assert_eq!(trial(Sampler::Gold, 255), (256, Ok(f.sub(ZERO, f.one))));
    let (read, failure) = trial(Sampler::Gold, 256);
    assert_eq!(read, 256);
    assert_eq!(failure.unwrap_err(), "native field challenge exhausted");
    assert_eq!(trial(Sampler::Legacy, 256), (257, Ok(f.sub(ZERO, f.one))));
    assert_eq!(trial(Sampler::Gold, 0), (1, Ok(f.sub(ZERO, f.one))));
}
