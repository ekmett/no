//! Prototype of the succinct integer link in BRIDGE.md. The message bytes
//! are committed over a fixed field before the late prime exists. Late
//! requests are answered with exact integers proved in that fixed field.
//! Nothing here is masked, so the proof reveals information about m.
use super::{merkle::Tree, mont, Element, Field, ZERO};
use blake3::{Hash, Hasher};
use std::collections::{BTreeMap, BTreeSet};

const SEED: &[u8] = b"No/bridge/fixed-field/v1";
const BITS: usize = 8;
const DRAWS: usize = 192;
// Bit columns, the running sum at x and at ωx, and the quotient.
const DEEP: usize = BITS + 3;
const LIMIT: usize = 1 << 40;

/// The fixed field. Its modulus depends on a constant only.
pub(crate) struct Bridge {
    p: Field,
}

/// A commitment to the message, made before the late prime is drawn.
pub(crate) struct Committed<'a> {
    message: Vec<u8>,
    n: usize,
    bits: Tree<'a, BITS>,
}

impl Committed<'_> {
    pub(crate) fn root(&self) -> Hash {
        self.bits.root()
    }
}

// Split a canonical late coefficient below 2^254 into two halves below
// 2^127. Both are integers, so the same halves serve any modulus.
fn halves(c: [u64; 4]) -> [[u64; 4]; 2] {
    debug_assert!(c[3] >> 62 == 0);
    let lo = [c[0], c[1] & (u64::MAX >> 1), 0, 0];
    let hi = [(c[1] >> 63) | (c[2] << 1), (c[2] >> 63) | (c[3] << 1), 0, 0];
    [lo, hi]
}

// acc += x * m exactly. The sums stay below 2^(135 + 40).
fn mac(acc: &mut [u64; 4], x: [u64; 4], m: u8) {
    let mut carry = 0u128;
    for i in 0..4 {
        let v = u128::from(acc[i]) + u128::from(x[i]) * u128::from(m) + carry;
        acc[i] = v as u64;
        carry = v >> 64;
    }
    debug_assert_eq!(carry, 0);
}

fn hash_requests(q: &Field, requests: &[Vec<Element>]) -> Hash {
    let mut h = Hasher::new();
    h.update(b"No/bridge/requests/v1");
    h.update(&(requests.len() as u64).to_le_bytes());
    for r in requests {
        h.update(&(r.len() as u64).to_le_bytes());
        for &c in r {
            h.update(&q.bytes(c));
        }
    }
    h.finalize()
}

fn queries(h: &Hasher, size: usize) -> BTreeSet<usize> {
    let mut stream = h.finalize_xof();
    (0..DRAWS)
        .map(|_| {
            let mut b = [0; 4];
            stream.fill(&mut b);
            u32::from_le_bytes(b) as usize & (size / 2 - 1)
        })
        .collect()
}

fn paired(indices: &BTreeSet<usize>, len: usize) -> BTreeSet<usize> {
    indices
        .iter()
        .flat_map(|i| [i % (len / 2), i % (len / 2) + len / 2])
        .collect()
}

struct Point {
    zeta: Element,
    values: [Element; DEEP],
}

impl Bridge {
    pub(crate) fn new() -> Result<Self, String> {
        Ok(Self {
            p: Field::select(blake3::hash(SEED).as_bytes())?,
        })
    }

    fn size(len: usize) -> Result<usize, String> {
        if len == 0 || len > LIMIT {
            return Err("unsupported bridged message length".into());
        }
        Ok(len.next_power_of_two().max(2))
    }

    // Evaluate the interpolant of H values on the coset s<G> of size 4n.
    fn extend(&self, values: &[Element]) -> Vec<Element> {
        let p = &self.p;
        let n = values.len();
        let mut c = values.to_vec();
        p.fft(&mut c, true);
        c.resize(4 * n, ZERO);
        self.shifted(&mut c, p.coset_shift(4 * n));
        p.fft(&mut c, false);
        c
    }

    fn shifted(&self, c: &mut [Element], s: Element) {
        let mut power = self.p.one;
        for x in c {
            *x = self.p.mul(*x, power);
            power = self.p.mul(power, s);
        }
    }

    fn coefficients(&self, values: &[Element]) -> Vec<Element> {
        let mut c = values.to_vec();
        self.p.fft(&mut c, true);
        c
    }

    fn coset_coefficients(&self, evals: &[Element]) -> Vec<Element> {
        let mut c = evals.to_vec();
        self.p.fft(&mut c, true);
        let s = self.p.coset_shift(evals.len());
        self.shifted(&mut c, self.p.inverse(s));
        c
    }

    fn horner(&self, c: &[Element], x: Element) -> Element {
        c.iter()
            .rev()
            .fold(ZERO, |acc, &v| self.p.add(self.p.mul(acc, x), v))
    }

    fn element(&self, limbs: [u64; 4]) -> Element {
        Element(mont(limbs, self.p.r2, self.p.q))
    }

    fn draw(&self, h: &mut Hasher) -> Element {
        let x = self.p.challenge(h);
        h.update(&self.p.bytes(x));
        x
    }

    /// Commit the message bytes as eight bit columns. Draw the late prime
    /// from the returned root, after this call.
    pub(crate) fn commit(&self, message: &[u8]) -> Result<Committed<'_>, String> {
        let n = Self::size(message.len())?;
        let columns = std::array::from_fn(|j| {
            let mut col = vec![ZERO; n];
            for (x, &m) in col.iter_mut().zip(message) {
                *x = self.p.encode(u128::from((m >> j) & 1));
            }
            self.extend(&col)
        });
        Ok(Committed {
            message: message.to_vec(),
            n,
            bits: self.p.tree(columns),
        })
    }

    fn start(&self, root: Hash, len: usize, q: &Field, requests: &[Vec<Element>]) -> Hasher {
        let mut h = Hasher::new();
        h.update(b"No/bridge/transcript/v1");
        h.update(self.p.modulus().as_bytes());
        h.update(root.as_bytes());
        h.update(&(len as u64).to_le_bytes());
        h.update(q.modulus().as_bytes());
        h.update(hash_requests(q, requests).as_bytes());
        h
    }

    // Requests as 2K integer half vectors encoded in the fixed field.
    fn split(&self, q: &Field, requests: &[Vec<Element>]) -> Vec<[Vec<[u64; 4]>; 2]> {
        requests
            .iter()
            .map(|r| {
                let parts: Vec<_> = r.iter().map(|&c| halves(q.canonical(c))).collect();
                [
                    parts.iter().map(|h| h[0]).collect(),
                    parts.iter().map(|h| h[1]).collect(),
                ]
            })
            .collect()
    }

    // The public column g = Σ γ_j half_j and its claimed sum.
    fn batch(
        &self,
        h: &mut Hasher,
        split: &[[Vec<[u64; 4]>; 2]],
        answers: &[Element],
        n: usize,
    ) -> (Vec<Element>, Element) {
        let p = &self.p;
        let mut g = vec![ZERO; n];
        let mut total = ZERO;
        for (pair, ys) in split.iter().zip(answers.chunks_exact(2)) {
            for (half, &y) in pair.iter().zip(ys) {
                let gamma = self.draw(h);
                total = p.add(total, p.mul(gamma, y));
                for (x, &c) in g.iter_mut().zip(half) {
                    *x = p.add(*x, p.mul(gamma, self.element(c)));
                }
            }
        }
        (g, total)
    }

    fn late_answers(&self, q: &Field, answers: &[Element]) -> Vec<Element> {
        let shift = q.blocks(std::iter::once([0, 1 << 63, 0, 0]));
        answers
            .chunks_exact(2)
            .map(|ys| {
                let [lo, hi] =
                    [ys[0], ys[1]].map(|y| q.blocks(std::iter::once(self.p.canonical(y))));
                q.add(lo, q.mul(shift, hi))
            })
            .collect()
    }

    // The constraint quotient at one point, given column values there.
    fn constraint(
        &self,
        v: &[Element; DEEP],
        g: Element,
        total: Element,
        n: usize,
        alpha: Element,
    ) -> Element {
        let p = &self.p;
        let mut m = ZERO;
        for j in (0..BITS).rev() {
            m = p.add(p.add(m, m), v[j]);
        }
        let step = p.mul(total, p.inverse_size(n));
        let mut sum = p.add(p.sub(p.sub(v[BITS + 1], v[BITS]), p.mul(m, g)), step);
        let mut weight = alpha;
        for &b in &v[..BITS] {
            sum = p.add(sum, p.mul(weight, p.sub(p.mul(b, b), b)));
            weight = p.mul(weight, alpha);
        }
        sum
    }

    // g at a point outside H by the barycentric formula.
    fn interpolate(&self, g: &[Element], n: usize, z: Element) -> Result<Element, String> {
        let p = &self.p;
        let omega = p.generator(n);
        let mut w = p.one;
        let mut denominators = Vec::with_capacity(g.len());
        let mut powers = Vec::with_capacity(g.len());
        for _ in g {
            denominators.push(p.sub(z, w));
            powers.push(w);
            w = p.mul(w, omega);
        }
        p.invert_all(&mut denominators)?;
        let mut sum = ZERO;
        for ((&gi, &wi), &d) in g.iter().zip(&powers).zip(&denominators) {
            sum = p.add(sum, p.mul(gi, p.mul(wi, d)));
        }
        let vanishing = p.sub(p.pow(z, n as u128), p.one);
        Ok(p.mul(sum, p.mul(vanishing, p.inverse_size(n))))
    }

    // The DEEP combination at one extension point x.
    fn combine(
        &self,
        row: &[Element; DEEP],
        at: &Point,
        x: Element,
        omega: Element,
        delta: Element,
    ) -> Result<Element, String> {
        let p = &self.p;
        let mut d = [p.sub(x, at.zeta), p.sub(x, p.mul(at.zeta, omega))];
        p.invert_all(&mut d)?;
        let mut sum = ZERO;
        let mut weight = p.one;
        for (j, (&r, &v)) in row.iter().zip(&at.values).enumerate() {
            let denominator = if j == BITS + 1 { d[1] } else { d[0] };
            sum = p.add(sum, p.mul(weight, p.mul(p.sub(r, v), denominator)));
            weight = p.mul(weight, delta);
        }
        Ok(sum)
    }

    /// Answer each late request with ⟨c, m⟩ mod q and prove the exact integers.
    pub(crate) fn prove(
        &self,
        committed: Committed<'_>,
        q: &Field,
        requests: &[Vec<Element>],
    ) -> Result<(Vec<Element>, Vec<u8>), String> {
        let p = &self.p;
        let Committed { message, n, bits } = committed;
        if requests.iter().any(|r| r.len() != message.len()) {
            return Err("request length differs from the message".into());
        }
        let big = 4 * n;
        let mut h = self.start(bits.root(), message.len(), q, requests);
        let split = self.split(q, requests);
        let mut proof = Vec::new();
        let mut answers = Vec::new();
        for pair in &split {
            for half in pair {
                let mut y = [0; 4];
                for (&c, &m) in half.iter().zip(&message) {
                    mac(&mut y, c, m);
                }
                let y = self.element(y);
                proof.extend(p.bytes(y));
                h.update(&p.bytes(y));
                answers.push(y);
            }
        }
        let (g, total) = self.batch(&mut h, &split, &answers, n);
        let step = p.mul(total, p.inverse_size(n));
        let mut acc = vec![ZERO; n];
        let mut a = ZERO;
        for i in 0..n {
            acc[i] = a;
            let m = message.get(i).map_or(ZERO, |&m| p.encode(u128::from(m)));
            a = p.sub(p.add(a, p.mul(m, g[i])), step);
        }
        if a != ZERO {
            return Err("bridged answers disagree with the message".into());
        }
        let acc_coefficients = self.coefficients(&acc);
        let acc_tree = p.tree([self.extend(&acc)]);
        proof.extend(acc_tree.root().as_bytes());
        h.update(acc_tree.root().as_bytes());
        let alpha = self.draw(&mut h);
        let g_ext = self.extend(&g);
        let shift = p.coset_shift(big);
        let generator = p.generator(big);
        // x^n takes four values on the coset since G^n has order four.
        let mut vanishing: Vec<_> = (0..4)
            .map(|k| {
                p.sub(
                    p.mul(p.pow(shift, n as u128), p.pow(p.generator(4), k)),
                    p.one,
                )
            })
            .collect();
        p.invert_all(&mut vanishing)?;
        let acc_ext = acc_tree.evals();
        let quotient: Vec<_> = (0..big)
            .map(|k| {
                let mut v = [ZERO; DEEP];
                v[..BITS].copy_from_slice(&bits.row(k));
                v[BITS] = acc_ext[k];
                v[BITS + 1] = acc_ext[(k + 4) % big];
                p.mul(
                    self.constraint(&v, g_ext[k], total, n, alpha),
                    vanishing[k % 4],
                )
            })
            .collect();
        let quotient_coefficients = self.coset_coefficients(&quotient);
        if quotient_coefficients[n..].iter().any(|&c| c != ZERO) {
            return Err("constraint quotient exceeds its degree".into());
        }
        let quotient_tree = p.tree([quotient]);
        proof.extend(quotient_tree.root().as_bytes());
        h.update(quotient_tree.root().as_bytes());
        let zeta = self.draw(&mut h);
        let omega = p.generator(n);
        let mut values = [ZERO; DEEP];
        let bit_coefficients: Vec<_> = (0..BITS)
            .map(|j| {
                let col: Vec<_> = (0..n)
                    .map(|i| p.encode(u128::from(message.get(i).map_or(0, |&m| (m >> j) & 1))))
                    .collect();
                self.coefficients(&col)
            })
            .collect();
        for (v, c) in values.iter_mut().zip(&bit_coefficients) {
            *v = self.horner(c, zeta);
        }
        values[BITS] = self.horner(&acc_coefficients, zeta);
        values[BITS + 1] = self.horner(&acc_coefficients, p.mul(zeta, omega));
        values[BITS + 2] = self.horner(&quotient_coefficients, zeta);
        for &v in &values {
            proof.extend(p.bytes(v));
            h.update(&p.bytes(v));
        }
        let at = Point { zeta, values };
        let delta = self.draw(&mut h);
        let mut x = shift;
        let mut layer = Vec::with_capacity(big);
        for (k, (&a, &c)) in acc_ext.iter().zip(quotient_tree.evals()).enumerate() {
            let mut row = [ZERO; DEEP];
            row[..BITS].copy_from_slice(&bits.row(k));
            row[BITS] = a;
            row[BITS + 1] = a;
            row[BITS + 2] = c;
            layer.push(self.combine(&row, &at, x, omega, delta)?);
            x = p.mul(x, generator);
        }
        let mut inv_shift = p.inverse(shift);
        let mut trees = Vec::new();
        let terminal = loop {
            let beta = self.draw(&mut h);
            let next = p.fold_evals(&layer, beta, inv_shift);
            if next.len() == 4 {
                if next.iter().any(|&v| v != next[0]) {
                    return Err("nonconstant bridge terminal".into());
                }
                break next[0];
            }
            let tree = p.tree([next.clone()]);
            proof.extend(tree.root().as_bytes());
            h.update(tree.root().as_bytes());
            trees.push(tree);
            layer = next;
            inv_shift = p.mul(inv_shift, inv_shift);
        };
        proof.extend(p.bytes(terminal));
        h.update(&p.bytes(terminal));
        let picked = queries(&h, big);
        let first = paired(&picked, big);
        bits.open(first.clone(), &mut proof);
        acc_tree.open(first.clone(), &mut proof);
        quotient_tree.open(first, &mut proof);
        for tree in trees {
            let len = tree.evals().len();
            tree.open(paired(&picked, len), &mut proof);
        }
        Ok((self.late_answers(q, &answers), proof))
    }

    fn read_rows<const W: usize>(
        &self,
        input: &mut &[u8],
        len: usize,
        root: Hash,
        indices: &BTreeSet<usize>,
    ) -> Result<BTreeMap<usize, [Element; W]>, String> {
        let mut rows = BTreeMap::new();
        for &i in indices {
            let mut row = [ZERO; W];
            for x in &mut row {
                *x = self.p.read_cell(input)?;
            }
            rows.insert(i, row);
        }
        self.p.authenticate(len, root, &rows, input)?;
        Ok(rows)
    }

    /// Check a bridge proof against the root that fixed q. Returns the
    /// answers mod q without reading the message.
    pub(crate) fn verify(
        &self,
        root: Hash,
        len: usize,
        q: &Field,
        requests: &[Vec<Element>],
        mut input: &[u8],
    ) -> Result<Vec<Element>, String> {
        let p = &self.p;
        let n = Self::size(len)?;
        if requests.iter().any(|r| r.len() != len) {
            return Err("request length differs from the message".into());
        }
        let big = 4 * n;
        let mut h = self.start(root, len, q, requests);
        let split = self.split(q, requests);
        let mut answers = Vec::new();
        for _ in 0..2 * split.len() {
            let y = p.read_cell(&mut input)?;
            h.update(&p.bytes(y));
            answers.push(y);
        }
        let (g, total) = self.batch(&mut h, &split, &answers, len);
        let acc_root = Hash::from_bytes(super::merkle::take(&mut input)?);
        h.update(acc_root.as_bytes());
        let alpha = self.draw(&mut h);
        let quotient_root = Hash::from_bytes(super::merkle::take(&mut input)?);
        h.update(quotient_root.as_bytes());
        let zeta = self.draw(&mut h);
        if p.pow(zeta, big as u128) == p.one {
            return Err("degenerate bridge point".into());
        }
        let mut values = [ZERO; DEEP];
        for v in &mut values {
            *v = p.read_cell(&mut input)?;
            h.update(&p.bytes(*v));
        }
        let g_zeta = self.interpolate(&g, n, zeta)?;
        let vanishing = p.sub(p.pow(zeta, n as u128), p.one);
        if p.mul(values[BITS + 2], vanishing) != self.constraint(&values, g_zeta, total, n, alpha) {
            return Err("bridge constraint fails at the outside point".into());
        }
        let at = Point { zeta, values };
        let delta = self.draw(&mut h);
        let mut betas = Vec::new();
        let mut roots = Vec::new();
        let mut len_layer = big;
        loop {
            betas.push(self.draw(&mut h));
            len_layer /= 2;
            if len_layer == 4 {
                break;
            }
            let r = Hash::from_bytes(super::merkle::take(&mut input)?);
            h.update(r.as_bytes());
            roots.push(r);
        }
        let terminal = p.read_cell(&mut input)?;
        h.update(&p.bytes(terminal));
        let picked = queries(&h, big);
        let first = paired(&picked, big);
        let bit_rows = self.read_rows::<BITS>(&mut input, big, root, &first)?;
        let acc_rows = self.read_rows::<1>(&mut input, big, acc_root, &first)?;
        let quotient_rows = self.read_rows::<1>(&mut input, big, quotient_root, &first)?;
        let shift = p.coset_shift(big);
        let omega = p.generator(n);
        let generator = p.generator(big);
        let mut current = BTreeMap::new();
        for &k in &first {
            let mut row = [ZERO; DEEP];
            row[..BITS].copy_from_slice(&bit_rows[&k]);
            row[BITS] = acc_rows[&k][0];
            row[BITS + 1] = acc_rows[&k][0];
            row[BITS + 2] = quotient_rows[&k][0];
            let x = p.mul(shift, p.pow(generator, k as u128));
            current.insert(k, self.combine(&row, &at, x, omega, delta)?);
        }
        let half = p.inverse(p.encode(2));
        let mut layer_len = big;
        let mut layer_shift = shift;
        for (round, beta) in betas.iter().enumerate() {
            let g_layer = p.generator(layer_len);
            let next_len = layer_len / 2;
            let mut folded = BTreeMap::new();
            for &i0 in &picked {
                let i = i0 % next_len;
                let (a, b) = (current[&i], current[&(i + next_len)]);
                let x = p.mul(layer_shift, p.pow(g_layer, i as u128));
                let odd = p.mul(p.sub(a, b), p.inverse(p.add(x, x)));
                folded.insert(i, p.add(p.mul(half, p.add(a, b)), p.mul(*beta, odd)));
            }
            if next_len == 4 {
                if folded.values().any(|&v| v != terminal) {
                    return Err("bridge fold disagrees with the terminal".into());
                }
                break;
            }
            let rows = self.read_rows::<1>(
                &mut input,
                next_len,
                roots[round],
                &paired(&picked, next_len),
            )?;
            for (i, v) in folded {
                if rows[&i][0] != v {
                    return Err("bridge fold disagrees with the next layer".into());
                }
            }
            current = rows.into_iter().map(|(i, r)| (i, r[0])).collect();
            layer_len = next_len;
            layer_shift = p.mul(layer_shift, layer_shift);
        }
        if !input.is_empty() {
            return Err("trailing bridge proof bytes".into());
        }
        Ok(self.late_answers(q, &answers))
    }
}

#[cfg(test)]
pub(crate) fn check_case(
    q: &Field,
    message: &[u8],
    requests: &[[Element; 3]],
    expected: [Element; 3],
) -> Result<(), String> {
    let bridge = Bridge::new()?;
    let columns: Vec<Vec<Element>> = (0..3)
        .map(|j| requests.iter().map(|r| r[j]).collect())
        .collect();
    let committed = bridge.commit(message)?;
    let root = committed.root();
    let (answers, proof) = bridge.prove(committed, q, &columns)?;
    assert_eq!(answers, expected);
    assert_eq!(
        bridge.verify(root, message.len(), q, &columns, &proof)?,
        expected
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn requests(q: &Field, len: usize, seed: u64) -> Vec<Vec<Element>> {
        let mut h = blake3::Hasher::new();
        h.update(&seed.to_le_bytes());
        let mut draw = || {
            let c = q.challenge(&h);
            h.update(b"next");
            c
        };
        (0..3).map(|_| (0..len).map(|_| draw()).collect()).collect()
    }

    fn direct(q: &Field, message: &[u8], requests: &[Vec<Element>]) -> Vec<Element> {
        requests
            .iter()
            .map(|r| {
                r.iter().zip(message).fold(ZERO, |acc, (&c, &m)| {
                    q.add(acc, q.mul(c, q.encode(u128::from(m))))
                })
            })
            .collect()
    }

    // The bridge, message, root, late field, requests, proof and answers.
    type Setup = (
        Bridge,
        Vec<u8>,
        Hash,
        Field,
        Vec<Vec<Element>>,
        Vec<u8>,
        Vec<Element>,
    );

    fn setup(len: usize) -> Setup {
        let bridge = Bridge::new().unwrap();
        let message: Vec<u8> = (0..len).map(|i| (i * 37 + 11) as u8 ^ 0xa5).collect();
        let committed = bridge.commit(&message).unwrap();
        let root = committed.root();
        // The late prime follows the fixed-field root.
        let q = Field::select(root.as_bytes()).unwrap();
        let reqs = requests(&q, len, len as u64);
        let (answers, proof) = bridge.prove(committed, &q, &reqs).unwrap();
        (bridge, message, root, q, reqs, proof, answers)
    }

    #[test]
    fn honest_answers_verify_without_the_message() {
        for len in [1, 2, 3, 7, 64, 100, 257] {
            let (bridge, message, root, q, reqs, proof, answers) = setup(len);
            assert_eq!(answers, direct(&q, &message, &reqs));
            assert_eq!(
                bridge.verify(root, len, &q, &reqs, &proof).unwrap(),
                answers
            );
        }
    }

    #[test]
    fn every_tampered_proof_byte_is_rejected() {
        let (bridge, _, root, q, reqs, proof, _) = setup(33);
        for i in (0..proof.len()).step_by(7) {
            let mut bad = proof.clone();
            bad[i] ^= 1;
            assert!(
                bridge.verify(root, 33, &q, &reqs, &bad).is_err(),
                "byte {i}"
            );
        }
        assert!(bridge
            .verify(root, 33, &q, &reqs, &proof[..proof.len() - 1])
            .is_err());
    }

    #[test]
    fn other_requests_roots_and_lengths_are_rejected() {
        let (bridge, message, root, q, reqs, proof, _) = setup(40);
        let mut changed = reqs.clone();
        changed[1][5] = q.add(changed[1][5], q.one);
        assert!(bridge.verify(root, 40, &q, &changed, &proof).is_err());
        let other = bridge.commit(&message[1..]).unwrap().root();
        assert!(bridge.verify(other, 40, &q, &reqs, &proof).is_err());
        let short: Vec<Vec<Element>> = reqs.iter().map(|r| r[..39].to_vec()).collect();
        assert!(bridge.verify(root, 39, &q, &short, &proof).is_err());
    }

    // A prover that lies about one exact answer cannot complete the
    // running sum. One that adjusts the sum must break booleanity or
    // change the committed bits.
    #[test]
    fn prover_cannot_change_bytes_after_commitment() {
        let bridge = Bridge::new().unwrap();
        let message = vec![200u8; 16];
        let committed = bridge.commit(&message).unwrap();
        let q = Field::select(committed.root().as_bytes()).unwrap();
        let reqs = requests(&q, 16, 9);
        // Corrupt the committed message after the root was drawn.
        let Committed { n, bits, .. } = committed;
        let mut changed = message.clone();
        changed[3] = 201;
        let forged = Committed {
            message: changed,
            n,
            bits,
        };
        assert!(bridge.prove(forged, &q, &reqs).is_err());
    }

    #[test]
    fn halves_recombine() {
        let q = Field::select(&[3; 32]).unwrap();
        let c = q.canonical(q.sub(ZERO, q.one));
        let [lo, hi] = halves(c);
        assert!(lo[1] >> 63 == 0 && hi[1] >> 63 == 0 && lo[2..] == [0, 0] && hi[2..] == [0, 0]);
        let two = q.blocks(std::iter::once([0, 1 << 63, 0, 0]));
        let back = q.add(
            q.blocks(std::iter::once(lo)),
            q.mul(two, q.blocks(std::iter::once(hi))),
        );
        assert_eq!(back, q.sub(ZERO, q.one));
    }
}

// cargo test --release --lib bridge_cost -- --ignored --nocapture
#[test]
#[ignore = "measurement"]
fn bridge_cost() {
    let bridge = Bridge::new().unwrap();
    for bits in [10, 12, 14, 16] {
        let len = 1usize << bits;
        let message: Vec<u8> = (0..len).map(|i| (i * 131 + 7) as u8).collect();
        let start = std::time::Instant::now();
        let committed = bridge.commit(&message).unwrap();
        let commit = start.elapsed();
        let root = committed.root();
        let q = Field::select(root.as_bytes()).unwrap();
        let reqs: Vec<Vec<Element>> = (0..3u64)
            .map(|k| {
                (0..len as u64)
                    .map(|i| q.encode(u128::from(i * 0x9e37_79b9 + k) << 64))
                    .collect()
            })
            .collect();
        let start = std::time::Instant::now();
        let (answers, proof) = bridge.prove(committed, &q, &reqs).unwrap();
        let prove = start.elapsed();
        let start = std::time::Instant::now();
        assert_eq!(
            bridge.verify(root, len, &q, &reqs, &proof).unwrap(),
            answers
        );
        let verify = start.elapsed();
        println!(
            "bytes={len} commit_ms={:.1} prove_ms={:.1} verify_ms={:.1} proof_bytes={}",
            commit.as_secs_f64() * 1e3,
            prove.as_secs_f64() * 1e3,
            verify.as_secs_f64() * 1e3,
            proof.len()
        );
    }
}
