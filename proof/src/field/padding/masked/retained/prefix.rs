//! Disclosed arithmetic audit of CombinedCheck with the prefix bit rule.
//! Plain and masked packets share the same quartic loop. Both controls
//! disclose their inputs and leave the native proof and transcript alone.
use super::{
    super::{horner, terminal::evaluate},
    pin, Element as E, Field, ZERO,
};
use crate::RetainedOpening;
use blake3::{Hash, Hasher};

pub(super) mod parity;
pub(super) mod rounds;

pub(super) struct Check<'a> {
    f: &'a Field,
    h: Hasher,
    bits: usize,
    coins: usize,
    weights: Vec<E>,
    target: E,
    r: Vec<E>,
    scale: E,
}

fn schedule(f: &Field, integer: [u8; 32], table: Hash, point: E, reply: [E; 3]) -> (Hasher, E, E) {
    let mut h = Hasher::new();
    h.update(b"No/audit/prefix-bit-coins/v1");
    h.update(&integer);
    h.update(table.as_bytes());
    h.update(&f.bytes(point));
    for x in reply {
        h.update(&f.bytes(x));
    }
    let mut draw = || f.challenge(h.update(&[0]));
    let a = draw();
    let b = draw();
    (h, a, b)
}

impl<'a> Check<'a> {
    // Public inputs only. The plan, widths, h and slot order are bound
    // by the retained frame header, and table fixes the outside query.
    pub(super) fn new(
        f: &'a Field,
        integer: [u8; 32],
        table: Hash,
        point: E,
        opening: &RetainedOpening<'_>,
        reserve: &[E],
        reply: [E; 3],
    ) -> Self {
        let (mut h, a, b) = schedule(f, integer, table, point, reply);
        let mut draw = || f.challenge(h.update(&[0]));
        let mix = |[x, y, z]: [E; 3]| f.add(x, f.add(f.mul(a, y), f.mul(b, z)));
        let lanes = opening
            .requests()
            .filter(|(_, range, _)| !range.is_empty())
            .count();
        let coins = lanes + 6 * reserve.len();
        let mut weights = Vec::new();
        for triple in opening.byte_weights() {
            let mut c = mix(triple);
            for _ in 0..8 {
                weights.push(c);
                c = f.add(c, c);
            }
        }
        let bits = weights.len();
        // Keep the physical X/Y/Z coin bytes in place. After selection
        // each projected word includes the factors 256^j, leaving one
        // weight per coin. Odd lanes still have zero weight.
        for column in [f.one, a, b] {
            weights.extend(reserve.iter().map(|&w| f.mul(w, column)));
        }
        weights.resize((bits + coins).next_power_of_two(), ZERO);
        let r = (0..weights.len().ilog2()).map(|_| draw()).collect();
        let scale = draw();
        Self {
            f,
            h,
            bits,
            coins,
            weights,
            target: mix(reply),
            r,
            scale,
        }
    }

    fn cells(&self, body: &[u8]) -> Result<Vec<E>, String> {
        if body.len() != self.bits / 8 + 64 * self.coins {
            return Err("wrong retained frame length".into());
        }
        let (payload, tail) = body.split_at(self.bits / 8);
        let mut v = Vec::with_capacity(self.weights.len());
        for &x in payload {
            for i in 0..8 {
                v.push(if x >> i & 1 == 1 { self.f.one } else { ZERO });
            }
        }
        v.extend(tail.chunks_exact(64).map(|coin| self.f.project_bytes(coin)));
        v.resize(self.weights.len(), ZERO);
        Ok(v)
    }

    // Low address first. Only pairs entirely beyond the public
    // selector can skip the quartic term, even after partial folds.
    fn prove(self, v: Vec<E>) -> Vec<u8> {
        self.emit(v, None)
    }

    fn emit(self, mut v: Vec<E>, masks: Option<&[[E; 4]]>) -> Vec<u8> {
        if let Some(m) = masks {
            assert_eq!(m.len(), self.r.len());
        }
        let mut carry = ZERO;
        let mut index = 0;
        let (f, mut h, mut w) = (self.f, self.h, self.weights);
        assert_eq!(w.len(), v.len());
        let mut s = vec![f.one; self.bits];
        let mut e = vec![self.scale];
        for x in self.r {
            let n = e.len();
            for i in 0..n {
                let right = f.mul(x, e[i]);
                e[i] = f.sub(e[i], right);
                e.push(right);
            }
        }
        let mut proof = Vec::new();
        while v.len() > 1 {
            let mut c = [ZERO; 4];
            if s.len() % 2 == 1 {
                s.push(ZERO);
            }
            for i in (0..v.len()).step_by(2) {
                let x = v[i];
                let dx = f.sub(v[i + 1], x);
                c[0] = f.add(c[0], f.mul(x, w[i]));
                c[1] = f.add(c[1], f.mul(dx, f.sub(w[i + 1], w[i])));
                if i >= s.len() {
                    continue;
                }
                // Product of quadratics M(M-1) and S·(lambda eq).
                let ds = f.sub(s[i + 1], s[i]);
                let de = f.sub(e[i + 1], e[i]);
                let p = [
                    f.mul(x, f.sub(x, f.one)),
                    f.mul(dx, f.sub(f.add(x, x), f.one)),
                    f.mul(dx, dx),
                ];
                let q = [
                    f.mul(s[i], e[i]),
                    f.add(f.mul(ds, e[i]), f.mul(s[i], de)),
                    f.mul(ds, de),
                ];
                for (j, k) in [0, 2, 3, 4usize].into_iter().enumerate() {
                    for t in k.saturating_sub(2)..=k.min(2) {
                        c[j] = f.add(c[j], f.mul(p[t], q[k - t]));
                    }
                }
            }
            // Sum over the still-free coordinates before drawing z.
            let mask = masks.map(|tape| tape[index]);
            if let Some(m) = mask {
                c = rounds::send(f, c, carry, m, v.len() / 2);
            }
            for x in c {
                let bytes = f.bytes(x);
                h.update(&bytes);
                proof.extend(bytes);
            }
            let z = f.challenge(&h);
            if let Some(m) = mask {
                carry = f.add(carry, rounds::centered(f, m, z));
            }
            index += 1;
            for col in [&mut v, &mut w, &mut e, &mut s] {
                for i in 0..col.len() / 2 {
                    let left = col[2 * i];
                    col[i] = f.add(left, f.mul(z, f.sub(col[2 * i + 1], left)));
                }
                col.truncate(col.len() / 2);
            }
        }
        proof.extend(f.bytes(v[0]));
        if masks.is_some() {
            proof.extend(f.bytes(carry));
        }
        proof
    }

    // No frame or assignment here. The caller must authenticate the
    // one private matrix evaluation for this exact pin and path.
    fn replay<T>(
        self,
        proof: &[u8],
        token: Option<&T>,
        check: impl FnOnce(&T, &[E], E) -> bool,
    ) -> Result<(), String> {
        self.finish(proof, token, check, |_| Ok(ZERO))
    }

    fn finish<T>(
        self,
        mut proof: &[u8],
        token: Option<&T>,
        check: impl FnOnce(&T, &[E], E) -> bool,
        correction: impl FnOnce(&[E]) -> Result<E, String>,
    ) -> Result<(), String> {
        let (f, mut h) = (self.f, self.h);
        let (mut target, mut scale) = (self.target, self.scale);
        let token = token.ok_or("missing terminal opening")?;
        if proof.len() != 32 * (4 * self.r.len() + 1) {
            return Err("wrong bit proof length".into());
        }
        let mut path = Vec::new();
        let mut support = ZERO;
        for (i, x) in self.r.into_iter().enumerate() {
            let round = &proof[..128];
            let mut c = [ZERO; 5];
            c[1] = target;
            for k in [0, 2, 3, 4] {
                c[k] = f.read_cell(&mut proof)?;
                c[1] = f.sub(c[1], c[k]);
            }
            // c(0)+c(1)=target fixes the omitted linear term.
            c[1] = f.sub(c[1], c[0]);
            let z = f.challenge(h.update(round));
            path.push(z);
            target = horner(f, &c, z);
            let left = f.sub(f.one, z);
            scale = f.mul(scale, f.add(f.mul(left, f.sub(f.one, x)), f.mul(z, x)));
            // MLE of address < bits, extending by one high bit.
            support = if (self.bits >> i) & 1 == 0 {
                f.mul(left, support)
            } else {
                f.add(left, f.mul(z, support))
            };
        }
        let y = f.read_cell(&mut proof)?;
        if !check(token, &path, y) {
            return Err("terminal opening rejected".into());
        }
        let gate = f.mul(support, f.mul(y, f.sub(y, f.one)));
        if f.sub(target, correction(&path)?)
            != f.add(
                f.mul(evaluate(f, self.weights, &path), y),
                f.mul(scale, gate),
            )
        {
            return Err("wrong bit terminal equation".into());
        }
        Ok(())
    }
}

// Derive the grouped address basis high bit first. For coin i the
// coefficient on physical byte j is beta[bits + i] times 256^j.
fn disclosed(f: &Field, bits: usize, body: &[u8], path: &[E]) -> E {
    let mut beta = vec![f.one];
    for &z in path.iter().rev() {
        let n = beta.len();
        beta.resize(2 * n, ZERO);
        for i in (0..n).rev() {
            let w = beta[i];
            let right = f.mul(w, z);
            beta[2 * i] = f.sub(w, right);
            beta[2 * i + 1] = right;
        }
    }
    let mut sum = ZERO;
    let (payload, tail) = body.split_at(bits / 8);
    assert_eq!(tail.len() % 64, 0);
    for (i, &b) in payload.iter().enumerate() {
        for j in 0..8 {
            if (b >> j) & 1 == 1 {
                sum = f.add(sum, beta[8 * i + j]);
            }
        }
    }
    let radix = f.encode(256);
    for (i, coin) in tail.chunks_exact(64).enumerate() {
        let mut weight = beta[bits + i];
        for &b in coin {
            sum = f.add(sum, f.mul(weight, f.encode(b.into())));
            weight = f.mul(weight, radix);
        }
    }
    sum
}

pub(super) fn audit<'a>(
    start: impl Fn() -> Check<'a>,
    context: &[u8],
    integer: [u8; 32],
    body: &[u8],
) -> Result<Vec<u8>, String> {
    let prover = start();
    let v = prover.cells(body)?;
    let proof = prover.prove(v);
    // Only this disclosed oracle reads the physical bytes at replay.
    let verifier = start();
    let (f, bits) = (verifier.f, verifier.bits);
    verifier.replay(&proof, Some(&body), |bytes, path, y| {
        pin(context, bytes) == integer && disclosed(f, bits, bytes, path) == y
    })?;
    Ok(proof)
}

// Pin a test matrix of unrestricted scalars directly before selecting q.
// Both spellings have dot product 2. The second must fail solely on
// membership, even with a correct terminal and the same public reply.
#[test]
fn bit_equation_and_framing() -> Result<(), String> {
    use crate::{Plan, RetainedWidths};
    let plan = Plan::parse("NO-NAT-1 16\nv\nk 2\nle 0 1\neq 0 1\n")?;
    let layout = plan.retained(RetainedWidths::Derived)?;
    for x in [[0, 1], [2, 0]] {
        let mut raw = [0u8; 16];
        raw[..2].copy_from_slice(&x);
        raw[8] = 17; // first unrestricted suffix cell
        let tag = b"disclosed scalar control";
        let integer = pin(tag, &raw);
        let f = &Field::select(&integer)?;
        let opening = layout.opening(f, &[f.one])?;
        let reply = opening.replies(&[2])?;
        let table = blake3::hash(tag);
        let start = |answers| Check::new(f, integer, table, f.one, &opening, &[ZERO], answers);
        let cells = || raw.iter().map(|&u| f.encode(u.into())).collect::<Vec<_>>();
        let check = |token: &[u8; 32], path: &[E], y: E| {
            pin(tag, &raw) == *token && evaluate(f, cells(), path) == y
        };
        rounds::controls(
            f,
            table,
            |bound| Check::new(f, integer, bound, f.one, &opening, &[ZERO], reply),
            &integer,
            cells(),
            check,
            x[0] == 2,
        )?;
        let prover = start(reply);
        let dot = cells()
            .into_iter()
            .zip(&prover.weights)
            .fold(ZERO, |a, (x, &w)| f.add(a, f.mul(x, w)));
        assert_eq!(dot, prover.target);
        assert_eq!(dot, f.encode(2));
        let mut proof = prover.prove(cells());
        let replay = |p: &[u8]| start(reply).replay(p, Some(&integer), check);
        if x[0] == 2 {
            assert_eq!(replay(&proof).unwrap_err(), "wrong bit terminal equation");
            continue;
        }
        replay(&proof)?;
        assert!(start(reply).replay(&proof, None, check).is_err());
        assert!(start([ZERO; 3])
            .replay(&proof, Some(&integer), check)
            .is_err());
        assert!(replay(&proof[1..]).is_err());
        proof.push(0);
        assert!(replay(&proof).is_err());
        proof.pop();
        proof[96] ^= 1;
        assert!(replay(&proof).is_err());
        proof[96] ^= 1;
        let end = proof.len() - 32;
        proof[end] ^= 1;
        assert!(replay(&proof).is_err());
        proof[..32].fill(255);
        assert_eq!(replay(&proof).unwrap_err(), "noncanonical field cell");
    }
    Ok(())
}

// X/Y/Z reserves, one retained lane and three reserve lanes. Isolate
// each coin in turn, including both sides of the 256-bit boundary.
#[test]
fn projected_addresses() -> Result<(), String> {
    use crate::{Plan, RetainedWidths};
    let plan = Plan::parse("NO-NAT-1 16\nv\nk 2\nle 0 1\neq 0 1\n")?;
    let layout = plan.retained(RetainedWidths::Derived)?;
    let mut body = vec![0; 1 + 7 * 64];
    for i in 0..7 {
        for j in [0, 31, 32, 63] {
            let index = 1 + 64 * i + j;
            body[index] = if j == 0 { 1 } else { 128 };
            let integer = pin(b"coin addressing", &body);
            let f = &Field::select(&integer)?;
            let opening = layout.opening(f, &[f.one])?;
            let q = Check::new(
                f,
                integer,
                blake3::hash(&body),
                f.one,
                &opening,
                &[f.one],
                [ZERO; 3],
            );
            assert_eq!((q.bits, q.coins, q.r.len()), (8, 7, 4));
            assert!(q.cells(&body[1..]).is_err());
            let v = q.cells(&body)?;
            let value = f.mul(
                f.encode(body[index].into()),
                f.pow(f.encode(256), j as u128),
            );
            assert_eq!(v[8 + i], value);
            assert_eq!(evaluate(f, v, &q.r), disclosed(f, 8, &body, &q.r));
            body[index] = 0;
        }
    }
    Ok(())
}
