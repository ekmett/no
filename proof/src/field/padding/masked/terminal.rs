//! Disclosed test of PublicOpening, PublicCheck and MatrixCheck. The
//! local oracle reads every frame byte. This is neither authentication
//! nor a hiding protocol and never contributes bytes to a native proof.
use super::{Element, Field, ZERO};
use blake3::{Hash, Hasher};

struct Packet<T> {
    pairs: Vec<[Element; 2]>,
    terminal: Element,
    opening: Option<T>,
}

// Deterministic test schedule. Fix the public query and reply before
// either mixing draw. Each round first absorbs both transmitted scalars.
struct Query<'a> {
    f: &'a Field,
    weights: &'a [[Element; 3]],
    reply: [Element; 3],
    prefix: Hasher,
}

impl Query<'_> {
    fn start(&self) -> (Hasher, Element, Vec<Element>) {
        let f = self.f;
        let mut h = self.prefix.clone();
        let a = f.challenge(h.update(&[0]));
        let b = f.challenge(h.update(&[1]));
        let mix = |[x, y, z]: [Element; 3]| f.add(f.add(x, f.mul(a, y)), f.mul(b, z));
        let weights = self.weights.iter().flat_map(|&w| [mix(w), ZERO]).collect();
        (h, mix(self.reply), weights)
    }

    fn next(&self, h: &mut Hasher, [a, c]: [Element; 2]) -> Element {
        h.update(&self.f.bytes(a));
        h.update(&self.f.bytes(c));
        self.f.challenge(h)
    }

    fn prove<T>(&self, body: &[u8], opening: T) -> Packet<T> {
        let f = self.f;
        let (mut h, _, mut w) = self.start();
        // Read the even data words and the odd random lane in place.
        let mut v: Vec<_> = body.chunks_exact(64).map(|x| f.project_bytes(x)).collect();
        assert_eq!(v.len(), w.len());
        let mut pairs = Vec::new();
        while v.len() > 1 {
            // Constant and quadratic terms of the sum of products of
            // linear interpolants at adjacent addresses.
            let mut pair = [ZERO; 2];
            for (x, y) in v.chunks_exact(2).zip(w.chunks_exact(2)) {
                pair[0] = f.add(pair[0], f.mul(x[0], y[0]));
                pair[1] = f.add(pair[1], f.mul(f.sub(x[1], x[0]), f.sub(y[1], y[0])));
            }
            pairs.push(pair);
            let r = self.next(&mut h, pair);
            for column in [&mut v, &mut w] {
                for i in 0..column.len() / 2 {
                    let (l, h) = (column[2 * i], column[2 * i + 1]);
                    column[i] = f.add(l, f.mul(r, f.sub(h, l)));
                }
                column.truncate(column.len() / 2);
            }
        }
        Packet {
            pairs,
            terminal: v[0],
            opening: Some(opening),
        }
    }

    // No assignment, reserve cells or lane in this interface. The trusted
    // callback must check an opening at precisely the requested point.
    fn replay<T>(
        &self,
        packet: &Packet<T>,
        check: impl FnOnce(&T, &[Element], Element) -> bool,
    ) -> bool {
        let Some(token) = &packet.opening else {
            return false;
        };
        let f = self.f;
        let (mut h, mut target, w) = self.start();
        if w.len() < 8
            || !w.len().is_power_of_two()
            || packet.pairs.len() != w.len().ilog2() as usize
        {
            return false;
        }
        let mut path = Vec::new();
        for &[a, c] in &packet.pairs {
            let r = self.next(&mut h, [a, c]);
            if path.is_empty() && r == ZERO {
                return false;
            }
            // g(0)+g(1)=target forces the missing linear coefficient.
            let b = f.sub(f.sub(target, f.add(a, a)), c);
            target = f.add(a, f.mul(r, f.add(b, f.mul(c, r))));
            path.push(r);
        }
        if target != f.mul(evaluate(f, w, &path), packet.terminal) {
            return false;
        }
        // Six byte coordinates precede the lane bit. Unscale the
        // terminal itself, without transmitting another proposed value.
        let mut point = Vec::with_capacity(6 + path.len());
        let mut gain = f.one;
        let mut z = f.encode(256);
        for _ in 0..6 {
            let den = f.add(f.one, z);
            if den == ZERO {
                return false;
            }
            point.push(f.mul(z, f.inverse(den)));
            gain = f.mul(gain, den);
            z = f.mul(z, z);
        }
        point.extend(path);
        check(token, &point, f.mul(packet.terminal, f.inverse(gain)))
    }
}

// Independent of the prover's low-bit adjacent pairs. Interpolate
// between the lower and upper halves, starting with the high bit.
pub(super) fn evaluate(f: &Field, mut v: Vec<Element>, path: &[Element]) -> Element {
    assert_eq!(v.len(), 1 << path.len());
    for &r in path.iter().rev() {
        let mid = v.len() / 2;
        let left = f.sub(f.one, r);
        for i in 0..mid {
            v[i] = f.add(f.mul(left, v[i]), f.mul(r, v[mid + i]));
        }
        v.truncate(mid);
    }
    v[0]
}

// Direct MLE of the actual bytes, without projecting the 512-bit words.
// Work one byte column at a time to bound scratch space.
fn disclosed(f: &Field, body: &[u8], point: &[Element]) -> Element {
    let (low, high) = point.split_at(6);
    let digits: Vec<_> = (0..256).map(|i| f.encode(i)).collect();
    let values = (0..64)
        .map(|j| {
            let col = body
                .chunks_exact(64)
                .map(|row| digits[usize::from(row[j])])
                .collect();
            evaluate(f, col, high)
        })
        .collect();
    evaluate(f, values, low)
}

pub(super) fn audit(
    f: &Field,
    pin: [u8; 32],
    table: Hash,
    point: Element,
    body: &[u8],
    request: &[[Element; 3]],
    reply: [Element; 3],
) -> Result<(), String> {
    assert_eq!(body.len(), 128 * request.len());
    let mut prefix = Hasher::new();
    prefix.update(b"No/audit/interleaved/v1");
    prefix.update(&pin);
    prefix.update(table.as_bytes());
    prefix.update(&f.bytes(point));
    prefix.update(&(request.len() as u64).to_le_bytes());
    for &x in request.iter().flatten().chain(&reply) {
        prefix.update(&f.bytes(x));
    }
    let query = Query {
        f,
        weights: request,
        reply,
        prefix,
    };
    // The pin just names the local disclosed fixture. A real opening
    // would need to bind a valid frame before field selection.
    let check = |id: &[u8; 32], path: &[Element], y| id == &pin && disclosed(f, body, path) == y;
    let mut packet = query.prove(body, pin);
    if !query.replay(&packet, check) {
        return Err("disclosed matrix check failed".into());
    }
    assert!(!query.replay(&packet, |_, _, _| false));
    // Changing a disclosed odd lane leaves the public arithmetic
    // untouched. Test the byte oracle separately on the small cases.
    if request.len() <= 32 {
        let mut other = body.to_vec();
        other[64] ^= 1;
        assert!(!query.replay(&packet, |_, path, y| disclosed(f, &other, path) == y));
    }
    packet.opening = None;
    assert!(!query.replay(&packet, check));
    packet.opening = Some(pin);
    let terminal = packet.terminal;
    packet.terminal = f.add(terminal, f.one);
    assert!(!query.replay(&packet, check));
    packet.terminal = terminal;
    let last = packet.pairs.pop().unwrap();
    assert!(!query.replay(&packet, check));
    packet.pairs.push(last);
    packet.pairs.push(last);
    assert!(!query.replay(&packet, check));
    packet.pairs.pop();
    packet.pairs[0][1] = f.add(packet.pairs[0][1], f.one);
    assert!(!query.replay(&packet, check));
    Ok(())
}
