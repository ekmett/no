//! GoldSample uses one early pin and the same three replies as MaskedMix.
//! Only the prover receives the retained payload followed by X/Y/Z coins.
use super::{Field, Hasher, Packet, Shape, ZERO};
use crate::field::gold::request::{request, Public as Request};
use crate::{Plan, Retained};

fn profile(
    source: &Plan,
    ring: &Plan,
    layout: &Retained<'_>,
    h: usize,
    pin: [u8; 32],
) -> Result<(Shape, usize), String> {
    let bytes = h
        .checked_mul(192)
        .and_then(|coins| coins.checked_add(layout.payload_bytes()))
        .filter(|&n| n <= 1 << 20)
        .ok_or("oversized Goldilocks payload")?;
    let digest = Hasher::new()
        .update(b"No/gold/late-profile/v1")
        .update(&source.digest())
        .update(&ring.digest())
        .update(&(bytes as u64).to_le_bytes())
        .finalize();
    Ok((
        Shape {
            integer: pin,
            active: layout.ring_rows().count(),
            reserved: h,
            profile: super::Profile::Agreement(digest),
        },
        bytes,
    ))
}

pub(in crate::field) fn prove(
    source: &Plan,
    h: usize,
    pin: [u8; 32],
    body: &[u8],
) -> Result<(Packet, Request), String> {
    let ring = source.compile_ring()?;
    let layout = ring.retained()?;
    let (shape, bytes) = profile(source, ring.plan(), &layout, h, pin)?;
    if body.len() != bytes {
        return Err("wrong Goldilocks payload length".into());
    }
    let (payload, coins) = body.split_at(layout.payload_bytes());
    let words = layout.reconstruct(payload)?;
    let width = layout.limbs();
    let f = &Field::select(&pin)?;
    let rows = layout.ring_rows().map(|i| {
        f.trace_row(ring.plan().gates[i], |id| {
            f.project_digits(&words[id * width..][..width])
        })
        .expect("ring row")
    });
    let reserve = (0..h).map(|i| {
        let mut row = [ZERO; 5];
        for (j, x) in row[..3].iter_mut().enumerate() {
            let start = 64 * (j * h + i);
            *x = f.project_bytes(&coins[start..start + 64]);
        }
        row
    });
    let (table, _) = f.trace_table(rows.chain(reserve), 0)?;
    let (packet, opening) = shape.produce(f, table)?;
    let query = request(f, &layout, h, opening.point, opening.claim)?;
    Ok((packet, query))
}

// The caller must reconstruct the pin from public inputs and the prior
// commitment, then verify the early proof against this exact request.
pub(in crate::field) fn verify(
    source: &Plan,
    h: usize,
    pin: [u8; 32],
    packet: &Packet,
) -> Result<Request, String> {
    let ring = source.compile_ring()?;
    let layout = ring.retained()?;
    let (shape, _) = profile(source, ring.plan(), &layout, h, pin)?;
    let f = &Field::select(&pin)?;
    let opening = shape.check(f, packet)?;
    request(f, &layout, h, opening.point, opening.claim)
}

#[cfg(test)]
mod tests {
    use super::super::{prove, verify, Packet};
    use super::{profile, Field, Plan, ZERO};
    use crate::field::padding::masked::TRIANGLE;
    use std::io::Read;

    fn triangle(h: usize) -> Result<(Plan, Vec<u8>), String> {
        let p = Plan::parse(TRIANGLE)?;
        let mut body = p.compile_ring()?.pack("$values 7 24 625 49 576 625")?;
        let start = body.len();
        body.resize(start + 192 * h, 0);
        std::fs::File::open("/dev/urandom")
            .and_then(|mut rng| rng.read_exact(&mut body[start..]))
            .map_err(|e| e.to_string())?;
        Ok((p, body))
    }

    #[test]
    fn shared_replies() -> Result<(), String> {
        let pin = [78; 32];
        let f = &Field::select(&pin)?;
        let decode = |digits: [u32; 8]| {
            digits.into_iter().rev().fold(ZERO, |x, a| {
                f.add(f.mul(x, f.encode(1 << 32)), f.encode(a.into()))
            })
        };
        for h in [0, 2, 1025] {
            let (plan, body) = triangle(h)?;
            let (packet, sent) = prove(&plan, h, pin, &body)?;
            let received = verify(&plan, h, pin, &packet)?;
            assert_eq!(received.q, sent.q);
            assert_eq!(received.y, sent.y);
            assert_eq!(received.coeff, sent.coeff);
            assert_eq!(received.coeff.len(), body.len());
            assert_eq!(decode(received.q), ZERO);
            let mut sums = [ZERO; 3];
            for (&byte, row) in body.iter().zip(&received.coeff) {
                for (sum, &digit) in sums.iter_mut().zip(row) {
                    *sum = f.add(*sum, f.mul(f.encode(byte.into()), decode(digit)));
                }
            }
            assert_eq!(sums, received.y.map(decode));
            if h < 1025 {
                let (again, _) = prove(&plan, h, pin, &body)?;
                assert_eq!(packet.trace, again.trace);
                assert_eq!(packet.mask == again.mask, h == 0);
                assert_eq!(packet.context(pin) == again.context(pin), h == 0);
            }
        }
        Ok(())
    }

    #[test]
    fn packet_binding() -> Result<(), String> {
        let pin = [29; 32];
        let h = 2;
        let (plan, mut body) = triangle(h)?;
        let (mut packet, _) = prove(&plan, h, pin, &body)?;
        let context = packet.context(pin);
        // Same compiled gates and dimensions, different public source.
        let changed = Plan::parse(&TRIANGLE.replace("k 25", "k 025"))?;
        assert!(verify(&changed, h, pin, &packet).is_err());
        assert!(verify(&plan, h, [30; 32], &packet).is_err());
        assert!(verify(&plan, h + 1, pin, &packet).is_err());
        assert!(verify(&plan, usize::MAX, pin, &packet).is_err());
        let reject = |bad: &Packet| {
            assert_ne!(bad.context(pin), context);
            assert!(verify(&plan, h, pin, bad).is_err());
        };
        let invalid = blake3::hash(b"different commitment");
        for bad in [
            Packet {
                trace: invalid,
                ..packet.clone()
            },
            Packet {
                mask: invalid,
                ..packet.clone()
            },
            Packet {
                initial: invalid,
                ..packet.clone()
            },
        ] {
            reject(&bad);
        }
        let len = packet.proof.len();
        // Five claims, folds, trace rows and mask rows.
        for i in [0, 32, 64, 96, 128, 160, len / 2, len - 1] {
            packet.proof[i] ^= 1;
            reject(&packet);
            packet.proof[i] ^= 1;
        }
        assert!(verify(&plan, h, pin, &packet).is_ok());
        packet.proof.push(0);
        reject(&packet);
        packet.proof.pop();
        let canonical = packet.proof[..32].to_vec();
        packet.proof[..32].fill(255);
        assert_eq!(
            verify(&plan, h, pin, &packet).err().as_deref(),
            Some("noncanonical field cell")
        );
        packet.proof[..32].copy_from_slice(&canonical);
        for n in [len - 1, 160, 31, 0] {
            packet.proof.truncate(n);
            reject(&packet);
        }
        assert!(prove(&plan, h, pin, &body[1..]).is_err());
        body[0] ^= 1;
        assert!(prove(&plan, h, pin, &body).is_err());
        Ok(())
    }

    #[test]
    fn valid_fri_wrong_selectors() -> Result<(), String> {
        // The zero trace satisfies every row and opens to zero. It omits
        // both public selectors for the actual compiled statement.
        let (p, _) = triangle(0)?;
        let pin = [31; 32];
        let ring = p.compile_ring()?;
        let layout = ring.retained()?;
        let (shape, _) = profile(&p, ring.plan(), &layout, 0, pin)?;
        let f = &Field::select(&pin)?;
        let trace = std::array::from_fn(|_| vec![ZERO; shape.size() / 4]);
        let (packet, _) = shape.produce(f, trace)?;
        assert_eq!(
            verify(&p, 0, pin, &packet).err().as_deref(),
            Some("selector mismatch")
        );
        Ok(())
    }

    #[test]
    fn empty_profile() -> Result<(), String> {
        let p = Plan::parse("NO-NAT-1 16\nk 1\nv\nadd 0 0 1\n")?;
        let pin = [12; 32];
        let (packet, _) = prove(&p, 0, pin, &[])?;
        let req = verify(&p, 0, pin, &packet)?;
        assert!(req.coeff.is_empty());
        assert_eq!(req.y, [[0; 8]; 3]);
        Ok(())
    }
}
