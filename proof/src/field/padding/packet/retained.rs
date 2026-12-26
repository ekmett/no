//! Only the prover receives retained bytes and, in padded mode, three
//! independent 64-byte keys. Both sides derive exactly the same request.
use super::{Field, Hasher, Packet, Shape, ZERO};
use crate::field::gold::{
    layout::{Instance, Mode},
    request::{request, Public as Request},
};

fn profile(instance: &Instance<'_>, pin: [u8; 32]) -> Shape {
    let digest = Hasher::new()
        .update(match instance.mode {
            Mode::Plain => b"No/gold/late-profile/v1",
            Mode::Padded => b"No/gold/late-profile/v3",
        })
        .update(&instance.source.digest())
        .update(&instance.ring.digest())
        .update(&(instance.bytes as u64).to_le_bytes())
        .finalize();
    Shape {
        integer: pin,
        active: instance.active,
        reserved: instance.reserved(),
        profile: super::Profile::Agreement(digest, instance.mode),
    }
}

pub(in crate::field) struct Bound {
    pub(in crate::field) request: Request,
    pub(in crate::field) context: [u8; 32],
}

// The masked observations and commitment roots determine every input
// here. Late authentication salts and paths never select early openings.
fn bind(
    instance: &Instance<'_>,
    pin: [u8; 32],
    f: &Field,
    packet: &Packet,
    opening: super::Opening,
    mut draw: Hasher,
) -> Result<Bound, String> {
    let request = request(f, instance, opening.point, opening.claim)?;
    if instance.mode == Mode::Plain {
        return Ok(Bound {
            request,
            context: packet.context(pin),
        });
    }
    let size = 4 * instance.late;
    let lambda = super::rotated::rotation(f, size, f.coset_shift(size))?;
    let mut h = Hasher::new();
    h.update(b"No/gold/late-commitment/v3");
    h.update(&pin);
    for x in [
        instance.active,
        instance.reserved(),
        instance.bytes,
        instance.late,
        instance.n,
    ] {
        h.update(&(x as u64).to_le_bytes());
    }
    for limb in request.q {
        h.update(&limb.to_le_bytes());
    }
    h.update(&f.bytes(opening.point));
    h.update(&f.bytes(lambda));
    h.update(packet.trace.as_bytes());
    h.update(packet.mask.as_bytes());
    h.update(packet.initial.as_bytes());
    // 8 openings, log2(size)-2 subsequent roots, terminal.
    let len = (size.ilog2() as usize + 7) * 32;
    h.update(packet.proof.get(..len).ok_or("truncated late commitment")?);
    for limb in request.y.into_iter().flatten() {
        h.update(&limb.to_le_bytes());
    }
    h.update(draw.update(b"No/gold/late-draw/v3").finalize().as_bytes());
    Ok(Bound {
        request,
        context: *h.finalize().as_bytes(),
    })
}

// This checked integer record is independent of the selected field.
pub(in crate::field) struct Witness<'a> {
    words: Vec<u16>,
    coins: &'a [u8],
}
impl<'a> Witness<'a> {
    pub(in crate::field) fn read(instance: &Instance<'_>, body: &'a [u8]) -> Result<Self, String> {
        if body.len() != instance.bytes {
            return Err("wrong Goldilocks payload length".into());
        }
        let layout = &instance.layout;
        let (payload, coins) = body.split_at(layout.payload_bytes());
        Ok(Self {
            words: layout.reconstruct(payload)?,
            coins,
        })
    }
}

pub(in crate::field) fn prove(
    instance: &Instance<'_>,
    pin: [u8; 32],
    witness: &Witness<'_>,
    salts: [super::Salts; 2],
    rng: &mut impl std::io::Read,
) -> Result<(Packet, Bound), String> {
    let Witness { words, coins } = witness;
    let layout = &instance.layout;
    let width = layout.limbs();
    let f = &Field::select(&pin)?;
    let rows = layout.ring_rows().map(|i| {
        f.trace_row(instance.ring.gates[i], |id| {
            f.project_digits(&words[id * width..][..width])
        })
        .expect("ring row")
    });
    let (mut table, _) = f.trace_table(rows, 0)?;
    if instance.mode == Mode::Padded {
        for col in &mut table {
            col.resize(instance.late, ZERO);
        }
        // Before adding ZR, the first spare row contains the three keys.
        for (col, key) in table[..3].iter_mut().zip(coins.chunks_exact(64)) {
            col[instance.active] = f.project_bytes(key);
        }
    }
    let (packet, opening, draw) = profile(instance, pin).produce(f, table, salts, rng)?;
    let query = bind(instance, pin, f, &packet, opening, draw)?;
    Ok((packet, query))
}

pub(in crate::field) fn verify(
    instance: &Instance<'_>,
    pin: [u8; 32],
    packet: &Packet,
    tags: [super::Tag; 2],
) -> Result<Bound, String> {
    let f = &Field::select(&pin)?;
    let (opening, draw) = profile(instance, pin).check(f, packet, tags)?;
    bind(instance, pin, f, packet, opening, draw)
}

#[cfg(test)]
mod tests {
    use super::super::{Packet, Salts};
    use super::{profile, Field, Instance, Mode, ZERO};
    use crate::field::padding::masked::TRIANGLE;
    use crate::Plan;
    use std::io::Read;

    fn prove(
        instance: &Instance<'_>,
        pin: [u8; 32],
        body: &[u8],
    ) -> Result<(Packet, super::Request), String> {
        let [a, b] = instance.native_tags([9; 32]);
        let mut rng = std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?;
        let n = 4 * instance.late;
        let (packet, bound) = super::prove(
            instance,
            pin,
            &super::Witness::read(instance, body)?,
            [Salts::draw(a, n, &mut rng)?, Salts::draw(b, n, &mut rng)?],
            &mut rng,
        )?;
        Ok((packet, bound.request))
    }
    fn verify(
        instance: &Instance<'_>,
        pin: [u8; 32],
        packet: &Packet,
    ) -> Result<super::Request, String> {
        Ok(super::verify(instance, pin, packet, instance.native_tags([9; 32]))?.request)
    }

    fn triangle(mode: Mode) -> Result<(Plan, Vec<u8>), String> {
        let p = Plan::parse(TRIANGLE)?;
        let mut body = p.compile_ring()?.pack("$values 7 24 625 49 576 625")?;
        let start = body.len();
        body.resize(start + 192 * usize::from(mode == Mode::Padded), 0);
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
        for mode in [Mode::Plain, Mode::Padded] {
            let (plan, body) = triangle(mode)?;
            let ring = plan.compile_ring()?;
            let instance = Instance::new(&plan, &ring, mode)?;
            let (packet, sent) = prove(&instance, pin, &body)?;
            let received = verify(&instance, pin, &packet)?;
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
            {
                let (again, _) = prove(&instance, pin, &body)?;
                assert_eq!(packet.trace == again.trace, mode == Mode::Plain);
                assert_eq!(packet.mask == again.mask, mode == Mode::Plain);
                let context = |p: &Packet| {
                    super::verify(&instance, pin, p, instance.native_tags([9; 32]))
                        .map(|result| result.context)
                };
                assert_eq!(context(&packet)? == context(&again)?, mode == Mode::Plain);
            }
        }
        Ok(())
    }

    #[test]
    fn packet_binding() -> Result<(), String> {
        let pin = [29; 32];
        let mode = Mode::Padded;
        let (plan, mut body) = triangle(mode)?;
        let ring = plan.compile_ring()?;
        let instance = Instance::new(&plan, &ring, mode)?;
        let (mut packet, _) = prove(&instance, pin, &body)?;
        // Same compiled gates and dimensions, different public source.
        let changed = Plan::parse(&TRIANGLE.replace("k 25", "k 025"))?;
        assert!(verify(
            &Instance::new(&changed, &changed.compile_ring()?, mode)?,
            pin,
            &packet
        )
        .is_err());
        assert!(verify(&instance, [30; 32], &packet).is_err());
        assert!(verify(&Instance::new(&plan, &ring, Mode::Plain)?, pin, &packet).is_err());
        let reject = |bad: &Packet| {
            assert!(verify(&instance, pin, bad).is_err());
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
        // Three reserve claims, five trace claims, folds and both row batches.
        for i in [0, 32, 64, 96, 128, 160, 192, 224, 256, len / 2, len - 1] {
            packet.proof[i] ^= 1;
            reject(&packet);
            packet.proof[i] ^= 1;
        }
        assert!(verify(&instance, pin, &packet).is_ok());
        packet.proof.push(0);
        reject(&packet);
        packet.proof.pop();
        let canonical = packet.proof[..32].to_vec();
        packet.proof[..32].fill(255);
        assert_eq!(
            verify(&instance, pin, &packet).err().as_deref(),
            Some("noncanonical field cell")
        );
        packet.proof[..32].copy_from_slice(&canonical);
        for n in [len - 1, 160, 31, 0] {
            packet.proof.truncate(n);
            reject(&packet);
        }
        assert!(prove(&instance, pin, &body[1..]).is_err());
        body[0] ^= 1;
        assert!(prove(&instance, pin, &body).is_err());
        Ok(())
    }

    #[test]
    fn valid_fri_wrong_selectors() -> Result<(), String> {
        // The zero trace satisfies every row and opens to zero. It omits
        // both public selectors for the actual compiled statement.
        let (p, _) = triangle(Mode::Plain)?;
        let pin = [31; 32];
        let ring = p.compile_ring()?;
        let instance = Instance::new(&p, &ring, Mode::Plain)?;
        let shape = profile(&instance, pin);
        let f = &Field::select(&pin)?;
        let trace = std::array::from_fn(|_| vec![ZERO; shape.size() / 4]);
        let (packet, _, _) = shape.produce(f, trace, Default::default(), &mut std::io::empty())?;
        assert_eq!(
            verify(&instance, pin, &packet).err().as_deref(),
            Some("selector mismatch")
        );
        Ok(())
    }

    #[test]
    fn empty_profile() -> Result<(), String> {
        let p = Plan::parse("NO-NAT-1 16\nk 1\nv\nadd 0 0 1\n")?;
        let ring = p.compile_ring()?;
        let instance = Instance::new(&p, &ring, Mode::Plain)?;
        let pin = [12; 32];
        let (packet, _) = prove(&instance, pin, &[])?;
        let req = verify(&instance, pin, &packet)?;
        assert!(req.coeff.is_empty());
        assert_eq!(req.y, [[0; 8]; 3]);
        Ok(())
    }
}
