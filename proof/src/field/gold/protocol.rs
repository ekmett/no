//! Experimental sampled proof that a NO-NAT-1 plan has a satisfying
//! assignment. Only the public plan and mode accompany the proof.
//!
//! Plain uses one more distinct certified field than the retained divisor
//! cap. Padded still requires cap zero. Soundness remains conditional on
//! transcript binding, challenge sampling and the agreement and FRI
//! hypotheses. Neither mode promises zero knowledge.
use super::agreement::{self, Proof};
use super::layout::Instance;
pub use super::layout::Mode;
use crate::field::padding::packet::Packet;
use crate::Plan;
use blake3::Hash;
use std::{
    collections::BTreeSet,
    fs::File,
    io::{self, Read},
};

fn magic(mode: Mode) -> &'static [u8] {
    match mode {
        Mode::Plain => b"NO-GOLD-EXPERIMENT-1",
        Mode::Padded => b"NO-GOLD-EXPERIMENT-3",
    }
}

const MAX_LATE_BYTES: usize = 3 << 20;

/// Per-member limit. The largest late and early cosets have 2^17 and 2^20 rows.
/// Each FRI layer opens at most 1024 cells and the rotated early trace
/// at most 2048 rows per tree. Each path level contributes at most one
/// sibling per opened index, capped by its width.
pub const MAX_PROOF_BYTES: usize = 8 << 20;

fn members(shape: &Instance<'_>) -> Result<usize, String> {
    let cap = shape.layout.divisor_cap()? as usize;
    if shape.mode == Mode::Padded && cap != 0 {
        return Err("padded proof requires zero retained divisor cap".into());
    }
    Ok(cap + 1)
}

// Fixed fields in transcript order. Only the late batch needs a length
// prefix. The early reader must consume the entire remaining slice.
fn encode(source: &Plan, mode: Mode, nonce: [u8; 32], proof: Proof) -> Result<Vec<u8>, String> {
    let late = proof.late;
    if late.proof.len() > MAX_LATE_BYTES || proof.mask.is_some() != (mode == Mode::Padded) {
        return Err("invalid experimental prover output".into());
    }
    let mut out = magic(mode).to_vec();
    out.push(mode as u8);
    out.extend(source.digest());
    out.extend(nonce);
    for root in [proof.early, late.trace, late.mask, late.initial] {
        out.extend(root.as_bytes());
    }
    out.extend((late.proof.len() as u32).to_le_bytes());
    out.extend(late.proof);
    out.extend(proof.helper.as_bytes());
    if let Some(mask) = proof.mask {
        out.extend(mask.as_bytes());
    }
    out.extend(proof.opening);
    if out.len() > MAX_PROOF_BYTES {
        return Err("oversized experimental proof".into());
    }
    Ok(out)
}

fn take<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], String> {
    let (head, tail) = input
        .split_at_checked(N)
        .ok_or("truncated experimental proof")?;
    *input = tail;
    Ok(head.try_into().unwrap())
}

fn root(input: &mut &[u8]) -> Result<Hash, String> {
    Ok(Hash::from_bytes(take(input)?))
}

pub(super) fn decode(source: &Plan, mode: Mode, bytes: &[u8]) -> Result<([u8; 32], Proof), String> {
    if bytes.len() > MAX_PROOF_BYTES {
        return Err("oversized experimental proof".into());
    }
    let mut input = bytes
        .strip_prefix(magic(mode))
        .ok_or("unsupported experimental proof version for requested mode")?;
    if take::<1>(&mut input)? != [mode as u8] || take(&mut input)? != source.digest() {
        return Err("experimental proof statement mismatch".into());
    }
    let nonce = take(&mut input)?;
    let early = root(&mut input)?;
    let trace = root(&mut input)?;
    let mask = root(&mut input)?;
    let initial = root(&mut input)?;
    let length = u32::from_le_bytes(take(&mut input)?) as usize;
    // At least five trace claims, the three extra padded claims if any,
    // and one native terminal. Decoders check exact lengths after draws.
    let minimum = if mode == Mode::Padded { 9 * 32 } else { 6 * 32 };
    if !(minimum..=MAX_LATE_BYTES).contains(&length) || !length.is_multiple_of(32) {
        return Err("invalid late proof length".into());
    }
    let (payload, tail) = input
        .split_at_checked(length)
        .ok_or("truncated late proof")?;
    input = tail;
    let helper = root(&mut input)?;
    let blind = (mode == Mode::Padded)
        .then(|| root(&mut input))
        .transpose()?;
    if input.is_empty() || !input.len().is_multiple_of(8) {
        return Err("invalid early proof length".into());
    }
    let late = Packet {
        trace,
        mask,
        initial,
        proof: payload.to_vec(),
    };
    Ok((
        nonce,
        Proof {
            early,
            late,
            helper,
            mask: blind,
            opening: input.to_vec(),
        },
    ))
}

/// Check the complete assignment once. Plain mode shares its bit tree
/// across exactly cap+1 independently pinned projections. A repeated
/// certified modulus aborts the entire attempt, with no automatic retry.
pub fn prove(source: &Plan, mode: Mode, values: &str) -> Result<Vec<u8>, String> {
    // Draws already arrive in bounded chunks. Read directly so the
    // OS cursor cannot advance beyond the last permitted request.
    prove_using(
        &source.compile_ring()?,
        mode,
        values,
        || File::open("/dev/urandom"),
        &mut agreement::Cpu,
    )
}

// Keep replay inside unit tests. The caller's reader observes exactly
// the bytes consumed by issuance, including every rejected field word.
#[cfg(test)]
pub(crate) fn prove_with_reader(
    source: &Plan,
    mode: Mode,
    values: &str,
    rng: &mut impl Read,
) -> Result<Vec<u8>, String> {
    prove_using(
        &source.compile_ring()?,
        mode,
        values,
        || Ok(rng),
        &mut agreement::Cpu,
    )
}

pub(super) fn prove_using<R: Read>(
    ring: &crate::RingPlan<'_>,
    mode: Mode,
    values: &str,
    open: impl FnOnce() -> io::Result<R>,
    helpers: &mut impl agreement::Helpers,
) -> Result<Vec<u8>, String> {
    let source = ring.source();
    let shape = Instance::new(source, ring, mode)?;
    let count = members(&shape)?;
    let mut body = shape.layout.pack_words(&ring.lift(values)?)?;
    let start = body.len();
    body.resize(shape.bytes, 0);
    let limit = match mode {
        Mode::Plain => 32 * count as u64,
        Mode::Padded => shape.padded_limit()?,
    };
    let mut rng = crate::field::entropy::bounded(open().map_err(|e| e.to_string())?, limit);
    rng.read_exact(&mut body[start..])
        .map_err(|e| e.to_string())?;
    let mut output = Vec::new();
    agreement::issue(&shape, &body, count, &mut rng, helpers, |nonce, proof| {
        let packet = encode(source, mode, nonce, proof)?;
        if count == 1 {
            output = packet;
        } else {
            output.extend((packet.len() as u32).to_le_bytes());
            output.extend(packet);
        }
        Ok(())
    })?;
    Ok(output)
}

/// Check a sampled existence proof. This authenticates neither a specific
/// assignment nor a source-language derivation. See the module caveats.
pub fn verify(source: &Plan, mode: Mode, bytes: &[u8]) -> Result<(), String> {
    verify_reader(source, mode, bytes)
}

/// Derive the total bound from the public plan before reading any bytes.
/// A single member retains its original framing, including the plain v1
/// magic. A wider plain proof has no count field or outer header.
pub fn verify_reader(source: &Plan, mode: Mode, reader: impl Read) -> Result<(), String> {
    verify_ring(&source.compile_ring()?, mode, reader)
}

pub(super) fn verify_ring(
    ring: &crate::RingPlan<'_>,
    mode: Mode,
    reader: impl Read,
) -> Result<(), String> {
    let shape = Instance::new(ring.source(), ring, mode)?;
    let count = members(&shape)?;
    let limit = if count == 1 {
        MAX_PROOF_BYTES
    } else {
        count
            .checked_mul(4 + MAX_PROOF_BYTES)
            .ok_or("proof size overflow")?
    };
    let mut input = reader.take(limit as u64 + 1);
    let mut raw = Vec::new();
    let mut fields = BTreeSet::new();
    let mut early = None;
    for _ in 0..count {
        if count == 1 {
            input.read_to_end(&mut raw).map_err(|e| e.to_string())?;
        } else {
            let mut len = [0; 4];
            input
                .read_exact(&mut len)
                .map_err(|_| "missing projection length")?;
            let len = u32::from_le_bytes(len) as usize;
            if !(1..=MAX_PROOF_BYTES).contains(&len) {
                return Err("invalid projection length".into());
            }
            raw.resize(len, 0);
            input
                .read_exact(&mut raw)
                .map_err(|_| "truncated projection")?;
        }
        let (nonce, proof) = decode(shape.source, mode, &raw)?;
        if *early.get_or_insert(proof.early) != proof.early {
            return Err("different early root".into());
        }
        let q = agreement::verify(&shape, nonce, &proof)?;
        if !fields.insert(q) {
            return Err("repeated certified modulus".into());
        }
    }
    // Require the end of the underlying stream even for a maximal batch.
    if input.read(&mut [0]).map_err(|e| e.to_string())? != 0 {
        return Err("trailing projection bytes".into());
    }
    Ok(())
}

#[test]
fn framing_and_cross_binding() -> Result<(), String> {
    use crate::field::padding::masked::TRIANGLE;
    let source = Plan::parse(TRIANGLE)?;
    let mode = Mode::Plain;
    let values = "$values 7 24 625 49 576 625";
    let mut bytes = prove(&source, mode, values)?;
    let (nonce, proof) = decode(&source, mode, &bytes)?;
    assert_eq!(encode(&source, mode, nonce, proof)?, bytes);
    let second = prove(&source, mode, values)?;
    let (fresh, other) = decode(&source, mode, &second)?;
    assert_ne!(nonce, fresh);
    let (_, mut spliced) = decode(&source, mode, &bytes)?;
    spliced.opening = other.opening;
    assert!(verify(&source, mode, &encode(&source, mode, nonce, spliced)?).is_err());

    let digest = magic(mode).len() + 1;
    let lengths = digest + 6 * 32;
    for len in [0, magic(mode).len(), digest, lengths, lengths + 3] {
        assert!(decode(&source, mode, &bytes[..len]).is_err());
    }
    // Even rewriting the cleartext statement digest cannot substitute
    // another source with identical lowered gates and widths.
    let changed = Plan::parse(&TRIANGLE.replace("k 25", "k 025"))?;
    bytes[digest..digest + 32].copy_from_slice(&changed.digest());
    assert!(verify(&changed, mode, &bytes).is_err());
    bytes[digest..digest + 32].copy_from_slice(&source.digest());
    for i in [digest + 32, digest + 64, lengths + 4] {
        bytes[i] ^= 1;
        assert!(verify(&source, mode, &bytes).is_err());
        bytes[i] ^= 1;
    }
    for len in [1, MAX_LATE_BYTES as u32 + 32, u32::MAX] {
        bytes[lengths..lengths + 4].copy_from_slice(&len.to_le_bytes());
        assert!(decode(&source, mode, &bytes).is_err());
    }
    assert!(decode(&source, mode, &vec![0; MAX_PROOF_BYTES + 1]).is_err());
    Ok(())
}

#[test]
fn certificate_limits() {
    use crate::field::fri::DRAWS;
    // A batch with k queried rows needs at most one sibling per row
    // per level, also bounded by the number of parent nodes there.
    fn batch(depth: usize, k: usize, row: usize) -> usize {
        let siblings: usize = (0..depth).map(|d| k.min(1 << d)).sum();
        k.min(1 << depth) * row + 32 * siblings
    }
    let k = 2 * DRAWS;
    let fri = |depth, cell| (2..=depth).map(|d| 32 + batch(d, k, cell)).sum::<usize>();
    // Native FRI's first root is in the envelope, leaving one 32-byte
    // terminal in its place. Gold FRI includes its own root and terminal.
    let late = 8 * 32 + fri(17, 32) + batch(17, k, 32 + 5 * 32) + batch(17, k, 32 + 4 * 32);
    let early = fri(20, 24)
        + 24
        + batch(20, 2 * k, 32 + 8 * 8)
        + batch(20, 2 * k, 32 + 27 * 8)
        + batch(20, k, 32 + 24);
    let framing = magic(Mode::Padded).len() + 1 + 8 * 32 + 4;
    assert_eq!(late, 2392000);
    assert_eq!(early, 4923096);
    assert_eq!(framing + late + early, 7315377);
    assert!(late <= MAX_LATE_BYTES);
    assert!(framing + late + early <= MAX_PROOF_BYTES);
}

#[test]
fn repeated_modulus_aborts_without_retry() -> Result<(), String> {
    let plan = Plan::parse("NO-NAT-1 256\nv\nv\neq 0 1\n")?;
    let ring = plan.compile_ring()?;
    let shape = Instance::new(&plan, &ring, Mode::Plain)?;
    let body = ring.pack("$values 2 2")?;
    let mut emitted = 0;
    let mut nonces = &[19; 64][..];
    let error = agreement::issue(
        &shape,
        &body,
        2,
        &mut nonces,
        &mut agreement::Cpu,
        |_, _| {
            emitted += 1;
            Ok(())
        },
    )
    .unwrap_err();
    assert_eq!(error, "repeated certified modulus");
    assert_eq!(emitted, 1);
    Ok(())
}

#[test]
fn replay_random_tape() -> Result<(), String> {
    use crate::field::padding::masked::TRIANGLE;
    use std::io;

    // Record only what the real samplers consume, allowing short reads.
    // Replay that exact prefix without fixing a draw count or proof digest.
    struct Record(blake3::OutputReader, Vec<u8>);
    impl Read for Record {
        fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
            assert!(out.len() <= 32 * 1024);
            let n = out.len().min(1021);
            self.0.fill(&mut out[..n]);
            self.1.extend_from_slice(&out[..n]);
            Ok(n)
        }
    }
    struct Failed;
    impl Read for Failed {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("randomness unavailable"))
        }
    }

    for (mode, plan, values) in [
        (Mode::Plain, TRIANGLE, "$values 7 24 625 49 576 625"),
        (Mode::Padded, TRIANGLE, "$values 7 24 625 49 576 625"),
        (Mode::Plain, "NO-NAT-1 256\nv\nv\neq 0 1\n", "$values 2 2"),
    ] {
        let source = Plan::parse(plan)?;
        let mut record = Record(blake3::Hasher::new().finalize_xof(), Vec::new());
        let proof = prove_with_reader(&source, mode, values, &mut record)?;
        verify(&source, mode, &proof)?;
        let mut exact = record.1.as_slice();
        assert!(proof == prove_with_reader(&source, mode, values, &mut exact)?);
        assert!(exact.is_empty());

        let short = &record.1[..record.1.len() - 1];
        assert!(prove_with_reader(&source, mode, values, &mut io::empty()).is_err());
        assert!(prove_with_reader(&source, mode, values, &mut &short[..1]).is_err());
        assert_eq!(
            prove_with_reader(&source, mode, values, &mut short.chain(Failed)).unwrap_err(),
            "randomness unavailable"
        );
    }
    Ok(())
}

#[test]
fn padded_entropy_budget() -> Result<(), String> {
    use crate::field::padding::masked::TRIANGLE;

    // The real sampler rejects every all-ones Goldilocks word. This
    // exercises the limit without committing the first tree.
    let statement = crate::GoldAdmission::new(Mode::Padded, TRIANGLE)?;
    let limit = statement.padded_limit()?;
    let mut tape = io::repeat(0xff).take(limit + 1);
    assert!(statement
        .prove_with_reader("$values 7 24 625 49 576 625", &mut tape)
        .is_err());
    // Each refused chunk leaves its entire remainder unread. Ending
    // the tape at that position must also encounter the cap before EOF.
    let used = limit + 1 - tape.limit();
    assert!((1..8 * 1024).contains(&(limit - used)));
    let mut exact = io::repeat(0xff).take(used);
    assert_eq!(
        statement
            .prove_with_reader("$values 7 24 625 49 576 625", &mut exact)
            .unwrap_err(),
        "proof entropy limit exhausted"
    );
    assert_eq!(exact.limit(), 0);
    Ok(())
}
