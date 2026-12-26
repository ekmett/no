//! Experimental sampled proof that a NO-NAT-1 plan has a satisfying
//! assignment. Only the public plan and mode accompany the proof.
//!
//! The selected field covers the integer claim only for a zero retained
//! divisor cap. Soundness remains conditional on transcript binding,
//! challenge sampling and the agreement and FRI hypotheses. Proofs can
//! disclose witness data in either mode. No zero-knowledge claim.
use super::agreement::{self, Proof};
use super::layout::Instance;
pub use super::layout::Mode;
use crate::field::padding::packet::Packet;
use crate::Plan;
use blake3::Hash;
use std::{fs::File, io::Read};

fn magic(mode: Mode) -> &'static [u8] {
    match mode {
        Mode::Plain => b"NO-GOLD-EXPERIMENT-1",
        Mode::Padded => b"NO-GOLD-EXPERIMENT-3",
    }
}

const MAX_LATE_BYTES: usize = 3 << 20;

/// The largest late and early cosets have 2^17 and 2^20 rows.
/// Each FRI layer opens at most 1024 cells and the rotated early trace
/// at most 2048 rows per tree. Each path level contributes at most one
/// sibling per opened index, capped by its width.
pub const MAX_PROOF_BYTES: usize = 8 << 20;

fn supported(shape: &Instance<'_>) -> Result<(), String> {
    if shape.layout.divisor_cap()? != 0 {
        return Err("experimental proof requires zero retained divisor cap".into());
    }
    Ok(())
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

/// Check one full source `$values` assignment, then prove existence.
/// Fresh randomness includes a public nonce and, in padded mode, three
/// independent 64-byte keys drawn before selecting the late field.
pub fn prove(source: &Plan, mode: Mode, values: &str) -> Result<Vec<u8>, String> {
    let ring = source.compile_ring()?;
    let shape = Instance::new(source, &ring, mode)?;
    supported(&shape)?;
    let mut body = ring.pack(values)?;
    let start = body.len();
    body.resize(shape.bytes, 0);
    let mut nonce = [0; 32];
    File::open("/dev/urandom")
        .and_then(|mut rng| {
            rng.read_exact(&mut nonce)?;
            rng.read_exact(&mut body[start..])
        })
        .map_err(|e| e.to_string())?;
    let proof = agreement::prove(&shape, nonce, &body)?;
    encode(source, mode, nonce, proof)
}

/// Check a sampled existence proof. This authenticates neither a specific
/// assignment nor a source-language derivation. See the module caveats.
pub fn verify(source: &Plan, mode: Mode, bytes: &[u8]) -> Result<(), String> {
    let ring = source.compile_ring()?;
    let shape = Instance::new(source, &ring, mode)?;
    supported(&shape)?;
    let (nonce, proof) = decode(source, mode, bytes)?;
    agreement::verify(&shape, nonce, &proof)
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
