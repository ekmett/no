//! Replay the public triangle from its exact plan, mode and proof.
//! A second internal case checks the masked rows and ordered draws.
use super::{bias, fri, packet, prove, verify, Hash, Hasher, Mix, Plan, Shape, DRAWS};
use crate::{field::padding::masked::TRIANGLE, gold};
use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

const VALUES: &str = "$values 7 24 625 49 576 625";

fn hex(out: &mut Vec<u8>, bytes: &[u8]) {
    for byte in bytes {
        write!(out, "{byte:02x}").unwrap();
    }
}

// A production frame, checked from the verifier's source and chosen mode.
fn packet(plan: &str, mode: gold::Mode, bytes: &[u8]) -> Vec<u8> {
    let mut line = Vec::new();
    hex(&mut line, plan.as_bytes());
    write!(line, " {} ", mode as u8).unwrap();
    hex(&mut line, bytes);
    line.push(b'\n');
    line
}

// Small internal reserve to exercise the cubic mask without allocating
// the full padded profile. This tests FRI and authentication alone.
struct Batch {
    header: String,
    draws: [usize; DRAWS],
    mixed: [u8; 32],
    proof: Vec<u8>,
}

fn fixture() -> Result<Batch, String> {
    let (h, r) = (2, 24);
    let source = Plan::parse(TRIANGLE)?;
    let nonce = [55; 32];
    let shape = Shape::new(&source, h, r, nonce)?;
    let mut body = source.compile_ring()?.pack(VALUES)?;
    body.resize(shape.bytes, 0);
    let proof = prove(&source, h, r, nonce, &body)?;
    verify(&source, h, r, nonce, &proof)?;

    // Reopen the exact FRI prefix and record all draws, including repeats.
    // Hash the sorted signed rows so Lean can compare the cells it recovers.
    let pin = shape.pin(proof.early);
    let p = packet::verify(&source, h, pin, &proof.late)?;
    let mix = Mix::new(
        shape.n,
        proof.late.context(pin),
        proof.helper,
        proof.mask,
        bias(&p),
    )?;
    let checked = fri::verify(mix.context, shape.n, &mut proof.opening.as_slice())?;
    let mut mixed = Hasher::new();
    for (i, value) in checked.mixed {
        mixed.update(&(i as u32).to_le_bytes());
        for limb in value.to_base_elements() {
            mixed.update(&limb.as_int().to_le_bytes());
        }
    }
    let mask = proof.mask.unwrap();
    Ok(Batch {
        header: format!(
            "mask {} {} {} {} {mask}",
            shape.n, mix.context, proof.early, proof.helper
        ),
        draws: checked.draws,
        mixed: *mixed.finalize().as_bytes(),
        proof: proof.opening,
    })
}

impl Batch {
    fn line(&self) -> Vec<u8> {
        let mut line = Vec::new();
        write!(line, "{} {}", self.header, self.draws[0]).unwrap();
        for draw in &self.draws[1..] {
            write!(line, ",{draw}").unwrap();
        }
        write!(line, " {} ", Hash::from_bytes(self.mixed)).unwrap();
        hex(&mut line, &self.proof);
        line.push(b'\n');
        line
    }
}

fn check(lines: &[u8]) -> std::io::Result<Output> {
    let mut child = Command::new("lean/.lake/build/bin/gold-merkle-cases")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let sent = child.stdin.take().unwrap().write_all(lines);
    let result = child.wait_with_output()?;
    sent?;
    Ok(result)
}

fn reject(line: Vec<u8>) {
    let result = check(&line).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(result.stderr, b"rejected Goldilocks batch\n");
}

#[test]
#[ignore = "requires the Lean gold-merkle-cases checker"]
fn authenticated_batches() -> Result<(), String> {
    let source = Plan::parse(TRIANGLE)?;
    let mode = gold::Mode::Plain;
    let mut proof = gold::prove(&source, mode, VALUES)?;
    gold::verify(&source, mode, &proof)?;
    let mut masked = fixture()?;
    let mut lines = packet(TRIANGLE, mode, &proof);
    lines.extend(masked.line());
    let out = check(&lines).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"verified 2 batches\n");

    reject(packet(TRIANGLE, gold::Mode::Padded, &proof));
    proof.push(0);
    reject(packet(TRIANGLE, mode, &proof));
    proof.pop();

    // Same lowered plan, different source. Rewriting even the header's
    // source digest must fail when the verifier reconstructs the pin.
    let changed = TRIANGLE.replace("k 25", "k 025");
    reject(packet(&changed, mode, &proof));
    let offset = proof
        .windows(32)
        .position(|d| d == source.digest())
        .unwrap();
    proof[offset..offset + 32].copy_from_slice(&Plan::parse(&changed)?.digest());
    reject(packet(&changed, mode, &proof));

    // Reordering draws leaves the exact same Merkle index sets.
    masked.draws.rotate_left(1);
    reject(masked.line());
    masked.draws.rotate_right(1);
    masked.mixed[0] ^= 1;
    reject(masked.line());
    masked.mixed[0] ^= 1;

    // First FRI root, then the last mask opening.
    masked.proof[0] ^= 1;
    reject(masked.line());
    masked.proof[0] ^= 1;
    *masked.proof.last_mut().unwrap() ^= 1;
    reject(masked.line());
    Ok(())
}
