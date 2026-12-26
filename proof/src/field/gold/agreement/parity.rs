//! Cross-check the Goldilocks prefix and table batches of a verified
//! triangle. Only proof data and verifier outputs cross the pipe.
use super::{bias, fri, packet, prove, verify, Hash, Hasher, Mix, Plan, Shape, DRAWS};
use crate::field::padding::masked::TRIANGLE;
use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

struct Batch {
    header: String,
    draws: [usize; DRAWS],
    mixed: [u8; 32],
    proof: Vec<u8>,
}

fn fixture(h: usize, r: usize) -> Result<Batch, String> {
    let source = Plan::parse(TRIANGLE)?;
    let nonce = [55; 32];
    let shape = Shape::new(&source, h, r, nonce)?;
    let mut body = source.compile_ring()?.pack("$values 7 24 625 49 576 625")?;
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
    let mask = proof
        .mask
        .map_or_else(|| "-".to_owned(), |root| root.to_string());
    Ok(Batch {
        header: format!(
            "{} {} {} {} {mask}",
            shape.n, mix.context, proof.early, proof.helper
        ),
        draws: checked.draws,
        mixed: *mixed.finalize().as_bytes(),
        proof: proof.opening,
    })
}

fn check(batches: &[&Batch]) -> std::io::Result<Output> {
    let mut lines = Vec::new();
    for batch in batches {
        write!(lines, "{} {}", batch.header, batch.draws[0])?;
        for draw in &batch.draws[1..] {
            write!(lines, ",{draw}")?;
        }
        write!(lines, " {} ", Hash::from_bytes(batch.mixed))?;
        for byte in &batch.proof {
            write!(lines, "{byte:02x}")?;
        }
        lines.push(b'\n');
    }
    let mut child = Command::new("lean/.lake/build/bin/gold-merkle-cases")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let sent = child.stdin.take().unwrap().write_all(&lines);
    let result = child.wait_with_output()?;
    sent?;
    Ok(result)
}

fn reject(batch: &Batch) {
    let result = check(&[batch]).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(result.stderr, b"rejected Goldilocks batch\n");
}

#[test]
#[ignore = "requires the Lean gold-merkle-cases checker"]
fn authenticated_batches() -> Result<(), String> {
    let mut plain = fixture(0, 0)?;
    // Small internal reserve to exercise the cubic mask without allocating
    // the full padded profile in this conformance test.
    let mut masked = fixture(2, 24)?;
    let out = check(&[&plain, &masked]).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"verified 2 batches\n");

    // Reordering draws leaves the exact same Merkle index sets.
    plain.draws.rotate_left(1);
    reject(&plain);
    plain.draws.rotate_right(1);
    plain.mixed[0] ^= 1;
    reject(&plain);
    plain.mixed[0] ^= 1;
    plain.proof.push(0);
    reject(&plain);

    // First FRI root, then the last mask opening.
    masked.proof[0] ^= 1;
    reject(&masked);
    masked.proof[0] ^= 1;
    *masked.proof.last_mut().unwrap() ^= 1;
    reject(&masked);
    Ok(())
}
