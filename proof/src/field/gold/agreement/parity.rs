//! Replay both wire formats from just the public plan, mode and proof.
use crate::{field::padding::masked::TRIANGLE, gold, Plan};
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

// The variable-length FRI batches precede the salted Gold rows.
// Have the receiver locate the first disclosed salt, without assuming
// a particular number of distinct draws or sibling hashes.
fn first_salt(source: &Plan, bytes: &[u8]) -> Result<usize, String> {
    use super::{bias, fri, Instance, Mix};
    let ring = source.compile_ring()?;
    let mode = gold::Mode::Padded;
    let shape = Instance::new(source, &ring, mode)?;
    let (nonce, proof) = gold::decode(source, mode, bytes)?;
    let pin = shape.pin(nonce, proof.early);
    let bound = super::packet::verify(&shape, pin, &proof.late, shape.native_tags(nonce))?;
    let mix = Mix::new(
        shape.n,
        bound.context,
        proof.helper,
        proof.mask,
        bias(&bound.request),
    )?;
    let mut rows = proof.opening.as_slice();
    fri::verify(mix.context, shape.n, &mut rows)?;
    Ok(bytes.len() - rows.len())
}

#[test]
#[ignore = "requires the Lean gold-merkle-cases checker"]
fn authenticated_batches() -> Result<(), String> {
    let source = Plan::parse(TRIANGLE)?;
    let mode = gold::Mode::Plain;
    let mut proof = gold::prove(&source, mode, VALUES)?;
    gold::verify(&source, mode, &proof)?;
    let padded = gold::Mode::Padded;
    let mut masked = gold::prove(&source, padded, VALUES)?;
    gold::verify(&source, padded, &masked)?;
    let mut lines = packet(TRIANGLE, mode, &proof);
    lines.extend(packet(TRIANGLE, padded, &masked));
    let out = check(&lines).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"verified 2 batches\n");

    reject(packet(TRIANGLE, gold::Mode::Padded, &proof));
    proof.extend([0; 8]);
    reject(packet(TRIANGLE, mode, &proof));
    proof.truncate(proof.len() - 8);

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

    let version = b"NO-GOLD-EXPERIMENT-".len();
    assert_eq!(proof[version], b'1');
    assert_eq!(masked[version], b'3');
    for &old in b"12" {
        masked[version] = old;
        reject(packet(TRIANGLE, padded, &masked));
    }
    masked[version] = b'3';

    // Changing only a disclosed salt must invalidate the opening in
    // both readers, even though the claims and challenges are unchanged.
    let salt = first_salt(&source, &masked)?;
    masked[salt] ^= 1;
    assert_eq!(
        gold::verify(&source, padded, &masked).unwrap_err(),
        "Goldilocks Merkle authentication failed"
    );
    reject(packet(TRIANGLE, padded, &masked));
    masked[salt] ^= 1;

    // The three scalar-reserve claims precede the native FRI packet.
    // Change one claim, then one byte of the final mask opening.
    let start = offset + 6 * 32 + 4;
    masked[start] ^= 1;
    reject(packet(TRIANGLE, padded, &masked));
    masked[start] ^= 1;
    *masked.last_mut().unwrap() ^= 1;
    reject(packet(TRIANGLE, padded, &masked));
    plain_batches()?;
    // Reproduce every byte from one shared tape, including CRT framing.
    same_receipt(TRIANGLE, VALUES)?;
    // Both writers must infer the shorter factors and omit the earlier sum.
    same_receipt(
        "NO-NAT-1 256\nv\nv\nv\nk 256\nadd 0 1 2\nmul 0 1 3\n",
        "$values 1 256 257",
    )?;
    same_receipt("NO-NAT-1 256\nv\nv\nv\nmul 0 1 2\n", "$values 2 3 6")
}

fn same_receipt(text: &str, values: &str) -> Result<(), String> {
    let source = Plan::parse(text)?;
    let count = source.compile_ring()?.retained()?.divisor_cap()? + 1;
    let tape: Vec<_> = (0..32 * count).map(|i| i as u8).collect();
    let mut input = tape.as_slice();
    let proof = gold::prove_with_reader(&source, gold::Mode::Plain, values, &mut input)?;
    assert!(input.is_empty());
    let mut line = b"issue".to_vec();
    for bytes in [text.as_bytes(), values.as_bytes(), &tape, &proof] {
        line.push(b' ');
        hex(&mut line, bytes);
    }
    line.push(b'\n');
    let out = check(&line).unwrap();
    assert!(out.status.success(), "different Lean and Rust proof bytes");
    assert_eq!(out.stdout, b"verified 1 batches\n");
    Ok(())
}

// These are packet checks under the compiled Lean verifier. Individual
// projections cannot discharge a plan whose cap is positive.
fn plain_batches() -> Result<(), String> {
    let mode = gold::Mode::Plain;
    for (text, values, count) in [
        ("NO-NAT-1 256\nv\nv\neq 0 1\n", "$values 17 17", 2),
        ("NO-NAT-1 512\nv\nv\nv\nmul 0 1 2\n", "$values 3 7 21", 5),
    ] {
        let source = Plan::parse(text)?;
        assert_eq!(source.compile_ring()?.retained()?.divisor_cap()? + 1, count);
        let proof = gold::prove(&source, mode, values)?;
        gold::verify(&source, mode, &proof)?;
        let accepted = check(&packet(text, mode, &proof)).unwrap();
        assert!(accepted.status.success());
        assert_eq!(accepted.stdout, b"verified 1 batches\n");

        let length = u32::from_le_bytes(proof[..4].try_into().unwrap()) as usize;
        let first = &proof[..4 + length];
        let second = &proof[first.len()..];
        let length = u32::from_le_bytes(second[..4].try_into().unwrap()) as usize;
        let duplicate = [first, first, &second[4 + length..]].concat();
        for bad in [&first[4..], &proof[first.len()..], &duplicate] {
            assert!(gold::verify(&source, mode, bad).is_err());
            reject(packet(text, mode, bad));
        }
    }
    Ok(())
}
