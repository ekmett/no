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

    // A padded proof cannot downgrade to v1, even with the correct mode.
    let version = b"NO-GOLD-EXPERIMENT-".len();
    assert_eq!(masked[version], b'2');
    masked[version] = b'1';
    reject(packet(TRIANGLE, padded, &masked));
    masked[version] = b'2';

    // The three scalar-reserve claims precede the native FRI packet.
    // Change one claim, then one byte of the final mask opening.
    let start = offset + 6 * 32 + 4;
    masked[start] ^= 1;
    reject(packet(TRIANGLE, padded, &masked));
    masked[start] ^= 1;
    *masked.last_mut().unwrap() ^= 1;
    reject(packet(TRIANGLE, padded, &masked));
    Ok(())
}
