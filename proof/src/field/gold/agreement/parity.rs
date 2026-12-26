//! Replay both wire formats from just the public plan, mode and proof.
use crate::{field::padding::masked::TRIANGLE, gold, Plan};
use std::{
    io::{Read, Write},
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
    padded_batches()?;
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

// Keep the multi-megabyte inputs binary. The Lean harness checks the
// consumed position before comparing the packet and verifying it.
fn padded_frame(
    source: &str,
    values: &str,
    used: usize,
    cap: u64,
    outcome: impl std::fmt::Display,
) -> Vec<u8> {
    let mut line = b"padded ".to_vec();
    hex(&mut line, source.as_bytes());
    line.push(b' ');
    hex(&mut line, values.as_bytes());
    writeln!(line, " {used} {cap} {outcome}").unwrap();
    line
}

fn compare_padded(batch: &[u8]) {
    let out = check(batch).unwrap();
    assert!(
        out.status.success(),
        "padded replay failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"verified 1 batches\n");
}

fn same_padded(text: &str, values: &str) -> Result<(), String> {
    let statement = crate::GoldAdmission::new(gold::Mode::Padded, text)?;
    // Size the fixture from the actual Rust draws, including discarded
    // field candidates. Replaying the same prefix leaves one unread byte.
    struct Tape(blake3::OutputReader, Vec<u8>);
    impl std::io::Read for Tape {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            self.0.fill(buf);
            self.1.extend_from_slice(buf);
            Ok(buf.len())
        }
    }
    let mut tape = Tape(
        blake3::Hasher::new().update(text.as_bytes()).finalize_xof(),
        Vec::new(),
    );
    let proof = statement.prove_with_reader(values, &mut tape)?;
    statement.verify_reader(proof.as_slice())?;
    assert!(proof.starts_with(b"NO-GOLD-EXPERIMENT-3"));
    let mut frame = padded_frame(
        text,
        values,
        tape.1.len(),
        statement.padded_limit()?,
        proof.len(),
    );
    let start = frame.len();
    frame.append(&mut tape.1);
    frame.push(0xa5);
    let mut input = &frame[start..];
    assert!(statement.prove_with_reader(values, &mut input)? == proof);
    assert_eq!(input, &[0xa5]);
    frame.extend_from_slice(&proof);
    compare_padded(&frame);
    Ok(())
}

// Change each domain independently. An empty tape exercises admission
// and the budget without constructing another packet.
fn padded_size(text: &str, values: &str) -> Result<(usize, usize), String> {
    let plan = Plan::parse(text)?;
    let ring = plan.compile_ring()?;
    let mode = gold::Mode::Padded;
    let shape = super::Instance::new(&plan, &ring, mode)?;
    assert_eq!(shape.layout.divisor_cap()?, 0);
    let cap = crate::GoldAdmission::new(mode, text)?.padded_limit()?;
    compare_padded(&padded_frame(text, values, 0, cap, "short"));
    Ok((shape.n, shape.late))
}

fn padded_sizes() -> Result<(), String> {
    use std::fmt::Write as _;
    let small = padded_size("NO-NAT-1 64\nv\nv\neq 0 1\n", "$values 0 0")?;
    let mut columns = format!("NO-NAT-1 64\n{}", "v\n".repeat(512));
    for i in (0..512).step_by(2) {
        writeln!(columns, "eq {i} {}", i + 1).unwrap();
    }
    let early = padded_size(&columns, &format!("$values{}", " 0".repeat(512)))?;
    let rows = format!("NO-NAT-1 64\nv\nv\n{}", "eq 0 1\n".repeat(2048));
    let late = padded_size(&rows, "$values 0 0")?;
    assert!(early.0 > small.0 && early.1 == small.1);
    assert!(late.0 == small.0 && late.1 > small.1);
    Ok(())
}

fn padded_batches() -> Result<(), String> {
    let text = "NO-NAT-1 16\nv\nv\neq 0 1\n";
    let statement = crate::GoldAdmission::new(gold::Mode::Padded, text)?;
    let cap = statement.padded_limit()?;
    // Stop one byte before completing the nonce, after three keys.
    let mut short = padded_frame(text, "$values 2 2", 3 * 64 + 31, cap, "short");
    let start = short.len();
    short.extend([7; 3 * 64 + 31]);
    let mut input = &short[start..];
    assert!(statement
        .prove_with_reader("$values 2 2", &mut input)
        .is_err());
    assert!(input.is_empty());
    compare_padded(&short);

    // A false assignment fails before it can consume any tape.
    let mut bad = padded_frame(text, "$values 2 3", 0, cap, "refused");
    bad.push(0xa5);
    let mut input = &bad[bad.len() - 1..];
    assert!(statement
        .prove_with_reader("$values 2 3", &mut input)
        .is_err());
    assert_eq!(input, &[0xa5]);
    compare_padded(&bad);

    // All-ones words are rejected by the first Goldilocks scan.
    // Both writers must stop before the first oversized chunk, even
    // though some complete words would still fit.
    let mut tape = std::io::repeat(0xff).take(cap + 1);
    assert_eq!(
        statement
            .prove_with_reader("$values 2 2", &mut tape)
            .unwrap_err(),
        "proof entropy limit exhausted"
    );
    let used = cap + 1 - tape.limit();
    assert!((1..8 * 1024).contains(&(cap - used)));
    let mut denied = padded_frame(text, "$values 2 2", used as usize, cap, "refused");
    denied.resize(denied.len() + used as usize, 0xff);
    denied.push(0xa5);
    compare_padded(&denied);
    reject(padded_frame(text, "$values 2 2", 0, cap + 1, "short"));
    padded_sizes()?;
    same_padded(TRIANGLE, VALUES)?;
    // The original wide plan requires lowering. Exercise the boundary
    // (2^128 - 1) * (2^128 + 1) = 2^256 - 1 in both admission paths.
    let wide = "NO-NAT-1 256\nv\nv\nv\nmul 0 1 2\n";
    assert!(
        Plan::parse(wide)?
            .compile_ring()?
            .retained()?
            .divisor_cap()?
            > 0
    );
    same_padded(
        wide,
        concat!(
            "$values 340282366920938463463374607431768211455 ",
            "340282366920938463463374607431768211457 ",
            "115792089237316195423570985008687907853269984665640564039457584007913129639935",
        ),
    )
}
