//! Fresh checks have the same acceptance law as a checked Record and
//! the reusable projection. No successful prefix discharges later checks.
use no_proof::{
    verify_fri, Layout, Plan, Producer,
    VerificationOrder::{DigestFirst, PinnedStream},
};

#[test]
fn fresh_openings_agree_across_schedules() -> Result<(), String> {
    for (source, full) in [
        // Products declared out of order, a repeated operand, a late comparison
        // and an unused input after the last result.
        (
            "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\nmul 1 3 2\nadd 2 2 4\nmul 4 2 0\nlt 1 2\n",
            "$values 72 2 6 3 12 55",
        ),
        ("NO-NAT-1 16\nv\nv\nadd 0 0 1\nle 0 1\n", "$values 1 2"),
        ("NO-NAT-1 16\nv\nv\neq 0 0\nlt 0 1\n", "$values 1 2"),
    ] {
        let plan = Plan::parse(source)?;
        let boundary = plan.boundary(full)?;
        for nonce in [[17; 32], [44; 32]] {
            let pin = plan.record(full)?.root(&nonce);
            for layout in [Layout::Residual, Layout::Expanded] {
                let reference =
                    plan.record(full)?
                        .prove_with_layout(pin, &nonce, layout, Producer::Horner)?;
                let public = &reference.statement;
                let proof = &reference.proof;
                for input in [full, &boundary] {
                    assert_eq!(plan.opening(input)?.commitment(&nonce)?, pin);
                    for producer in [Producer::Tape { stats: true }, Producer::Horner] {
                        let tape = plan.opening(input)?.prove(pin, &nonce, layout, producer)?;
                        assert_eq!(&tape.statement, public);
                        assert_eq!(&tape.proof, proof);
                    }
                    let (record, root) = plan.opening(input)?.record_and_commitment(&nonce)?;
                    assert_eq!(root, pin);
                    let cold = verify_fri(pin, public, proof, Some((record, &nonce)))?;
                    plan.prepare_projection(pin, &nonce, layout, input)?
                        .verify(public, proof)?;
                    for order in [DigestFirst, PinnedStream] {
                        let check = |n: &[u8; 32], b: &[u8]| {
                            plan.opening(input)?
                                .verify_projection(pin, n, public, b, order)
                        };
                        assert_eq!(check(&nonce, proof)?, cold);
                        assert!(check(&[1; 32], proof).is_err());
                        assert!(check(&nonce, &proof[..160]).is_err());
                        let mut bad = proof.clone();
                        bad[0] ^= 1;
                        assert!(check(&nonce, &bad).is_err());
                        bad[0] ^= 1;
                        bad.extend_from_slice(&[0; 32]);
                        assert!(check(&nonce, &bad).is_err());
                        // Root binding still wins over a malformed suffix.
                        assert!(check(&[1; 32], &bad)
                            .unwrap_err()
                            .contains("commitment mismatch"));
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn checked_rows_cannot_hide_late_failures() -> Result<(), String> {
    let nonce = [12; 32];
    for guard in ["lt 0 1", "ne 0 1", "le 0 1"] {
        let plan = Plan::parse(&format!("NO-NAT-1 16\nv\nv\neq 0 0\n{guard}\n"))?;
        let pin = plan.record("$values 3 5")?.root(&nonce);
        let cert = plan
            .record("$values 3 5")?
            .prove(pin, &nonce, Producer::Horner)?;
        for order in [DigestFirst, PinnedStream] {
            let check = |text| {
                plan.opening(text)?.verify_projection(
                    pin,
                    &nonce,
                    &cert.statement,
                    &cert.proof,
                    order,
                )
            };
            for bad in ["$boundary 3 3", "$boundary 3 2"] {
                let error = check(bad).unwrap_err();
                if plan.record(bad).is_err() {
                    assert!(error.starts_with("incorrect"), "{error}");
                    assert!(plan.opening(bad)?.commitment(&nonce).is_err());
                } else {
                    assert!(error.contains("commitment mismatch"), "{error}");
                }
            }
            check("$boundary 3 5")?;
        }
    }
    Ok(())
}

#[test]
fn exact_verification_needs_no_ring_rows() -> Result<(), String> {
    let plan = Plan::parse("NO-NAT-1 16\nv\nv\nlt 0 1\n")?;
    let nonce = [7; 32];
    let root = plan.record("$values 1 2")?.root(&nonce);
    for input in ["$values 1 2", "$boundary 1 2"] {
        plan.opening(input)?.verify_exact(root, &nonce)?;
        assert_eq!(
            plan.opening(input)?
                .verify_exact(root, &[8; 32])
                .unwrap_err(),
            "integer commitment mismatch"
        );
    }
    Ok(())
}

#[test]
fn proposed_values_still_require_validation() -> Result<(), String> {
    let plan = Plan::parse("NO-NAT-1 16\nv\nv\nv\nlt 0 2\nmul 0 1 2\n")?;
    let nonce = [13; 32];
    let good = "$boundary 2 3 6";
    let bad = "$boundary 2 3 7";
    let pin = plan.opening(good)?.commitment(&nonce)?;
    let cert = plan
        .opening(good)?
        .prove(pin, &nonce, Layout::Residual, Producer::Horner)?;
    for malformed in [
        "$boundary 02 3 6",
        "$boundary 2 3",
        "$boundary 2 3 65536",
        "$boundary 2 3 6 0",
    ] {
        assert!(plan.opening(malformed).is_err());
    }
    // Range-only full commitments remain available for diagnostics.
    let (invalid, invalid_pin) = plan
        .opening("$values 2 3 7")?
        .record_and_commitment(&nonce)?;
    assert_eq!(invalid_pin, invalid.root(&nonce));
    assert!(invalid
        .prove(invalid_pin, &nonce, Producer::Horner)
        .is_err());
    assert!(plan.opening(bad)?.record_and_commitment(&nonce).is_err());
    for text in [bad, "$values 2 3 7"] {
        assert_eq!(
            plan.opening(text)?
                .verify_exact(invalid_pin, &nonce)
                .unwrap_err(),
            "incorrect mul at [0, 1, 2]"
        );
        for producer in [Producer::Tape { stats: false }, Producer::Horner] {
            assert!(plan
                .opening(text)?
                .prove(invalid_pin, &nonce, Layout::Residual, producer)
                .is_err());
        }
    }
    let mut trailing = cert.proof;
    trailing.extend_from_slice(&[0; 32]);
    for order in [DigestFirst, PinnedStream] {
        let error = plan
            .opening(bad)?
            .verify_projection(pin, &nonce, &cert.statement, &trailing, order)
            .unwrap_err();
        assert!(error.contains("incorrect mul"), "{error}");
    }
    Ok(())
}

// Switching between valid claims for the same schedule must not carry
// query positions, shifts or powers from one transcript into another.
#[test]
fn domains_are_local_to_each_claim() -> Result<(), String> {
    let mut source = String::from("NO-NAT-1 16\nv\nv\nv\nv\nmul 0 1 2\nadd 2 2 3\n");
    source.push_str(&"mul 0 1 2\neq 3 3\n".repeat(128));
    let plan = Plan::parse(&source)?;
    let mut claims = Vec::new();
    for (input, nonce) in [("$boundary 3 4", [7; 32]), ("$boundary 5 6", [8; 32])] {
        let pin = plan.opening(input)?.commitment(&nonce)?;
        let proof = plan
            .opening(input)?
            .prove(pin, &nonce, Layout::Residual, Producer::Horner)?;
        let prepared = plan.prepare_projection(pin, &nonce, Layout::Residual, input)?;
        claims.push((input, nonce, pin, proof, prepared));
    }
    for i in [0, 1, 0] {
        let (input, nonce, pin, proof, prepared) = &claims[i];
        let public = &proof.statement;
        let bytes = &proof.proof;
        plan.opening(input)?
            .verify_projection(*pin, nonce, public, bytes, DigestFirst)?;
        prepared.verify(public, bytes)?;
        assert!(prepared.verify(public, &claims[1 - i].3.proof).is_err());
        let mut changed = bytes.clone();
        // Alter the first intermediate layer root after the five openings.
        changed[5 * 32] ^= 1;
        assert!(prepared.verify(public, &changed).is_err());
        prepared.verify(public, bytes)?;
    }
    Ok(())
}
