//! A locally prepared projection answers precisely the pinned verifier's
//! question, retaining only the field values used by committed rows.
use no_proof::{verify_fri, Layout, Plan, Producer};

#[test]
fn preparation_preserves_linked_acceptance() -> Result<(), String> {
    // The first declaration is reconstructed late. Include a duplicate gate,
    // a square, a literal, an exact comparison and an unobserved input.
    let source = "NO-NAT-1 512\nv\nv\nk 3\nv\nv\nv\n\
        add 1 2 3\nmul 3 3 4\nadd 4 3 0\nlt 1 0\neq 0 0\nadd 1 2 3\n";
    let plan = Plan::parse(source)?;
    let full = "$values 20 1 4 16 99";
    let compact = plan.boundary(full)?;
    assert_eq!(compact, "$boundary 1 99");
    for nonce in [[7; 32], [21; 32]] {
        let root = plan.record(full)?.root(&nonce);
        for layout in [Layout::Residual, Layout::Expanded] {
            let cert =
                plan.record(full)?
                    .prove_with_layout(root, &nonce, layout, Producer::Horner)?;
            let mut altered = cert.statement.clone();
            let start = altered.match_indices(':').rev().nth(1).unwrap().0 + 1;
            let change = if &altered[start..=start] == "0" {
                "1"
            } else {
                "0"
            };
            altered.replace_range(start..=start, change);
            let mut trailing = cert.proof.clone();
            trailing.push(0);
            for input in [full, &compact] {
                let verifier = plan.prepare_projection(root, &nonce, layout, input)?;
                assert_eq!(verifier.projected_words(), 5);
                for (statement, bytes, valid) in [
                    (&cert.statement, &cert.proof[..], true),
                    (&altered, &cert.proof, false),
                    (&cert.statement, &trailing, false),
                    (&cert.statement, &cert.proof[..160], false),
                    (&cert.statement, &cert.proof, true),
                ] {
                    let original =
                        verify_fri(root, statement, bytes, Some((plan.record(input)?, &nonce)));
                    let prepared = verifier.verify(statement, bytes);
                    assert_eq!(original.is_ok(), valid);
                    assert_eq!(prepared.is_ok(), original.is_ok());
                    if statement == &altered {
                        // The changed table must already fail the freshly
                        // interpolated opening, before sampled path checks.
                        assert!(prepared.unwrap_err().contains("out-of-domain"));
                    }
                }
                let other = if layout == Layout::Residual {
                    Layout::Expanded
                } else {
                    Layout::Residual
                };
                assert!(plan
                    .prepare_projection(root, &nonce, other, input)?
                    .verify(&cert.statement, &cert.proof)
                    .is_err());
                assert!(plan
                    .prepare_projection(root, &[3; 32], layout, input)
                    .is_err());
                let other_nonce = [3; 32];
                let other_pin = plan.record(input)?.root(&other_nonce);
                let fresh = plan.prepare_projection(other_pin, &other_nonce, layout, input)?;
                assert!(fresh.verify(&cert.statement, &cert.proof).is_err());
                let changed = Plan::parse(&source.replace("k 3", "k 03"))?;
                assert!(changed
                    .prepare_projection(root, &nonce, layout, input)
                    .is_err());
            }
            assert!(plan
                .prepare_projection(root, &nonce, layout, "$boundary 1 98")
                .is_err());
            let bad_product = plan
                .prepare_projection(root, &nonce, layout, "$boundary 1 16 99")
                .err()
                .unwrap();
            assert!(bad_product.contains("extra boundary"));
        }
    }
    Ok(())
}

#[test]
fn even_an_empty_projection_checks_the_entire_record() -> Result<(), String> {
    let plan = Plan::parse("NO-NAT-1 16\nv\nk 1\nv\nv\nadd 0 1 2\nlt 2 3\n")?;
    let nonce = [3; 32];
    let layout = Layout::Residual;
    let full = "$values 3 4 5";
    let root = plan.record(full)?.root(&nonce);
    let cert = plan.record(full)?.prove(root, &nonce, Producer::Horner)?;
    for input in [full, "$boundary 3 5"] {
        let verifier = plan.prepare_projection(root, &nonce, layout, input)?;
        assert_eq!(verifier.projected_words(), 0);
        verifier.verify(&cert.statement, &cert.proof)?;
    }
    for (bad, reason) in [
        ("$boundary 65535 0", "overflow"),
        ("$boundary 1 65536", "width"),
        ("$boundary 3 4", "incorrect lt"),
        ("$boundary 03 5", "noncanonical"),
        ("$boundary 3 5 0", "extra"),
    ] {
        let err = plan
            .prepare_projection(root, &nonce, layout, bad)
            .err()
            .unwrap();
        assert!(err.contains(reason), "{err}");
    }
    for bad in ["$values 3 4 4", "$values 3 3 4"] {
        let pin = plan.record(bad)?.root(&nonce);
        assert!(plan.prepare_projection(pin, &nonce, layout, bad).is_err());
    }
    // Expanded full inputs sample the addition instead of checking it here.
    let bad = "$values 3 3 4";
    let pin = plan.record(bad)?.root(&nonce);
    plan.prepare_projection(pin, &nonce, Layout::Expanded, bad)?;
    Ok(())
}

#[test]
fn same_shape_does_not_authorize_other_addresses() -> Result<(), String> {
    // A zero factor keeps every recorded integer unchanged when the other
    // operand moves. The active support and the first column still change.
    let source = "NO-NAT-1 16\nv\nv\nv\nv\nv\nmul 0 1 3\nadd 3 1 4\neq 3 3\nlt 0 2\n";
    let a = Plan::parse(source)?;
    let b = Plan::parse(&source.replace("mul 0", "mul 2"))?;
    let nonce = [41; 32];
    let full = "$values 5 0 11 0 0";
    let compact = a.boundary(full)?;
    assert_eq!(compact, b.boundary(full)?);
    let left = a.record(full)?.root(&nonce);
    let right = b.record(full)?.root(&nonce);
    assert_ne!(left, right);
    for layout in [Layout::Expanded, Layout::Residual] {
        let first = a
            .record(full)?
            .prove_with_layout(left, &nonce, layout, Producer::Horner)?;
        let second = b
            .record(full)?
            .prove_with_layout(right, &nonce, layout, Producer::Horner)?;
        for input in [full, &compact] {
            let old = a.prepare_projection(left, &nonce, layout, input)?;
            let new = b.prepare_projection(right, &nonce, layout, input)?;
            assert_eq!(old.projected_words(), new.projected_words());
            assert!(b.prepare_projection(left, &nonce, layout, input).is_err());
            old.verify(&first.statement, &first.proof)?;
            new.verify(&second.statement, &second.proof)?;
            assert!(old.verify(&second.statement, &second.proof).is_err());
            assert!(new.verify(&first.statement, &first.proof).is_err());

            // Wire 2 in a reaches only the last comparison. Pin the actual
            // bad words so neither the digest nor a changed row can reject.
            let bad = "$values 5 0 5 0 0";
            let bad_pin = a.record(bad)?.root(&nonce);
            let changed = if input == full {
                bad
            } else {
                "$boundary 5 0 5"
            };
            let error = a
                .prepare_projection(bad_pin, &nonce, layout, changed)
                .err()
                .unwrap();
            assert!(error.contains("incorrect lt"), "{error}");
            old.verify(&first.statement, &first.proof)?;
        }
    }
    Ok(())
}
