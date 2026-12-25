//! Changing the checked reference assignment must not change the proof.
use no_proof::{verify_fri, Layout, Plan, Producer};

#[test]
fn transport_across_shared_products() -> Result<(), String> {
    // s = x + y, p = s * y, r = p^2, t = r + p. Keep the repeated
    // product as an obligation. Changing both factors needs the cross term.
    let plan = Plan::parse(
        "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\nadd 0 1 2\nmul 2 1 3\n\
         mul 3 3 4\nadd 4 3 5\nmul 2 1 3\nle 0 1\n",
    )?;
    let left = "$values 2 3 5 15 225 240";
    let right = "$values 7 9 16 144 20736 20880";
    // Both inputs change. The first edit preserves the shared sum and
    // changes its product. The second preserves the product and square
    // but changes their operand columns.
    let same_sum = "$values 8 8 16 128 16384 16512";
    let same_product = "$values 0 12 12 144 20736 20880";
    let nonce = [71; 32];
    let pin = plan.record(right)?.root(&nonce);
    let old = plan.boundary(left)?;
    let new = plan.boundary(right)?;
    for layout in [Layout::Expanded, Layout::Residual] {
        let reference =
            plan.record(right)?
                .prove_with_layout(pin, &nonce, layout, Producer::Horner)?;
        let direct = plan.record(&new)?.prove_with_layout(
            pin,
            &nonce,
            layout,
            Producer::Tape { stats: false },
        )?;
        assert_eq!(reference.statement, direct.statement);
        assert_eq!(reference.proof, direct.proof);
        for (base, current, changed) in [
            (left, right, 2),
            (&old, &new, 2),
            (right, &new, 0),
            (same_sum, right, 2),
            (same_product, right, 0),
        ] {
            let proof =
                plan.record(current)?
                    .prove_from(pin, &nonce, layout, plan.record(base)?)?;
            assert_eq!(proof.statement, reference.statement);
            assert_eq!(proof.proof, reference.proof);
            assert!(
                proof
                    .stats
                    .as_ref()
                    .unwrap()
                    .contains(&format!("delta_products={changed} ")),
                "{base}"
            );
            verify_fri(
                pin,
                &proof.statement,
                &proof.proof,
                Some((plan.record(current)?, &nonce)),
            )?;
        }
    }
    // Neither endpoint gets to skip a gate. The third record has correct
    // arithmetic but fails the final comparison.
    for invalid in [
        "$values 2 3 5 15 224 239",
        "$values 5 7 12 83 6889 6972",
        "$values 3 2 5 10 100 110",
    ] {
        assert!(plan
            .record(right)?
            .prove_from(pin, &nonce, Layout::Residual, plan.record(invalid)?)
            .is_err());
        let bad = plan.record(invalid)?;
        assert!(bad
            .prove_from(
                plan.record(invalid)?.root(&nonce),
                &nonce,
                Layout::Residual,
                plan.record(left)?
            )
            .is_err());
    }
    let other = Plan::parse("NO-NAT-1 16\nv\nv\nv\nv\nv\nv\nlt 0 1\n")?;
    assert!(plan
        .record(right)?
        .prove_from(pin, &nonce, Layout::Residual, other.record(left)?)
        .is_err());
    Ok(())
}

#[test]
fn products_are_recovered_before_their_rows_are_opened() -> Result<(), String> {
    // Output 0 blocks the hash until the last product. Output 4 was
    // read by a comparison before its multiplication and must be sent.
    let plan = Plan::parse(
        "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\n\
         mul 1 3 2\nlt 1 4\nmul 2 2 4\nmul 2 4 0\nmul 1 3 2\n",
    )?;
    let full = "$values 216 2 6 3 36 77";
    let short = plan.boundary(full)?;
    assert_eq!(short, "$boundary 2 3 36 77");
    for wrong in [
        "$boundary 216 2 6 3 36 77", // superseded product-bearing format
        "$boundary 2 3 35 77",       // bad supplied square
        "$boundary 2 3 77",          // missing a claimed value
        "$boundary 256 256 1 77",    // first product overflows
        "$boundary 7 7 2401 77",     // last product overflows
    ] {
        assert!(plan.record(wrong).is_err(), "{wrong}");
    }
    assert!(plan.boundary("$values 216 2 7 3 36 77").is_err());
    for nonce in [[17; 32], [42; 32]] {
        let root = plan.record(full)?.root(&nonce);
        assert_eq!(plan.record(&short)?.root(&nonce), root);
        for layout in [Layout::Expanded, Layout::Residual] {
            let reference =
                plan.record(full)?
                    .prove_with_layout(root, &nonce, layout, Producer::Horner)?;
            let tape = plan.record(&short)?.prove_with_layout(
                root,
                &nonce,
                layout,
                Producer::Tape { stats: true },
            )?;
            assert_eq!(reference.statement, tape.statement);
            assert_eq!(reference.proof, tape.proof);
            let stats = tape.stats.unwrap();
            assert!(stats.contains("ring_rows=4 "));
            assert!(stats.contains("tape_slots=6 "));
            verify_fri(
                root,
                &tape.statement,
                &tape.proof,
                Some((plan.record(&short)?, &nonce)),
            )?;
        }
    }
    Ok(())
}
