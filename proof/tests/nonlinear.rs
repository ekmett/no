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
    let right = "$values 5 7 12 84 7056 7140";
    let nonce = [71; 32];
    let pin = plan.record(right)?.root(&nonce);
    let old = plan.boundary(left)?;
    let new = plan.boundary(right)?;
    for layout in [Layout::Expanded, Layout::Residual] {
        let reference =
            plan.record(right)?
                .prove_with_layout(pin, &nonce, layout, Producer::Horner)?;
        for (base, current) in [(left, right), (&old, &new), (right, &new)] {
            let proof =
                plan.record(current)?
                    .prove_from(pin, &nonce, layout, plan.record(base)?)?;
            assert_eq!(proof.statement, reference.statement);
            assert_eq!(proof.proof, reference.proof);
            assert!(proof.stats.as_ref().unwrap().contains("delta_products=2 "));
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
