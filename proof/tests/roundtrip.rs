//! Public API law. The statement and every proof byte are invariant
//! under replacing a valid full assignment by its exact boundary.
use no_proof::{verify_fri, Layout, Plan, Producer};

#[test]
fn the_public_plan_determines_both_openings() -> Result<(), String> {
    let plan = Plan::parse("NO-NAT-1 16\nv\nk 3\nv\nadd 0 1 2\nv\nmul 2 2 3\nlt 2 3\n")?;
    let full = "$values 1 4 16";
    let boundary = plan.boundary(full)?;
    let nonce = [3; 32];
    let original = plan.record(full)?;
    let compact = plan.record(&boundary)?;
    let root = original.root(&nonce);
    assert_eq!(compact.root(&nonce), root);
    let tape = compact.prove(root, &nonce, Producer::Tape { stats: false })?;
    let direct = original.prove_with_layout(root, &nonce, Layout::Residual, Producer::Horner)?;
    assert_eq!(tape.statement, direct.statement);
    assert_eq!(tape.proof, direct.proof);
    // Both layouts have the same padded size here. The integer commitment
    // is shared, but each layout must authenticate its own statement.
    let expanded =
        plan.record(full)?
            .prove_with_layout(root, &nonce, Layout::Expanded, Producer::Horner)?;
    for (claim, other) in [(&tape, &expanded), (&expanded, &tape)] {
        assert!(verify_fri(root, &claim.statement, &other.proof, None).is_err());
        for input in [full, &boundary] {
            verify_fri(
                root,
                &claim.statement,
                &claim.proof,
                Some((plan.record(input)?, &nonce)),
            )?;
        }
    }
    assert!(plan.boundary("$values 1 3 16").is_err());
    assert!(plan.boundary("$values 1 4 17").is_err());
    assert!(verify_fri(
        root,
        &tape.statement,
        &tape.proof,
        Some((plan.record(full)?, &[4; 32]))
    )
    .is_err());
    Ok(())
}
