use no_proof::Plan;

#[test]
fn changed_products_pull_back_to_their_shared_inputs() -> Result<(), String> {
    let plan =
        Plan::parse("NO-NAT-1 16\nv\nv\nv\nv\nv\nmul 0 1 2\nmul 2 2 3\nadd 2 3 4\nlt 2 3\n")?;
    let a = "$values 2 3 6 36 42";
    let b = "$values 5 7 35 1225 1260";
    let revisions = format!("{a}\n{b}\n{b}");
    let checked = plan.replay(&revisions, None)?;
    let audited = plan.audit_delta(&revisions)?;
    let rows: Vec<_> = audited.lines().collect();
    assert_eq!(rows.len(), 3);
    for (row, reference) in rows.iter().zip(checked.lines()) {
        assert!(row.starts_with(reference));
    }
    assert!(!rows[0].contains("delta="));
    assert!(rows[1].contains("delta_inputs=2 "));
    assert!(rows[1].contains("delta_products=2 "));
    assert!(rows[1].contains("delta_direct_reads=5 "));
    assert!(rows[2].contains(&format!("delta=0x{:064x} ", 0)));
    assert!(rows[2].contains("delta_inputs=0 "));
    assert!(rows[2].contains("delta_direct_reads=0 "));
    assert!(rows[2].contains("delta_pullback_reads=0"));
    assert!(plan.audit_delta(a).is_err());
    assert!(plan
        .audit_delta(&format!("{a}\n$values 5 7 35 1225 1261"))
        .is_err());
    assert!(plan
        .audit_delta(&format!("{a}\n$values 1 1 1 1 2"))
        .is_err());
    Ok(())
}
