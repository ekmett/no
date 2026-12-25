//! A previous assignment affects exact checking costs only. Every
//! successful revision produces the ordinary proof for its own root.
use no_proof::{verify_fri, Layout, Plan, Producer};

#[test]
fn revisions_follow_the_complete_observations() -> Result<(), String> {
    // t = x+y, p = t*t, u = t+1. A change to x and y can preserve
    // the intermediate t. The last input is unused but still committed.
    let src = "NO-NAT-1 16\nv\nv\nv\nv\nk 1\nv\nv\n\
        add 0 1 2\nmul 2 2 3\nadd 2 4 5\nle 0 1\nlt 5 3\n";
    let plan = Plan::parse(src)?;
    let mut session = plan.prover()?;
    let a = "$values 2 5 7 49 8 90";
    let b = "$values 3 4 7 49 8 90";
    let c = "$values 3 4 7 49 8 91";
    let d = "$values 4 5 9 81 10 91";
    for (index, (full, compact, reused)) in [
        (a, false, 0),
        (a, true, 5),
        (b, true, 3),
        (c, false, 5),
        (d, true, 0),
        (d, false, 5),
        ("$values 04 5 09 81 10 91", false, 5),
    ]
    .into_iter()
    .enumerate()
    {
        let nonce = [index as u8; 32];
        let root = plan.record(full)?.root(&nonce);
        let layout = if index % 2 == 0 {
            Layout::Expanded
        } else {
            Layout::Residual
        };
        let input = if compact {
            plan.boundary(full)?
        } else {
            full.into()
        };
        let proof = session.prove(root, &nonce, layout, &input)?;
        let expected =
            plan.record(full)?
                .prove_with_layout(root, &nonce, layout, Producer::Horner)?;
        assert_eq!(proof.statement, expected.statement);
        assert_eq!(proof.proof, expected.proof);
        assert_eq!(session.exact_reused(), reused);
        verify_fri(
            root,
            &proof.statement,
            &proof.proof,
            Some((plan.record(&input)?, &nonce)),
        )?;
    }
    Ok(())
}

#[test]
fn failure_does_not_publish_a_revision() -> Result<(), String> {
    let src = "NO-NAT-1 16\nv\nv\nv\nv\nv\nadd 0 1 2\nmul 2 2 3\nlt 0 1\n";
    let p = Plan::parse(src)?;
    let input = "$values 2 3 5 25 0";
    let nonce = [7; 32];
    let pin = p.record(input)?.root(&nonce);
    let mut session = p.prover()?;
    let layout = Layout::Residual;
    let initial = session.prove(pin, &nonce, layout, input)?;
    for wrong in [
        "$values 2 3 6 25 0", // only the claimed addition output changed
        "$values 2 3 5 26 0", // only the product changed
        "$values 3 2 5 25 0", // wrong comparison despite the same sum
    ] {
        let new_pin = p.record(wrong)?.root(&nonce);
        assert!(session.prove(new_pin, &nonce, layout, wrong).is_err());
    }
    let bad_product = p.record("$values 2 3 5 26 0")?.root(&nonce);
    let reason = session
        .prove(bad_product, &nonce, layout, "$boundary 2 3 26 0")
        .err()
        .unwrap();
    assert!(reason.contains("incorrect mul"));
    for wrong in [
        "$values 2 3 5 25 1",        // unused, still changes the root
        "$boundary 2 4 36 0",        // valid different opening
        "$boundary 65534 65535 1 0", // reconstruction overflow
        "$boundary 02 3 25 0",
        "$boundary 2 3 25 0 0",
        "$values 2 3 5 25 65536",
        "$values 2 3 5 25",
    ] {
        assert!(session.prove(pin, &nonce, layout, wrong).is_err());
    }
    let other = Plan::parse(&src.replace("lt 0 1", "le 0 1"))?;
    assert!(other.prover()?.prove(pin, &nonce, layout, input).is_err());
    assert!(session.prove(pin, &[4; 32], layout, input).is_err());
    let again = session.prove(pin, &nonce, layout, input)?;
    assert_eq!(initial.proof, again.proof);
    assert_eq!(session.exact_reused(), 3);
    assert_eq!(session.parsed_words(), 0);
    Ok(())
}

#[test]
fn only_missing_results_can_be_reconstructed() -> Result<(), String> {
    // Declare the final sum first. A comparison before the middle sum
    // keeps its result supplied, even in the compact encoding.
    let plan = Plan::parse(
        "NO-NAT-1 16\nv\nv\nk 257\nv\nv\n\
        mul 2 3 1\nlt 1 4\nadd 1 3 4\nadd 4 3 0\nle 1 0\n",
    )?;
    let nonce = [31; 32];
    let layout = Layout::Residual;
    let mut session = plan.prover()?;
    let valid = "$values 777 771 3 774";
    let compact = "$boundary 3 774";
    let pin = plan.record(valid)?.root(&nonce);
    assert_eq!(plan.boundary(valid)?, compact);
    let reference = plan.record(valid)?.prove(pin, &nonce, Producer::Horner)?;
    for (text, supplied, reason) in [
        (
            "$values 777 772 3 774",
            "$values 777 772 3 774",
            "incorrect mul",
        ),
        ("$boundary 3 775", "$values 778 771 3 775", "incorrect add"),
        ("$boundary 256 0", "$values 0 0 256 0", "overflow"),
    ] {
        let proof = session.prove(pin, &nonce, layout, compact)?;
        assert_eq!(proof.statement, reference.statement);
        assert_eq!(proof.proof, reference.proof);
        let bad = plan.record(supplied)?.root(&nonce);
        let direct = plan
            .record(text)
            .and_then(|record| record.prove(bad, &nonce, Producer::Tape { stats: false }));
        let revised = session.prove(bad, &nonce, layout, text);
        let error = direct.err().unwrap();
        assert!(error.contains(reason), "{error}");
        assert_eq!(revised.err().unwrap(), error);
    }
    session.prove(pin, &nonce, layout, compact)?;
    assert_eq!(session.exact_reused(), 5);
    Ok(())
}
