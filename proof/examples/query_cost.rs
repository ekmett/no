//! Full CPU proofs from compact openings. See PERFORMANCE.md for measurements.
#[path = "../bench/products.rs"]
mod products;
use no_proof::{verify_fri, Layout, Plan, Producer};
use std::time::Instant;

fn measure(case: &str, (source, full): (String, String), reps: usize) -> Result<(), String> {
    let nonce = [37; 32];
    let plan = Plan::parse(&source)?;
    let compact = plan.boundary(&full)? + "\n";
    let pin = plan.record(&full)?.root(&nonce);
    for layout in [Layout::Residual, Layout::Expanded] {
        let control =
            plan.record(&full)?
                .prove_with_layout(pin, &nonce, layout, Producer::Horner)?;
        let mut samples = Vec::new();
        for i in 0..=reps {
            let start = Instant::now();
            let proof = plan.opening(&compact)?.prove(
                pin,
                &nonce,
                layout,
                Producer::Tape { stats: false },
            )?;
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(proof.statement, control.statement);
            assert!(proof.proof == control.proof);
            let start = Instant::now();
            verify_fri(
                pin,
                &proof.statement,
                &proof.proof,
                Some((plan.record(&full)?, &nonce)),
            )?;
            let linked = start.elapsed().as_nanos();
            let start = Instant::now();
            verify_fri(pin, &proof.statement, &proof.proof, None)?;
            let sampled = start.elapsed().as_nanos();
            if i > 0 {
                samples.push([elapsed, linked, sampled]);
            }
        }
        print!("{case},{layout:?},{}", control.proof.len());
        for column in 0..3 {
            samples.sort_unstable_by_key(|row| row[column]);
            print!(",{}", samples[reps / 2][column]);
        }
        println!();
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let reps: usize = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "5".into())
        .parse()
        .map_err(|_| "invalid repeat count")?;
    if reps.is_multiple_of(2) {
        return Err("expected an odd repeat count".into());
    }
    println!("case,layout,proof_bytes,prove_ns,linked_ns,sampled_ns");
    measure(
        "affine",
        (
            "NO-NAT-1 16\nv\nv\nadd 0 0 1\n".into(),
            "$values 3 6\n".into(),
        ),
        reps,
    )?;
    for side in [1, 5, 16, 32, 64, 96] {
        measure(&format!("products-{side}"), products::instance(side), reps)?;
    }
    for (case, gates, count) in [
        ("squares", "mul 0 0 1\n", 4096),
        ("mixed", "mul 0 0 1\neq 1 1\n", 2048),
    ] {
        let source = format!("NO-NAT-1 16\nv\nv\n{}", gates.repeat(count));
        measure(case, (source, "$values 2 4\n".into()), reps)?;
    }
    Ok(())
}
