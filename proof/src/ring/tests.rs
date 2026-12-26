use super::*;
use std::{fs, process::Command};

#[test]
fn exact_comparisons() -> Result<(), String> {
    // The first disequality names the larger wire ID first. Both
    // orientations and both signs must agree on the same public layout.
    let p = Plan::parse("NO-NAT-1 16\nv\nv\nne 1 0\nne 0 1\n")?;
    let ring = p.compile_ring()?;
    for (record, expected) in [
        ("$values 9 2", [9, 2, 0, 1, 7, 0, 9, 7, 6]),
        ("$values 2 9", [2, 9, 0, 1, 0, 7, 9, 7, 6]),
    ] {
        let packed = ring.pack(record)?;
        assert_eq!(ring.retained()?.reconstruct(&packed)?, expected);
    }
    for bad in ["$values 3 3", "$values 3 65536", "$values 2 3\n$values 3 2"] {
        assert!(ring.pack(bad).is_err());
    }
    // Merely satisfying the additions with positive slacks does not work.
    assert!(ring.retained()?.pack("$values 3 3 1 1 4 2 1").is_err());

    let p = Plan::parse("NO-NAT-1 16\nv\nv\nle 1 0\nle 0 1\neq 0 1\n")?;
    let ring = p.compile_ring()?;
    assert_eq!(ring.plan().gates, [Gate::Eq([1, 0]), Gate::Eq([0, 1])]);
    assert!(ring.pack("$values 1 2").is_err());
    assert!(ring.pack("$values 2 2").is_ok());
    Ok(())
}

#[test]
fn expanded_limits() -> Result<(), String> {
    // Each source fits. Only lowering exceeds a wire, gate or text limit.
    for text in [
        format!("NO-NAT-1 16\n{}lt 0 1\n", "v\n".repeat(MAX_WIRES - 3)),
        format!(
            "NO-NAT-1 16\nv\nv\nlt 0 1\n{}",
            "eq 0 0\n".repeat(MAX_GATES - 1)
        ),
        {
            let base = format!("NO-NAT-1 16\n{}ne 0 1\n", "v\n".repeat(1001));
            let row = "mul 1000 1000 1000\n";
            let rows = (MAX_PLAN_BYTES - base.len()) / row.len();
            base + &row.repeat(rows)
        },
    ] {
        assert!(Plan::parse(&text)?.compile_ring().is_err());
    }
    Ok(())
}

// Print from the actual reconstructed payload, omitting only literal slots.
// The independent decimal printer is a dev dependency.
fn values(ring: &RingPlan<'_>, packed: &[u8]) -> Result<String, String> {
    let retained = ring.retained()?;
    let words = retained.reconstruct(packed)?;
    let mut text = String::from("$values");
    for (slot, digits) in ring
        .plan()
        .wires
        .iter()
        .zip(words.chunks_exact(retained.limbs()))
    {
        if slot.is_none() {
            let limbs = digits
                .chunks(2)
                .map(|pair| {
                    u32::from(pair[0]) | (u32::from(pair.get(1).copied().unwrap_or(0)) << 16)
                })
                .collect();
            write!(text, " {}", no_numbers::decimal_limbs(limbs)).unwrap();
        }
    }
    text.push('\n');
    Ok(text)
}

// FULL CI builds no and no-lean before selecting this law by exact name.
#[test]
#[ignore = "compare compiled plans and retained assignments with no-lean"]
fn compare_lean() -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!("no-ring-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let plan = dir.join("plan");
    let input = dir.join("input");
    let lean = "../formal/.lake/build/bin/no-lean";
    let compare = |source: &str, records: &[&str]| -> Result<(), String> {
        fs::write(&plan, source).unwrap();
        let p = Plan::parse(source)?;
        let ring = p.compile_ring()?;
        let expected = Command::new(lean)
            .arg("--ring-plan")
            .arg(&plan)
            .output()
            .unwrap();
        assert!(expected.status.success(), "{expected:?}");
        let compiled = ring.plan();
        let extra = compiled.wires.len() - p.wires.len() - 2;
        assert_eq!(
            render(&p, extra, &compiled.gates)?.as_bytes(),
            expected.stdout
        );
        assert_eq!(
            compiled.digest(),
            *blake3::hash(&expected.stdout).as_bytes()
        );
        for record in records {
            fs::write(&input, record).unwrap();
            let out = Command::new(lean)
                .arg("--ring-values")
                .arg(&plan)
                .arg(&input)
                .output()
                .unwrap();
            match ring.pack(record) {
                Ok(bytes) => {
                    assert!(out.status.success(), "{out:?}");
                    assert_eq!(values(&ring, &bytes)?.as_bytes(), out.stdout);
                }
                Err(_) => assert_eq!(out.status.code(), Some(1), "{out:?}"),
            }
        }
        Ok(())
    };
    let exported = Command::new("../target/release/no")
        .args(["--air", "256", "../examples/pythagoras.no"])
        .output()
        .unwrap();
    assert!(exported.status.success(), "{exported:?}");
    let triangle = String::from_utf8(exported.stdout).unwrap();
    compare(
        &triangle,
        &[
            "$values 7 24 625 49 576 625",
            "$values 15 20 625 225 400 625",
        ],
    )?;
    let source = Plan::parse(&triangle)?;
    let ring = source.compile_ring()?;
    let layout = ring.retained()?;
    assert_eq!(layout.payload_bytes(), 10);
    assert_eq!(
        layout.coordinates().collect::<Vec<_>>(),
        [
            (6, 2),
            (7, 2),
            (11, 1),
            (12, 1),
            (13, 1),
            (14, 1),
            (15, 1),
            (16, 1)
        ]
    );
    assert_eq!(
        layout.residual_gates().collect::<Vec<_>>(),
        [1, 3, 4, 5, 7, 8, 10]
    );
    assert!(ring.pack("$values 7 24 625 48 576 625").is_err());

    let records = ["$values 2 2", "$values 2 9", "$values 9 2"];
    for facts in [
        "le 1 0\nle 0 1\n",
        "ne 0 1\nle 1 0\n",
        "lt 1 1\n",
        "le 1 0\nne 0 1\nle 0 1\n",
        "ne 0 0\n",
        "le 0 0\n",
    ] {
        compare(&format!("NO-NAT-1 16\nv\nv\n{facts}"), &records)?;
    }
    compare(
        "NO-NAT-1 16\nv\nv\nne 1 0\nv\nmul 0 1 2\nne 0 1\nmul 0 1 2\n",
        &["$values 2 3 6", "$values 2 3 7"],
    )?;
    compare(
        "NO-NAT-1 32\nv\nk 0000\nk 0007\nne 0 1\nlt 0 2\n",
        &["$values 0001", "$values 0", "$values 7"],
    )?;
    let max = no_numbers::decimal_limbs(vec![u32::MAX; 16]);
    let mut limbs = vec![0; 16];
    limbs[15] = 1 << 31;
    let high = no_numbers::decimal_limbs(limbs);
    for op in ["ne", "lt"] {
        compare(
            &format!("NO-NAT-1 512\nv\nv\n{op} 0 1\n"),
            &[
                &format!("$values 0 {max}"),
                &format!("$values {max} 0"),
                &format!("$values 0 {high}"),
                &format!("$values {high} 0"),
            ],
        )?;
    }
    compare_signed(&dir)?;
    fs::remove_dir_all(dir).unwrap();
    Ok(())
}

fn compare_signed(dir: &std::path::Path) -> Result<(), String> {
    let output = Command::new("lake")
        .current_dir("../formal")
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "SignedRetainedCases.lean",
        ])
        .arg(dir)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    for name in ["negative", "positive", "guards"] {
        let read = |ext: &str| fs::read_to_string(dir.join(format!("{name}.{ext}"))).unwrap();
        let source = Plan::parse(&read("air"))?;
        let ring = source.compile_ring()?;
        let compiled = ring.plan();
        let extra = compiled.wires.len() - source.wires.len() - 2;
        assert_eq!(render(&source, extra, &compiled.gates)?, read("ring"));
        let mut payload = ring.pack(&read("middle"))?;
        assert_eq!(
            payload,
            fs::read(dir.join(format!("{name}.bytes"))).unwrap()
        );
        let full = values(&ring, &payload)?;
        assert_eq!(full, read("values"));
        assert_eq!(compiled.boundary(&full)?, read("compact"));
        let layout = ring.retained()?;
        if name == "guards" {
            let plain = compiled.retained(crate::RetainedWidths::Derived)?;
            assert!(payload.len() < plain.payload_bytes());
            assert!(layout.residual_gates().count() <= plain.residual_gates().count());
        }
        payload[0] ^= 1;
        assert!(layout.reconstruct(&payload).is_err());
    }
    assert_ne!(
        fs::read(dir.join("negative.bytes")).unwrap(),
        fs::read(dir.join("positive.bytes")).unwrap()
    );
    Ok(())
}
