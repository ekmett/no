use super::*;
use crate::opening::full_line;

fn ones(n: usize) -> String {
    let mut limbs = vec![u32::MAX; n.div_ceil(32)];
    if !n.is_multiple_of(32) {
        *limbs.last_mut().unwrap() = (1 << (n % 32)) - 1;
    }
    no_numbers::decimal_limbs(limbs)
}

#[test]
fn full_products() -> Result<(), String> {
    for w in (16..=512).step_by(16) {
        let text = format!("NO-NAT-1 {w}\nv\nv\nv\nmul 0 1 2\n");
        let p = Plan::parse(&text)?;
        let ring = p.compile_ring()?;
        let q = Lowered::build(ring.plan(), text.as_bytes())?;
        // (2^(w/2)-1)(2^(w/2)+1) uses the last permitted bit.
        let mut y = vec![0u32; w / 64 + 1];
        y[0] = 1;
        y[w / 64] |= 1 << (w / 2 % 32);
        let record = format!(
            "$values {} {} {}",
            ones(w / 2),
            no_numbers::decimal_limbs(y),
            ones(w)
        );
        let encoded = q.encoder.encode(w, &ring.lift(&record)?)?;
        let mut words = q.plan.words(full_line(&encoded)?)?;
        q.plan.check_words(&words, |_| true)?;
        assert_eq!(q.plan.compile_ring()?.retained()?.divisor_cap()?, 0);
        if w == 512 {
            for (i, wire) in q.plan.wires.iter().enumerate() {
                if wire.is_none() {
                    words[i][0] ^= 1;
                    assert!(
                        q.plan.check_words(&words, |_| true).is_err(),
                        "free cell {i}"
                    );
                    words[i][0] ^= 1;
                }
            }
        }
    }
    Ok(())
}

#[test]
fn overflow_rejected_by_target() -> Result<(), String> {
    // B^4 * B has a zero low triangle. The second product uses no
    // high pair, but the final carry would escape the top column.
    // The third wraps exactly at 2^512, inside the partial high digit.
    for (x, y) in [(468, 117), (350, 350), (468, 44)] {
        let text = "NO-NAT-1 512\nv\nv\nv\nmul 0 1 2\n";
        let p = Plan::parse(text)?;
        let q = Lowered::build(&p, text.as_bytes())?;
        let mut bogus = vec![0; 3 * 32];
        bogus[x / 16] = 1 << (x % 16);
        bogus[32 + y / 16] = 1 << (y % 16);
        // Deliberately bypass the original record check.
        let encoded = q.encoder.encode(512, &bogus)?;
        assert!(q.plan.compile_ring()?.pack(&encoded).is_err());
    }
    Ok(())
}

#[test]
fn ceiling_and_exact_source() -> Result<(), String> {
    let base = "NO-NAT-1 512\nv\nv\neq 0 1";
    let p = Plan::parse(base)?;
    let one = Lowered::build(&p, base.as_bytes())?;
    let two = Lowered::build(&p, format!("{base}\n").as_bytes())?;
    assert_ne!(one.plan.digest(), two.plan.digest());
    assert_eq!(one.plan.gates, two.plan.gates);
    let full = format!(
        "NO-NAT-1 512\n{}{}",
        "v\n".repeat(400),
        "eq 00000 0\n".repeat(49)
    );
    let wide = Plan::parse(&full)?;
    assert_eq!(
        Lowered::build(&wide, full.as_bytes())?.plan.wires.len(),
        MAX_WIRES
    );
    for src in [
        format!("NO-NAT-1 512\n{}eq 0 0\n", "v\n".repeat(409)),
        format!("NO-NAT-1 512\nv\n{}", "eq 0 0\n".repeat(3276)),
        format!("NO-NAT-1 512\nv\n{}", "eq 0000000 0000000\n".repeat(3270)),
    ] {
        let source = Plan::parse(&src)?;
        source.compile_ring()?;
        assert!(Lowered::build(&source, src.as_bytes()).is_err());
    }
    Ok(())
}

#[test]
fn literal_tail() -> Result<(), String> {
    // An intervening literal, an unused private input, and a literal
    // destination must all keep their addresses.
    let prefix = "NO-NAT-1 512\nv\nk 3\nv\nk 6\n";
    let tail = "k 9\n".repeat(850);
    let build = |suffix: &str| {
        let text = format!("{prefix}mul 0 1 3\n{suffix}");
        let p = Plan::parse(&text)?;
        let q = Lowered::build(&p, text.as_bytes())?;
        Ok::<_, String>((p, q))
    };
    let (p, q) = build(&tail)?;
    let (_, bare) = build("")?;
    assert_eq!(q.plan.gates, bare.plan.gates);
    let ring = p.compile_ring()?;
    let data = q.encoder.encode(p.bits, &ring.lift("$values 2 7")?)?;
    q.plan.compile_ring()?.pack(&data)?;
    assert!(ring.lift("$values 3 7").is_err());
    assert!(ring.lift("$values 2").is_err());
    assert!(build(&format!("{tail}k {}\n", ones(513))).is_err());
    assert!(build(&format!("{tail}v\n")).is_err());
    assert!(build(&format!("{tail}add 0 1 {}\n", p.wires.len() - 1)).is_err());
    let (_, changed) = build(&tail.replacen('9', "8", 1))?;
    assert_ne!(q.plan.digest(), changed.plan.digest());
    // No compaction when the complete layout fits.
    let (_, extra) = build("k 9\n")?;
    assert!(extra.plan.wires.len() >= bare.plan.wires.len() + 512_usize.div_ceil(DIGIT));
    Ok(())
}

#[test]
fn narrow_product_bank() -> Result<(), String> {
    // A positive pinned product bounds both factors, including one
    // that really needs a second digit. A wide suffix is public only.
    let product = ones(121);
    let mut text = format!("NO-NAT-1 256\nk {product}\n");
    let mut values = String::from("$values");
    for i in 0..150 {
        let x = 2 * i + 1;
        writeln!(text, "v\nv\nmul {x} {} 0", x + 1).unwrap();
        write!(values, " 1 {product}").unwrap();
    }
    let wide = format!("k {}\n", ones(256));
    let source = format!("{text}{wide}");
    let p = Plan::parse(&source)?;
    let ring = p.compile_ring()?;
    let q = Lowered::build(ring.plan(), source.as_bytes())?;
    assert_eq!(q.plan.wires[4].as_deref(), Some("2047")); // 128 - 117 bits
    let mut cells = ring.lift(&values)?;
    let encoded = q.encoder.encode(p.bits, &cells)?;
    q.plan.compile_ring()?.pack(&encoded)?;

    // Even a deliberately unchecked word above both digits must fail.
    cells[2 * (p.bits / 16) - 1] = 1;
    assert!(q.encoder.encode(p.bits, &cells).is_err());

    // Unconstrained inputs and wide literals inside the prefix matter.
    for extra in ["v\n".to_owned(), format!("{wide}eq 301 301\n")] {
        let src = format!("{text}{extra}");
        assert!(Lowered::build(&Plan::parse(&src)?, src.as_bytes()).is_err());
    }
    Ok(())
}

#[test]
fn structural_overflow() -> Result<(), String> {
    let small = "NO-NAT-1 256\nk 0\nv\neq 0 1\n";
    for tail in [String::new(), "k 0\n".repeat(1300)] {
        let text = format!("{small}{tail}");
        let q = Lowered::build(&Plan::parse(&text)?, text.as_bytes())?;
        assert_eq!(q.encoder.limbs, 256 / 16);
    }
    let mut text = String::from("NO-NAT-1 256\nk 0\n");
    for i in 1..=700 {
        writeln!(text, "v\neq 0 {i}").unwrap();
    }
    // Forced zeros still need the minimum physical width.
    let q = Lowered::build(&Plan::parse(&text)?, text.as_bytes())?;
    assert_eq!(q.encoder.limbs, 1);
    // Overflowing both limits still leaves room for one digit.
    text.push_str(&"eq 0 1\n".repeat(4100));
    let p = Plan::parse(&text)?;
    let q = Lowered::build(&p, text.as_bytes())?;
    let row = p
        .compile_ring()?
        .lift(&format!("$values{}", " 0".repeat(700)))?;
    q.plan
        .compile_ring()?
        .pack(&q.encoder.encode(p.bits, &row)?)?;
    Ok(())
}

#[test]
fn gate_capacity() -> Result<(), String> {
    let eqs = "eq 0 1\n".repeat(MAX_GATES / 3 + 1);
    for end in ["", "eq 1 2\n"] {
        let text = format!("NO-NAT-1 256\nk 0\nv\nk 1\n{eqs}{end}");
        let p = Plan::parse(&text)?;
        let (slots, gates) = Builder::cost(&p, text.len(), p.wires.len(), 3, 1)?;
        assert!(slots <= MAX_WIRES && gates > MAX_GATES);
        let q = Lowered::build(&p, text.as_bytes())?;
        for x in [0, 1] {
            let valid = x == 0 && end.is_empty();
            let ring = p.compile_ring()?;
            assert_eq!(ring.lift(&format!("$values {x}")).is_ok(), valid);
            // Check the lowered equations independently of the source check.
            let mut cells = vec![0; 3 * (p.bits / 16)];
            cells[p.bits / 16] = x;
            cells[2 * (p.bits / 16)] = 1;
            let encoded = q.encoder.encode(p.bits, &cells)?;
            assert_eq!(q.plan.compile_ring()?.pack(&encoded).is_ok(), valid);
        }
    }
    // A pinned product still needs two digits, too many for these rows.
    let text = format!(
        "NO-NAT-1 256\nv\nv\nk {}\nmul 0 1 2\n{}",
        ones(121),
        "eq 0 1\n".repeat(MAX_GATES / 2)
    );
    assert!(Lowered::build(&Plan::parse(&text)?, text.as_bytes()).is_err());
    Ok(())
}

#[test]
fn rendered_capacity() -> Result<(), String> {
    // Pin a product and equate distinct factors. Public text length can
    // force a shorter prefix, then a smaller width, or remain too large.
    let target = 1u128 << 120;
    let wide = no_numbers::decimal_limbs(vec![0, 0, 0, 0, 0, 0, 0, 1 << 31]);
    for (n, bits, tail, expected) in [
        (
            97,
            256,
            format!("k {wide}\n{}", "k 0\n".repeat(210)),
            Some(256),
        ),
        (103, 256, format!("k {wide}\n"), Some(128)),
        (110, 256, format!("k {wide}\n"), None),
        // Both widths use two digits. Only the top-bound constant shrinks.
        (110, 224, String::new(), Some(128)),
    ] {
        let mut text = format!(
            "NO-NAT-1 {bits}\n{}k {target}\n{tail}mul 0 {n} {}\n",
            "v\n".repeat(n + 1),
            n + 1
        );
        let pairs = (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j)));
        // The last case straddles the byte limit with 5,896 equations.
        let count = if bits == 224 { 5896 } else { n * (n - 1) / 2 };
        for (i, j) in pairs.take(count) {
            writeln!(text, "eq {i} {j}").unwrap();
        }
        let p = Plan::parse(&text)?;
        let ring = p.compile_ring()?;
        let row = ring.lift(&format!("$values{} 1", format!(" {target}").repeat(n)))?;
        let result = Lowered::build(ring.plan(), text.as_bytes());
        if let Some(width) = expected {
            let q = result?;
            assert_eq!(q.encoder.limbs * 16, width);
            q.plan
                .compile_ring()?
                .pack(&q.encoder.encode(p.bits, &row)?)?;
        } else {
            assert!(result.is_err());
        }
    }
    Ok(())
}
