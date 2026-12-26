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
