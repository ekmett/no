#![cfg(feature = "experimental-gold")]

use no_proof::{
    gold::{self, Mode},
    Plan,
};
use std::{
    fs,
    path::PathBuf,
    process::{self, Command},
};

const TRIANGLE: &str =
    "NO-NAT-1 256\nv\nv\nk 25\nk 1\nk 24\nle 3 0\nle 0 4\nle 3 1\nle 1 4\nlt 0 1\n\
    v\nmul 2 2 5\nv\nmul 0 0 6\nv\nmul 1 1 7\nv\nadd 6 7 8\neq 8 5\n";

struct Directory(PathBuf);
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn independent_reader(mode: &str) {
    let dir = std::env::temp_dir().join(format!("no-gold-{mode}-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    let dir = Directory(dir);
    let run = |args: &[&str], success: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_no-gold"))
            .args(args)
            .current_dir(&dir.0)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(if success { 0 } else { 1 }),
            "{args:?} {out:?}"
        );
        assert!(out.stdout.is_empty() != success);
        assert_eq!(out.stderr.is_empty(), success);
    };
    let plan = dir.0.join("plan");
    let private = dir.0.join("values");
    let file = dir.0.join("proof");
    let prove = ["prove", mode, "plan", "values", "proof"];
    let verify = ["verify", mode, "plan", "proof"];
    fs::write(&plan, TRIANGLE).unwrap();
    fs::write(&private, "$values 7 23 625 49 576 625\n").unwrap();
    run(&prove, false);
    assert!(!file.exists());
    fs::write(&private, "$values 7 24 625 49 576 625\n").unwrap();
    run(&prove, true);
    let mut proof = fs::read(&file).unwrap();
    if mode == "plain" {
        run(&prove, false);
        assert_eq!(proof, fs::read(&file).unwrap());
    }
    // Launch a separate verifier with no values file or input stream.
    fs::remove_file(private).unwrap();
    run(&verify, true);
    let other = if mode == "plain" { "padded" } else { "plain" };
    run(&["verify", other, "plan", "proof"], false);
    fs::write(&plan, TRIANGLE.replace("k 25", "k 025")).unwrap();
    run(&verify, false);
    fs::write(&plan, TRIANGLE).unwrap();
    let n = proof.len();
    for i in [0, n / 2, n - 1] {
        proof[i] ^= 1;
        fs::write(&file, &proof).unwrap();
        run(&verify, false);
        proof[i] ^= 1;
    }
    fs::write(&file, &proof[..n - 1]).unwrap();
    run(&verify, false);
    proof.push(0);
    fs::write(&file, &proof).unwrap();
    run(&verify, false);
}

#[test]
fn plain_packet() {
    independent_reader("plain");
}

#[test]
fn padded_packet() {
    independent_reader("padded");
}

fn frames(mut proof: &[u8], count: usize) -> Vec<&[u8]> {
    let mut frames = Vec::new();
    for _ in 0..count {
        let len = u32::from_le_bytes(proof[..4].try_into().unwrap()) as usize;
        assert!(len <= gold::MAX_PROOF_BYTES);
        let (frame, tail) = proof.split_at(4 + len);
        assert!(frame[4..].starts_with(b"NO-GOLD-EXPERIMENT-1\0"));
        frames.push(frame);
        proof = tail;
    }
    assert!(proof.is_empty());
    frames
}

#[test]
fn plain_distinct_fields_and_one_root() -> Result<(), String> {
    let plan = Plan::parse("NO-NAT-1 256\nv\nv\neq 0 1\n")?;
    assert_eq!(plan.compile_ring()?.retained()?.divisor_cap()?, 1);
    let make = |record| gold::prove(&plan, Mode::Plain, record);
    assert!(make("$values 1 2").is_err());
    let a = make("$values 1 1")?;
    let b = make("$values 2 2")?;
    let check = |data: &[u8]| gold::verify(&plan, Mode::Plain, data);
    check(&a)?;
    check(&b)?;
    let a = frames(&a, 2);
    let b = frames(&b, 2);
    // Both inputs are valid. An independently checked field from another
    // assignment still cannot be used as the second projection.
    assert!(check(&[a[0], b[1]].concat())
        .unwrap_err()
        .contains("early root"));
    assert!(check(&[a[0], a[0]].concat())
        .unwrap_err()
        .contains("repeated"));
    check(&[a[1], a[0]].concat())?;
    assert!(check(&a[0][4..]).is_err());
    assert!(check(a[0]).is_err());
    assert!(check(&[a[0], a[1], a[0]].concat()).is_err());
    for len in [0, gold::MAX_PROOF_BYTES as u32 + 1, u32::MAX] {
        assert!(check(&len.to_le_bytes()).unwrap_err().contains("length"));
    }
    Ok(())
}

#[test]
fn wide_product_requires_all_projections() -> Result<(), String> {
    // Distinct operands can each span the header when the other is zero.
    let source = Plan::parse("NO-NAT-1 512\nv\nv\nv\nmul 0 1 2\neq 2 2\n")?;
    let cap = source.compile_ring()?.retained()?.divisor_cap()? as usize;
    assert!(cap > 0);
    let error = gold::prove(&source, Mode::Padded, "$values 3 5 15").unwrap_err();
    assert!(error.contains("divisor cap"));
    assert_eq!(gold::verify(&source, Mode::Padded, &[]).unwrap_err(), error);
    let proof = gold::prove(&source, Mode::Plain, "$values 3 5 15")?;
    let check = |data: &[u8]| gold::verify(&source, Mode::Plain, data);
    check(&proof)?;
    let all = frames(&proof, cap + 1);
    assert!(check(&all[..cap].concat()).is_err());
    assert!(check(&proof[..proof.len() - 1]).is_err());
    assert!(check(&all[0][4..]).is_err());
    let other = Plan::parse("NO-NAT-1 512\nv\nv\nv\nmul 0 1 2\neq 0 0\n")?;
    assert!(gold::verify(&other, Mode::Plain, &proof).is_err());
    Ok(())
}

#[test]
fn canonical_versions_and_layouts() -> Result<(), String> {
    let cases = [
        // No active row or retained byte. The keys still occupy one row.
        ("NO-NAT-1 16\nk 1\nv\nadd 0 0 1\n","$values 2"),
        // A zero-width variable and duplicate equalities.
        ("NO-NAT-1 16\nk 0\nv\neq 0 1\neq 0 1\n","$values 0"),
        // Omitted scale and addition, nonlinear cut and comparison scratch.
        ("NO-NAT-1 32\nk 3\nv\nv\nv\nv\nv\nmul 0 1 2\nadd 2 0 3\nmul 3 1 4\neq 4 5\neq 3 3\nlt 1 4\n","$values 7 21 24 168 168"),
    ];
    for (text, values) in cases {
        let source = Plan::parse(text)?;
        for (mode, version) in [(Mode::Plain, b'1'), (Mode::Padded, b'3')] {
            let mut packet = gold::prove(&source, mode, values)?;
            gold::verify(&source, mode, &packet)?;
            let index = b"NO-GOLD-EXPERIMENT-".len();
            assert_eq!(packet[index], version);
            packet[index] = if version == b'1' { b'3' } else { b'1' };
            let error = gold::verify(&source, mode, &packet).unwrap_err();
            assert!(error.contains("version"));
        }
    }
    Ok(())
}

#[test]
fn padded_uses_original_plan_bytes() -> Result<(), String> {
    use no_proof::GoldAdmission;
    let text = "NO-NAT-1 512\nv\nv\nv\nmul 0 1 2\nlt 1 2\n";
    let plan = Plan::parse(text)?;
    assert!(plan.compile_ring()?.retained()?.divisor_cap()? > 0);
    let input = GoldAdmission::new(Mode::Padded, text)?;
    assert!(input.prove("$values 2 3 5").is_err());
    assert!(input.prove("$values 1 3 3").is_err());
    let proof = input.prove("$values 2 3 6")?;
    input.verify_reader(proof.as_slice())?;

    // The same equations with different source bytes are a different
    // public statement. The direct packet reader still requires cap zero.
    let changed = GoldAdmission::new(Mode::Padded, text.trim_end())?;
    assert!(changed.verify_reader(proof.as_slice()).is_err());
    assert!(gold::verify(&plan, Mode::Padded, &proof).is_err());
    assert!(GoldAdmission::new(Mode::Plain, text)?
        .verify_reader(proof.as_slice())
        .is_err());
    Ok(())
}
