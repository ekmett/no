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
#[ignore = "full 2^18-row padded prover and verifier"]
fn padded_packet() {
    independent_reader("padded");
}

#[test]
fn unsupported_projection() -> Result<(), String> {
    let source = Plan::parse("NO-NAT-1 512\nv\nv\nmul 0 0 1\neq 1 1\n")?;
    assert!(source.compile_ring()?.retained()?.divisor_cap()? > 0);
    for mode in [Mode::Plain, Mode::Padded] {
        let error = gold::prove(&source, mode, "$values 3 9").unwrap_err();
        assert!(error.contains("divisor cap"));
        assert_eq!(gold::verify(&source, mode, &[]).unwrap_err(), error);
    }
    Ok(())
}
