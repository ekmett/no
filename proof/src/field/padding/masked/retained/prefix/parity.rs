//! One public triangle for CombinedPacketCases. Supply actual challenges
//! and disclosed data. Lean checks the arithmetic independently of Rust,
//! starting after the hash draws.
use super::{evaluate, schedule, Check, Hash, E, ZERO};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::fmt::Write;

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(2 * bytes.len());
    for b in bytes {
        write!(out, "{b:02x}").unwrap();
    }
    out
}

// Recover just the selected Proth base for independent primality checking.
fn base(pin: [u8; 32], counter: u32) -> u128 {
    let mut h = Shake256::default();
    h.update(b"No/projection/254/v1");
    h.update(&pin);
    h.update(&counter.to_le_bytes());
    let mut bytes = [0; 32];
    h.finalize_xof().read(&mut bytes);
    u128::from_le_bytes(bytes[16..].try_into().unwrap())
}

pub(in super::super) fn fixture<'a>(
    start: impl Fn() -> Check<'a>,
    body: &[u8],
    proof: &[u8],
    pin: [u8; 32],
    table: Hash,
    (n, point): (usize, E),
    reply: [E; 3],
) -> Result<String, String> {
    let q = start();
    let f = q.f;
    let (_, a, b) = schedule(f, pin, table, point, reply);
    assert_eq!((n, q.bits, q.coins, q.r.len()), (16, 80, 20, 7));
    let mut out = format!(
        "q {}\nbase {}\nbits {}\ncoins {}\nbody {}\n",
        f.decimal_modulus(),
        base(pin, f.attempts - 1),
        q.bits,
        q.coins,
        hex(body),
    );
    let row = |name: &str, xs: &[E]| {
        let mut s = name.to_owned();
        for &x in xs {
            write!(s, " {}", f.decimal(x)).unwrap();
        }
        s.push('\n');
        s
    };
    out += &row("ab", &[a, b]);
    out += &row("reply", &reply);
    out += &row("target", &[q.target]);
    out += &row("point", &[point]);
    writeln!(out, "n {n}").unwrap();
    out += &row("weights", &q.weights);
    out += &row("r", &q.r);
    out += &row("scale", &[q.scale]);
    let mut cells = q.cells(body)?;
    start().replay(proof, Some(&cells), |v, path, y| {
        out += &row("z", path);
        evaluate(f, v.clone(), path) == y
    })?;
    writeln!(out, "proof {}", hex(proof)).unwrap();

    // The first retained byte is 49. Replacing its low bits (1,0)
    // with (-1,1) preserves the linear form and violates bit membership.
    assert_eq!(cells[..2], [f.one, ZERO]);
    cells[..2].copy_from_slice(&[f.sub(ZERO, f.one), f.one]);
    let dot = cells
        .iter()
        .zip(&q.weights)
        .fold(ZERO, |acc, (&v, &w)| f.add(acc, f.mul(v, w)));
    assert_eq!(dot, q.target);
    let bad = start().prove(cells.clone());
    let rejected = start().replay(&bad, Some(&cells), |v, path, y| {
        out += &row("badz", path);
        evaluate(f, v.clone(), path) == y
    });
    assert_eq!(rejected.unwrap_err(), "wrong bit terminal equation");
    writeln!(out, "badproof {}", hex(&bad)).unwrap();
    Ok(out)
}

#[test]
#[ignore = "disclosed Rust packets through the Lean reader"]
fn combined_packet() -> Result<(), String> {
    use super::super::{run, Plan, TRIANGLE};
    let source = Plan::parse(TRIANGLE)?;
    let mut out = String::new();
    run(
        &source,
        "$values 7 24 625 49 576 625",
        true,
        2,
        Some(&mut out),
    )?;
    // Pass only this public test case to the checker. No persistent
    // packet, command-line proof mode or production reader.
    use std::{
        fs,
        io::Write as _,
        process::{self, Command},
    };
    let path = std::env::temp_dir().join(format!("no-combined-{}", process::id()));
    let mut file = fs::File::create_new(&path).unwrap();
    let checked = file.write_all(out.as_bytes()).and_then(|()| {
        Command::new("lake")
            .current_dir("../formal")
            .args([
                "env",
                "lean",
                "-j1",
                "-DwarningAsError=true",
                "--run",
                "CombinedPacketCases.lean",
            ])
            .arg(&path)
            .output()
    });
    drop(file);
    fs::remove_file(path).unwrap();
    let result = checked.unwrap();
    assert!(
        result.status.success(),
        "Lean packet check failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(())
}
