//! Tiny disclosed examples of No.WireOpening. Unit probes are affine
//! inputs to the existing reverse sweep, never candidate integer records.
use super::{Element, Field, Public, Trace, ZERO};
use crate::{tape::Tape, Layout, Plan, Producer, VerificationOrder};
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

fn decimal(words: [u64; 4]) -> String {
    no_numbers::decimal_limbs(
        words
            .into_iter()
            .flat_map(|x| [x as u32, (x >> 32) as u32])
            .collect(),
    )
}

impl Field {
    pub(crate) fn decimal_modulus(&self) -> String {
        decimal(self.q)
    }

    pub(crate) fn decimal(&self, x: Element) -> String {
        decimal(self.canonical(x))
    }
}

// Evaluate on zero and on each basis vector of the private tape inputs.
// This uses only the public plan, field, domain and challenge.
fn requests(
    plan: &Plan,
    field: &Field,
    n: usize,
    active: usize,
    u: Element,
) -> Result<([Element; 5], Vec<[Element; 3]>), String> {
    let tape = Tape::compile(plan)?;
    let mut input = vec![0; tape.slots() * (plan.bits / 16)];
    let probe = |inputs: &[u64]| {
        tape.open(
            Layout::Residual,
            field,
            inputs,
            field.reverse_lagrange(n, active, u),
        )
        .map(|x| x.0)
    };
    let bias = probe(&input)?;
    // The header (tag, plan digest and nonce) has zero coefficients.
    let header = crate::opening::integer_hasher(plan, &[0; 32]).count() as usize;
    let mut coefficients = vec![[ZERO; 3]; header + plan.wires.len() * (plan.bits / 8)];
    let radix = field.encode(256);
    for (wire, start) in tape.private_inputs() {
        input[start] = 1;
        let point = probe(&input)?;
        input[start] = 0;
        assert_eq!(point[3..], bias[3..]);
        let mut coefficient = std::array::from_fn(|j| field.sub(point[j], bias[j]));
        let base = header + wire * (plan.bits / 8);
        for c in &mut coefficients[base..base + plan.bits / 8] {
            *c = coefficient;
            coefficient = coefficient.map(|x| field.mul(x, radix));
        }
    }
    Ok((bias, coefficients))
}

fn case(output: &mut String, source: &str, full: &str, nonce: [u8; 32]) -> Result<(), String> {
    let plan = Plan::parse(source)?;
    let compact = plan.boundary(full)?;
    let bytes = plan.record(full)?.message_bytes(&nonce);
    assert_eq!(bytes, plan.record(&compact)?.message_bytes(&nonce));
    let root = plan.opening(&compact)?.commitment(&nonce)?;
    assert_eq!(*blake3::hash(&bytes).as_bytes(), root);
    let proof = plan
        .opening(full)?
        .prove(root, &nonce, Layout::Residual, Producer::Horner)?;
    plan.opening(&compact)?.verify_projection(
        root,
        &nonce,
        &proof.statement,
        &proof.proof,
        VerificationOrder::PinnedStream,
    )?;
    let public = Public::parse(&proof.statement)?;
    let Trace::Residual(active) = public.trace else {
        panic!("expected a residual trace")
    };
    let n = public.size / 4;
    let f = Field::select(&root)?;
    let u = f.outside_point(root, public.table, public.size, f.coset_shift(public.size))?;
    let (bias, request) = requests(&plan, &f, n, active, u)?;
    assert_eq!(request.len(), bytes.len());
    let evaluate = |message: &[u8]| {
        let mut reply = [ZERO; 3];
        for (cs, b) in request.iter().zip(message) {
            let b = f.encode(u128::from(*b));
            for (v, &c) in reply.iter_mut().zip(cs) {
                *v = f.add(*v, f.mul(c, b));
            }
        }
        reply
    };
    let reply = evaluate(&bytes);
    if plan.bits == 512 {
        // Swapping low and high bytes affects the independent input
        // and product cut. The omitted sum has no request coefficient
        // but is still present in the commitment and exact checks.
        let header = bytes.len() - plan.wires.len() * 64;
        for (wire, visible) in [(3, true), (4, false), (6, true)] {
            let mut changed = bytes.clone();
            let i = header + 64 * wire;
            changed.swap(i, i + 60);
            assert_ne!(*blake3::hash(&changed).as_bytes(), root);
            assert_eq!(evaluate(&changed) != reply, visible);
        }
    }
    let mut payload = proof.proof.as_slice();
    let mut claims = bias;
    for (x, v) in claims.iter_mut().zip(reply) {
        *x = f.add(*x, v);
    }
    for v in claims {
        assert_eq!(f.read_cell(&mut payload)?, v);
    }
    if active > 0 {
        assert!(reply.iter().all(|&v| v != ZERO));
    }
    let scalar = |x| f.decimal(x);
    write!(output, "{} {n} {}", f.decimal_modulus(), scalar(u)).unwrap();
    for x in f.points(n, f.one) {
        write!(output, " {}", scalar(x)).unwrap();
    }
    writeln!(output, "\n{compact}").unwrap();
    for raw in [&[plan.digest(), nonce].concat(), &bytes] {
        for b in raw {
            write!(output, "{b} ").unwrap();
        }
        output.push('\n');
    }
    for vector in [&bias[..], &reply[..], &claims[..]] {
        for &v in vector {
            write!(output, "{} ", scalar(v)).unwrap();
        }
        output.push('\n');
    }
    for j in 0..3 {
        for c in &request {
            write!(output, "{} ", scalar(c[j])).unwrap();
        }
        output.push('\n');
    }
    writeln!(output, "{source}").unwrap();
    Ok(())
}

fn cases() -> Result<String, String> {
    let mut s = String::new();
    // The product is declared first. Two reads of 3x share one wire.
    // Three active rows need one zero pad. The final input is unused.
    let shared = "NO-NAT-1 32\nv\nv\nk 3\nv\nv\nv\nv\nv\n\
        mul 2 1 3\nadd 3 3 4\nadd 4 2 5\nmul 5 1 0\neq 0 6\neq 5 5\nlt 1 0\n";
    for nonce in [[17; 32], [91; 32]] {
        case(
            &mut s,
            shared,
            "$values 397065 257 771 1542 1545 397065 912",
            nonce,
        )?;
    }
    // Nonzero bytes in both 256-bit blocks of a public scale, an
    // independent data input and the recovered nonlinear product.
    let wide = |k: u32, y: u32| {
        let mut limbs = vec![0; 16];
        limbs[0] = k * 0x040506 + y * 0x070809;
        limbs[15] = k * 0x010203 + y * 0x0203;
        no_numbers::decimal_limbs(limbs)
    };
    let source = format!(
        "NO-NAT-1 512\nk {}\nv\nv\nv\nv\nv\nv\nv\n\
        mul 1 0 2\nadd 2 3 4\nmul 4 5 6\neq 6 7\nle 3 4\n",
        wide(1, 0)
    );
    let full = format!(
        "$values 257 {} {} {} 2 {3} {3}",
        wide(257, 0),
        wide(0, 1),
        wide(257, 1),
        wide(514, 2)
    );
    case(&mut s, &source, &full, [29; 32])?;
    case(
        &mut s,
        "NO-NAT-1 16\nk 1\nv\nadd 0 0 1\n",
        "$values 2",
        [7; 32],
    )?;
    Ok(s)
}

#[test]
fn linear_bytes_match_horner_openings() -> Result<(), String> {
    cases().map(drop)
}

#[test]
#[ignore = "requires lake build WireOpening in formal"]
fn compare_byte_requests() {
    let data = cases().unwrap();
    let mut child = Command::new("lake")
        .current_dir("../formal")
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "WireCases.lean",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(data.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
