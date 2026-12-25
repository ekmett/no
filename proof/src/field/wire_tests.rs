//! Compare the streamed functional with dense private basis probes, the
//! actual commitment input and a Horner proof. All records are public.
use super::{Element, Field, Public, Trace, ZERO};
use crate::{
    opening::PreparedReplies,
    tape::{Reads, Tape},
    Layout, Plan, Producer, VerificationOrder,
};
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

// Reference extraction by probing zero and every private basis vector.
// Synthetic tape inputs need not satisfy the integer equations.
fn basis<I: Iterator<Item = Element>>(
    tape: &Tape<'_>,
    field: &Field,
    mut weights: impl FnMut() -> I,
    mut emit: impl FnMut(usize, [Element; 3]),
) -> Result<[Element; 5], String> {
    let mut input = vec![0; tape.slots() * (tape.graph.bits / 16)];
    let mut probe = |inputs: &[u64]| {
        tape.open(Layout::Residual, field, inputs, weights())
            .map(|x| x.0)
    };
    let bias = probe(&input)?;
    for (wire, start) in tape.private_inputs() {
        input[start] = 1;
        let point = probe(&input)?;
        input[start] = 0;
        assert_eq!(point[3..], bias[3..]);
        emit(wire, std::array::from_fn(|j| field.sub(point[j], bias[j])));
    }
    Ok(bias)
}

// Expand one word at its original little-endian byte positions. A
// skipped address, including the header, has zero weight by definition.
fn expand(
    field: &Field,
    start: usize,
    width: usize,
    mut weight: [Element; 3],
    mut emit: impl FnMut(usize, [Element; 3]),
) {
    let radix = field.encode(256);
    for i in start..start + width {
        emit(i, weight);
        weight = weight.map(|v| field.mul(v, radix));
    }
}

// Keep the observations scoped to one verification call. They are
// diagnostic, including when a later exact gate rejects the record.
fn verify_reads(
    plan: &Plan,
    compact: &str,
    root: [u8; 32],
    nonce: &[u8; 32],
    proof: &crate::Proof,
) -> Result<Reads, String> {
    let log = std::cell::RefCell::new(Reads::default());
    plan.opening(compact)?.observe(&log).verify_projection(
        root,
        nonce,
        &proof.statement,
        &proof.proof,
        VerificationOrder::PinnedStream,
    )?;
    let reads = log.into_inner();
    assert_eq!(reads.supplied, compact.split_whitespace().count() - 1);
    assert!(reads.hashed.iter().copied().eq(0..plan.wires.len()));
    let header = crate::opening::integer_hasher(plan, nonce).count();
    assert_eq!(
        reads.hash_bytes,
        header + (reads.hashed.len() * (plan.bits / 8)) as u64
    );
    let expected: usize = plan.gates.iter().map(|g| g.reads().len()).sum();
    assert_eq!(reads.loads.len(), expected - plan.definitions().count());
    let tape = Tape::compile(plan)?;
    let mut seen = vec![false; plan.wires.len()];
    let required = tape
        .committed(Layout::Residual)
        .flat_map(|r| r.data.into_iter().flatten())
        .filter(|&id| !std::mem::replace(&mut seen[id], true));
    assert!(required.eq(reads.projections.iter().copied()));
    Ok(reads)
}

// This response still reads the disclosed message. Each emitted byte
// feeds all three columns, including zero coefficients. The verifier
// independently hashes the whole message and checks the arithmetic.
struct Reply {
    bias: [Element; 5],
    values: [Element; 3],
    bytes: usize,
}

fn response(
    tape: &Tape<'_>,
    f: &Field,
    weights: impl Iterator<Item = Element>,
    message: &[u8],
    mut word: impl FnMut(usize, [Element; 3]),
    mut byte: impl FnMut(usize, [Element; 3]),
) -> Result<Reply, String> {
    let header = crate::opening::integer_hasher(tape.graph, &[0; 32]).count() as usize;
    let width = tape.graph.bits / 8;
    let mut bytes = 0;
    let mut values = [ZERO; 3];
    let mut seen = vec![false; tape.graph.wires.len()];
    let (bias, _) = tape.coefficients(Layout::Residual, f, weights, |id, c| {
        assert!(!std::mem::replace(&mut seen[id], true));
        word(id, c);
        expand(f, header + id * width, width, c, |i, weight| {
            byte(i, weight);
            let x = f.encode(u128::from(message[i]));
            bytes += 1;
            for (v, a) in values.iter_mut().zip(weight) {
                *v = f.add(*v, f.mul(a, x));
            }
        })
    })?;
    Ok(Reply {
        bias,
        values,
        bytes,
    })
}

impl Reply {
    fn check(&self, f: &Field, mut proof: &[u8]) -> Result<[Element; 5], String> {
        let mut claims = self.bias;
        for (x, v) in claims.iter_mut().zip(self.values) {
            *x = f.add(*x, v);
        }
        for v in claims {
            assert_eq!(f.read_cell(&mut proof)?, v);
        }
        Ok(claims)
    }
}

#[test]
fn emitted_words_match_digit_projection() -> Result<(), String> {
    let field = Field::select(&[37; 32])?;
    for n in 1..=32 {
        let plan = Plan::parse(&format!("NO-NAT-1 {}\nv\neq 0 0\n", 16 * n))?;
        let mixed: Vec<u64> = (0..n).map(|i| 0xff01 - i as u64 * 0x0713).collect();
        for digits in [mixed, vec![0xffff; n], vec![0; n]] {
            plan.emit_word(&digits, |bytes| {
                assert_eq!(bytes.len(), digits.len() * 2);
                assert_eq!(field.project_bytes(bytes), field.project(&digits));
            });
        }
    }
    Ok(())
}

// Observe the actual resident arrays. Match each address in a gathered
// row with its source wire to recover each retained word's displacement.
fn prepared(
    out: &mut String,
    tape: &Tape<'_>,
    root: [u8; 32],
    nonce: &[u8; 32],
    full: &str,
    compact: &str,
    f: &Field,
) -> Result<(), String> {
    let plan = tape.graph;
    let header = crate::opening::integer_hasher(plan, nonce).count() as usize;
    for layout in [Layout::Expanded, Layout::Residual] {
        let stored = plan.prepare_projection(root, nonce, layout, compact)?;
        let other = plan.prepare_projection(root, nonce, layout, full)?;
        let (rows, values, _) = stored.inspect();
        let (full_rows, full_values, _) = other.inspect();
        assert_eq!((rows, values), (full_rows, full_values));
        assert_eq!(rows.len(), tape.committed(layout).count());
        let mut offsets = vec![None; stored.projected_words()];
        for (row, slots) in tape.committed(layout).zip(rows) {
            for (id, slot) in row.data.into_iter().zip(slots) {
                if let Some(i) = id {
                    let start = header + i * (plan.bits / 8);
                    assert_eq!(*offsets[usize::from(*slot) - 2].get_or_insert(start), start);
                }
            }
        }
        let n = rows.len().next_power_of_two().max(2);
        write!(out, "{n}").unwrap();
        for x in f.points(n, f.one) {
            write!(out, " {}", f.decimal(x)).unwrap();
        }
        write!(out, "|{}", rows.len()).unwrap();
        for slot in rows.iter().flatten() {
            write!(out, " {slot}").unwrap();
        }
        write!(out, "|{}", offsets.len()).unwrap();
        for start in offsets {
            write!(out, " {}", start.unwrap()).unwrap();
        }
        write!(out, "|{}", values.len()).unwrap();
        for &value in values {
            write!(out, " {}", f.decimal(value)).unwrap();
        }
        // Each query gets a fresh visitor over the same immutable arrays.
        for z in [2, 3] {
            write!(out, "|{z}").unwrap();
            let query = stored.inspect().2;
            for value in query.evaluate(f, n, f.encode(z))? {
                write!(out, " {}", f.decimal(value)).unwrap();
            }
        }
        out.push('\n');
    }
    Ok(())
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
    let reads = verify_reads(&plan, &compact, root, &nonce, &proof)?;
    assert_eq!(reads.hash_bytes, bytes.len() as u64);
    let public = Public::parse(&proof.statement)?;
    let Trace::Residual(active) = public.trace else {
        panic!("expected a residual trace")
    };
    let n = public.size / 4;
    let f = Field::select(&root)?;
    let u = f.outside_point(root, public.table, public.size, f.coset_shift(public.size))?;
    let tape = Tape::compile(&plan)?;
    let header = crate::opening::integer_hasher(&plan, &[0; 32]).count() as usize;
    let width = plan.bits / 8;
    // Keep the stream only for the independent coefficient comparisons.
    let mut request = vec![[ZERO; 3]; bytes.len()];
    let mut words = Vec::new();
    let result = response(
        &tape,
        &f,
        f.reverse_lagrange(n, active, u),
        &bytes,
        |id, c| words.push((id, c)),
        |i, weight| request[i] = weight,
    )?;
    let claims = result.check(&f, &proof.proof)?;
    // The same three replies, bridged from a fixed-field commitment.
    super::bridge::check_case(&f, &bytes, &request, result.values)?;
    // Verify those same three replies through the complete verifier.
    // The retained blocks were copied from the exact hash input.
    let reverse = PreparedReplies::new(&plan, root, &nonce, &compact)?;
    let from_full = PreparedReplies::new(&plan, root, &nonce, full)?;
    assert_eq!(reverse.retained(), from_full.retained());
    for stored in [&reverse, &from_full] {
        let batch = stored.verify(&proof.statement, &proof.proof)?;
        assert_eq!(batch.values, result.values);
        assert_eq!(batch.bias, result.bias);
        assert_eq!(batch.bytes, result.bytes);
        assert_eq!(batch.openings(&f), claims);
    }
    let forward = plan.prepare_projection(root, &nonce, Layout::Residual, &compact)?;
    for point in [f.encode(2), f.encode(3), u] {
        let expected = forward.inspect().2.evaluate(&f, n, point)?;
        assert_eq!(reverse.reply(n, point)?.openings(&f), expected);
    }
    let Reply {
        bias,
        values: reply,
        bytes: stream_bytes,
    } = result;
    assert_eq!(stream_bytes, words.len() * width);
    let mut dense = vec![[ZERO; 3]; bytes.len()];
    let radix = f.encode(256);
    let offsets = basis(
        &tape,
        &f,
        || f.reverse_lagrange(n, active, u),
        |wire, mut coefficient| {
            let base = header + wire * width;
            for c in &mut dense[base..base + width] {
                *c = coefficient;
                coefficient = coefficient.map(|x| f.mul(x, radix));
            }
        },
    )?;
    assert_eq!(offsets, bias);
    assert_eq!(request, dense);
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
    assert_eq!(reply, evaluate(&bytes));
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
    write!(output, "slots {}", tape.live_slots()).unwrap();
    for slot in tape.colors() {
        write!(output, " {slot}").unwrap();
    }
    output.push_str("\nwords");
    for (id, [x, y, z]) in words {
        write!(output, " {id} {} {} {}", scalar(x), scalar(y), scalar(z)).unwrap();
    }
    write!(
        output,
        "\nobserved {} {} {} {} {stream_bytes}",
        reads.supplied,
        reads.hashed.len(),
        reads.hash_bytes,
        reads.loads.len()
    )
    .unwrap();
    for id in reads.projections {
        write!(output, " {id}").unwrap();
    }
    write!(output, "\nexact {}", reads.peak).unwrap();
    for slot in reads.slots {
        write!(output, " {slot}").unwrap();
    }
    output.push('\n');
    let (slots, blocks) = reverse.retained();
    output.push_str("packed");
    for slot in slots {
        write!(output, " {slot}").unwrap();
    }
    output.push_str("|bytes");
    for b in blocks {
        write!(output, " {b}").unwrap();
    }
    output.push('\n');
    prepared(output, &tape, root, &nonce, full, &compact, &f)?;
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
    // A partial high block follows 32 low bytes. The product is a
    // retained cut, but the sum supplying it has no block of its own.
    let wide = |scale: u32| {
        let mut limbs = vec![0; 9];
        limbs[0] = 37 * scale;
        limbs[8] = 256 * scale;
        no_numbers::decimal_limbs(limbs)
    };
    case(
        &mut s,
        "NO-NAT-1 272\nv\nv\nv\nv\nadd 0 0 1\nmul 1 2 3\neq 3 3\n",
        &format!("$values {} {} 2 {}", wide(1), wide(2), wide(4)),
        [24; 32],
    )?;
    // The residual table is empty, but a zero coefficient still reads
    // the original private input used by the omitted multiplication.
    case(
        &mut s,
        "NO-NAT-1 16\nv\nk 0\nv\nmul 0 1 2\n",
        "$values 5 0",
        [27; 32],
    )?;
    // Alias at first use, an omitted zero scale and a never-read input.
    case(
        &mut s,
        "NO-NAT-1 16\nv\nv\nv\nv\nk 0\nv\nmul 0 0 1\nmul 2 4 3\nle 3 2\n",
        "$values 3 9 5 0 11",
        [19; 32],
    )?;
    Ok(s)
}

#[test]
fn residual_replies_follow_the_checked_record() -> Result<(), String> {
    let src = "NO-NAT-1 16\nv\nv\nv\nv\nv\nmul 0 0 1\nadd 1 0 2\neq 2 2\nlt 2 3\n";
    let plan = Plan::parse(src)?;
    let nonce = [59; 32];
    let input = "$boundary 2 7 99";
    let root = plan.record(input)?.root(&nonce);
    let proof = plan.record(input)?.prove(root, &nonce, Producer::Horner)?;
    let verify = |d: &PreparedReplies<'_>| d.verify(&proof.statement, &proof.proof);
    let reverse = PreparedReplies::new(&plan, root, &nonce, input)?;
    verify(&reverse)?;
    // The cut and base input survive. The affine destination, exact
    // comparison operand and unused input still entered the digest.
    assert_eq!(
        reverse.retained(),
        (&[1, 2, 0, 0, 0][..], &[2, 0, 4, 0][..])
    );
    verify(&PreparedReplies::new(
        &plan,
        root,
        &nonce,
        "$values 02 4 06 7 099",
    )?)?;
    for alternate in ["$boundary 02 7 99", "$boundary 2 8 99", "$boundary 2 7 98"] {
        assert!(PreparedReplies::new(&plan, root, &nonce, alternate).is_err());
    }
    let changed = Plan::parse(&src.replace("lt", "le"))?;
    assert!(PreparedReplies::new(&changed, root, &nonce, input).is_err());
    assert!(PreparedReplies::new(&plan, root, &[61; 32], input).is_err());
    // Even with the matching full-word digest, a late failed comparison
    // or a false omitted affine equation invalidates preparation.
    for bad in ["$values 2 4 6 6 99", "$values 2 4 7 8 99"] {
        let pin = plan.record(bad)?.root(&nonce);
        assert!(PreparedReplies::new(&plan, pin, &nonce, bad).is_err());
    }
    let late = plan.record("$values 2 4 6 6 99")?.root(&nonce);
    assert!(PreparedReplies::new(&plan, late, &nonce, "$boundary 2 6 99").is_err());
    // A full record can still have an incorrect active product. Local
    // collection must read that word literally and leave proof checking
    // to the verifier. An opening for another record cannot discharge it.
    let rows = "$values 2 5 7 8 99";
    let pin = plan.record(rows)?.root(&nonce);
    let other = PreparedReplies::new(&plan, pin, &nonce, rows)?;
    let direct = plan.prepare_projection(pin, &nonce, Layout::Residual, rows)?;
    let f = Field::select(&pin)?;
    let point = f.encode(3);
    assert_eq!(
        other.reply(2, point)?.openings(&f),
        direct.inspect().2.evaluate(&f, 2, point)?
    );
    assert!(verify(&other).is_err());
    // Both opening cells and the remaining sampled proof are checked.
    for offset in [0, 4 * 32, proof.proof.len() - 1] {
        let mut changed = proof.proof.clone();
        changed[offset] ^= 1;
        assert!(reverse.verify(&proof.statement, &changed).is_err());
    }
    let expanded =
        plan.record(input)?
            .prove_with_layout(root, &nonce, Layout::Expanded, Producer::Horner)?;
    assert!(reverse
        .verify(&expanded.statement, &expanded.proof)
        .is_err());
    verify(&reverse).map(drop)
}

#[test]
fn zero_weights_still_retire_each_live_input_once() -> Result<(), String> {
    // 0 and the product cut 1 start on the same row. The duplicate
    // read of 0 must be retired once. Wire 5 is comparison-only.
    let plan = Plan::parse("NO-NAT-1 16\nv\nv\nv\nv\nk 0\nv\nmul 0 0 1\nmul 2 4 3\nle 3 5\n")?;
    let tape = Tape::compile(&plan)?;
    let f = Field::select(&[53; 32])?;
    for layout in [Layout::Residual, Layout::Expanded] {
        let weights = std::iter::repeat_n(ZERO, tape.committed(layout).count());
        let mut seen = Vec::new();
        let (bias, _) = tape.coefficients(layout, &f, weights, |id, c| {
            assert_eq!(c, [ZERO; 3]);
            seen.push(id);
        })?;
        assert_eq!(bias, [ZERO; 5]);
        assert_eq!(seen, [2, 0, 1]);
    }
    Ok(())
}

#[test]
fn speculative_reads_do_not_authorize_a_record() -> Result<(), String> {
    // Wire 2 enters the commitment but no gate. The final comparison
    // runs after the hash has seen every declaration.
    let plan = Plan::parse("NO-NAT-1 16\nv\nv\nv\nv\nadd 0 0 1\neq 1 1\nlt 0 3\n")?;
    let compact = "$boundary 4 8 5";
    let nonce = [42; 32];
    let root = plan.opening(compact)?.commitment(&nonce)?;
    let proof = plan.opening(compact)?.prove(
        root,
        &nonce,
        Layout::Residual,
        Producer::Tape { stats: false },
    )?;
    let baseline = verify_reads(&plan, compact, root, &nonce, &proof)?;
    assert!(!baseline.loads.contains(&2));
    for (line, session) in [
        ("$boundary 4 9 5", nonce), // unused value changed
        ("$boundary 4 8 4", nonce), // final comparison false
        (compact, [43; 32]),
    ] {
        let log = std::cell::RefCell::new(Reads::default());
        let result = plan.opening(line)?.observe(&log).verify_projection(
            root,
            &session,
            &proof.statement,
            &proof.proof,
            VerificationOrder::PinnedStream,
        );
        assert!(result.is_err());
        let reads = log.into_inner();
        assert_eq!(reads.hash_bytes, baseline.hash_bytes);
        assert_eq!(reads.hashed, baseline.hashed);
        assert_eq!(reads.projections, baseline.projections);
        assert_eq!(reads.loads, baseline.loads);
    }
    Ok(())
}

#[cfg(feature = "bench")]
#[path = "../../bench/coefficients.rs"]
mod cost;

#[cfg(feature = "bench")]
#[test]
#[ignore = "measure word and byte coefficient extraction in release mode"]
fn coefficient_cost() -> Result<(), String> {
    cost::run()
}

#[cfg(feature = "bench")]
#[test]
#[ignore = "measure pinned replay and disclosed request reads"]
fn verifier_reads() -> Result<(), String> {
    cost::reads()
}

#[cfg(feature = "bench")]
#[test]
#[ignore = "measure reverse and forward projection on one checked record"]
fn resident_replies() -> Result<(), String> {
    cost::resident()
}

#[test]
fn linear_bytes_match_horner_openings() -> Result<(), String> {
    cases().map(drop)
}

#[test]
#[ignore = "requires lake build WireBlocks in formal"]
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
