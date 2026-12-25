//! Opt-in public replay benchmark. See PERFORMANCE.md for costs and units.
use no_proof::{
    field::{Element, Field},
    verify_fri, Layout, Plan, Producer, VerificationOrder,
};
use std::{fmt::Write, time::Instant};

// Fixed only for reproducibility. Each plan and witness still select their
// own root and field. Both layouts and both encodings share that root.
const NONCE: [u8; 32] = [37; 32];
const STORAGE: [&str; 7] = [
    "full_bytes",
    "compact_bytes",
    "tape_bytes",
    "exact_words",
    "exact_index_bytes",
    "forward_elements",
    "adjoint_elements",
];

#[derive(Clone, Copy, Debug, PartialEq)]
enum Shape {
    Chain,
    Reverse,
    Fanout,
    Fresh,
    Products,
    NoRows,
}

// Each family computes 2k, 3k, ..., (n+1)k with one order check per result.
// k fits even at n=1024. Wider plans actually exercise high limbs.
fn instance(shape: Shape, n: usize, bits: usize) -> (String, String, usize) {
    let zeros = "0".repeat((bits - 16) * 3 / 10);
    let scaled = |i| format!("{i}{zeros}");
    let mut source = format!("NO-NAT-1 {bits}\n");
    let mut record = String::from("$values");
    let mut wires = 0;
    let mut declare = |value: String, public: bool| {
        let id = wires;
        wires += 1;
        if public {
            writeln!(source, "k {value}").unwrap();
        } else {
            source.push_str("v\n");
            write!(record, " {value}").unwrap();
        }
        id
    };
    let limit = declare(scaled(n + 1), true);
    let mut gates = String::new();
    let mut last;
    match shape {
        Shape::Chain | Shape::Reverse | Shape::NoRows => {
            let reverse = shape == Shape::Reverse;
            let mut ids: Vec<_> = (0..=n)
                .map(|i| declare(scaled(if reverse { n + 1 - i } else { i + 1 }), false))
                .collect();
            if reverse {
                ids.reverse();
            }
            last = ids[0];
            for &out in &ids[1..] {
                // The first addition reads the same address twice.
                writeln!(gates, "add {last} {} {out}\nle {out} {limit}", ids[0]).unwrap();
                last = out;
            }
        }
        Shape::Fanout | Shape::Fresh | Shape::Products => {
            let mut x = declare(scaled(1), false);
            last = x;
            for i in 2..=n + 1 {
                if shape == Shape::Fresh && i > 2 {
                    x = declare(scaled(1), false);
                }
                let y = declare(i.to_string(), shape != Shape::Products);
                last = declare(scaled(i), false);
                writeln!(gates, "mul {x} {y} {last}\nle {last} {limit}").unwrap();
            }
        }
    }
    if shape != Shape::NoRows {
        writeln!(gates, "eq {last} {limit}").unwrap();
    }
    source.push_str(&gates);
    record.push('\n');
    (source, record, wires)
}

fn timed<T>(run: impl FnOnce() -> Result<T, String>) -> Result<(T, u128), String> {
    let start = Instant::now();
    let value = run()?;
    Ok((value, start.elapsed().as_nanos()))
}

// All costs start with a parsed public plan. Only warm verification
// reuses an opening across calls. All other paths parse the record anew.
fn measure(shape: Shape, n: usize, bits: usize, reps: usize) -> Result<(), String> {
    let (source, full, wires) = instance(shape, n, bits);
    let plan = Plan::parse(&source)?;
    let compact = plan.boundary(&full)? + "\n";
    let root = plan.record(&full)?.root(&NONCE);
    assert_eq!(plan.record(&compact)?.root(&NONCE), root);
    let attempts = Field::select(&root)?.attempts;

    for layout in [Layout::Expanded, Layout::Residual] {
        let control =
            plan.record(&full)?
                .prove_with_layout(root, &NONCE, layout, Producer::Horner)?;
        let verify = |input| verify_fri(root, &control.statement, &control.proof, input);
        let mut samples = [Vec::new(), Vec::new()];
        let inputs = [("full", &full), ("compact", &compact)];
        let prepare = |input| plan.prepare_projection(root, &NONCE, layout, input);
        let prepared = [prepare(&full)?, prepare(&compact)?];
        for r in 0..=reps {
            for i in [r % 2, 1 - r % 2] {
                let input = inputs[i].1;
                let (pin, bind) = timed(|| Ok(plan.record(input)?.root(&NONCE)))?;
                assert_eq!(pin, root);
                let (proof, prove) = timed(|| {
                    plan.record(input)?.prove_with_layout(
                        root,
                        &NONCE,
                        layout,
                        Producer::Tape { stats: false },
                    )
                })?;
                assert_eq!(proof.statement, control.statement);
                assert_eq!(proof.proof, control.proof);
                let (_, linked) = timed(|| verify(Some((plan.record(input)?, &NONCE))))?;
                let (_, sampled) = timed(|| verify(None))?;
                let (setup, cold) = timed(|| {
                    let (fresh, setup) = timed(|| prepare(input))?;
                    fresh.verify(&control.statement, &control.proof)?;
                    Ok(setup)
                })?;
                let (_, warm) = timed(|| prepared[i].verify(&control.statement, &control.proof))?;
                let (pin, fresh_bind) = timed(|| plan.opening(input)?.commitment(&NONCE))?;
                assert_eq!(pin, root);
                let (fresh, fresh_prove) = timed(|| {
                    plan.opening(input)?.prove(
                        root,
                        &NONCE,
                        layout,
                        Producer::Tape { stats: false },
                    )
                })?;
                assert_eq!(fresh.statement, control.statement);
                assert_eq!(fresh.proof, control.proof);
                let check = |order, nonce: &[u8; 32]| {
                    plan.opening(input)?.verify_projection(
                        root,
                        nonce,
                        &control.statement,
                        &control.proof,
                        order,
                    )
                };
                let (_, digest_first) = timed(|| check(VerificationOrder::DigestFirst, &NONCE))?;
                let (_, fresh_verify) = timed(|| check(VerificationOrder::PinnedStream, &NONCE))?;
                // The same public claim and proof but a failed integer link.
                let mut wrong = NONCE;
                wrong[0] ^= 1;
                let reject = |order| timed(|| Ok(check(order, &wrong).unwrap_err()));
                let (error, bad_digest) = reject(VerificationOrder::DigestFirst)?;
                let (other, bad_stream) = reject(VerificationOrder::PinnedStream)?;
                assert_eq!(error, "integer commitment mismatch");
                assert_eq!(error, other);
                if r > 0 {
                    samples[i].push([
                        bind,
                        prove,
                        linked,
                        sampled,
                        setup,
                        cold,
                        warm,
                        fresh_bind,
                        fresh_prove,
                        digest_first,
                        fresh_verify,
                        bad_digest,
                        bad_stream,
                    ]);
                }
            }
        }
        for (((encoding, input), mut times), verifier) in
            inputs.into_iter().zip(samples).zip(prepared)
        {
            // Instrumentation and the Horner comparison stay outside timings.
            let stats = plan
                .record(input)?
                .prove_with_layout(root, &NONCE, layout, Producer::Tape { stats: true })?
                .stats
                .ok_or("missing tape statistics")?;
            let get = |name: &str| -> Result<usize, String> {
                stats
                    .split_whitespace()
                    .filter_map(|field| field.split_once('='))
                    .find(|&(key, _)| key == name)
                    .and_then(|(_, value)| value.parse().ok())
                    .ok_or_else(|| format!("missing or invalid tape counter {name}"))
            };
            let used = get("ring_rows")?;
            let domain = get("domain")?;
            let equality = usize::from(shape != Shape::NoRows);
            let retained = shape == Shape::Products || layout == Layout::Expanded;
            assert_eq!(used, usize::from(retained) * n + equality);
            assert_eq!(domain, used.next_power_of_two().max(2));
            let supplied = get("supplied_slots")?;
            let cuts = get("tape_slots")? - supplied;
            assert_eq!(cuts, if shape == Shape::Products { n } else { 0 });
            assert_eq!(compact.split_whitespace().count() - 1, supplied);
            let replayed = get("witness_slots")? - supplied;
            // Logical counts for this verifier, excluding the common hash
            // pass over every wire. The compact path replays the derived
            // words at validation, at hashing, and at interpolation.
            let (exact, projections) = if encoding == "compact" {
                (get("events")? + 2 * replayed, 3 * used - equality)
            } else {
                (get("events")? - used, wires)
            };
            print!("{shape:?},{n},{bits},{layout:?},{encoding},{attempts},{wires},{},{},{},{},{used},{domain},{},{exact},{projections}",
                source.len(), input.len(), control.statement.len(), control.proof.len(), 5 * 4 * domain);
            for key in STORAGE {
                print!(",{}", get(key)?);
            }
            // Every wire reaches a retained arithmetic row or equality,
            // except NoRows' comparison limit. After removing all definitions,
            // only the equality operands remain, if present.
            let distinct = if retained {
                wires - usize::from(shape == Shape::NoRows)
            } else {
                2 * equality
            };
            assert_eq!(verifier.projected_words(), distinct);
            let prepared_exact = if encoding == "compact" {
                get("events")?
            } else {
                exact
            };
            let medians: [u128; 13] = std::array::from_fn(|k| {
                times.sort_unstable_by_key(|sample| sample[k]);
                times[reps / 2][k]
            });
            for t in &medians[..7] {
                print!(",{t}");
            }
            print!(
                ",{prepared_exact},{distinct},{},{supplied},{cuts}",
                verifier.retained_bytes()
            );
            for t in &medians[7..] {
                print!(",{t}");
            }
            let (projected, tags) = if encoding == "compact" {
                (
                    distinct,
                    get("forward_elements")? * size_of::<(u16, Element)>(),
                )
            } else {
                (wires, 0)
            };
            let digest_exact = if encoding == "compact" {
                prepared_exact + replayed
            } else {
                exact
            };
            println!(",{projected},{tags},{digest_exact}");
        }
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let parse = |s: String| {
        s.parse::<usize>()
            .map_err(|_| format!("invalid number {s}"))
    };
    let reps = args.next().map(parse).transpose()?.unwrap_or(3);
    let bits = args.next().map(parse).transpose()?.unwrap_or(16);
    let mut sizes = args.map(parse).collect::<Result<Vec<_>, _>>()?;
    if sizes.is_empty() {
        sizes = vec![8, 64, 1024];
    }
    if reps % 2 != 1
        || !(16..=512).contains(&bits)
        || bits % 16 != 0
        || sizes.iter().any(|n| !(1..=1024).contains(n))
    {
        return Err(
            "expected odd repetitions, width 16..512 in steps of 16 and lengths 1..1024".into(),
        );
    }
    println!(
        "shape,n,bits,layout,encoding,prime_attempts,wires,plan_bytes,opening_bytes,\
              statement_bytes,proof_bytes,active,padded,extended_elements,exact_gate_ops,\
              word_projections,{},bind_ns,prove_ns,verify_ns,sampled_ns,prepare_ns,\
              cold_ns,warm_ns,prepared_exact_gate_ops,projected_words,retained_bytes,supplied_slots,product_cuts,\
              fresh_bind_ns,fresh_prove_ns,digest_first_ns,pinned_stream_ns,reject_digest_ns,reject_pinned_ns,\
              pinned_projections,projection_slot_bytes,digest_first_exact_gate_ops",
        STORAGE.join(",")
    );
    for n in sizes {
        for shape in [
            Shape::Chain,
            Shape::Reverse,
            Shape::Fanout,
            Shape::Fresh,
            Shape::Products,
            Shape::NoRows,
        ] {
            measure(shape, n, bits, reps)?;
        }
    }
    Ok(())
}
