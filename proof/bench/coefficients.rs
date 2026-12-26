//! Coefficient construction at a fixed field and point, then complete
//! residual verification including the proof-dependent outside point.
use super::{basis, expand, Field, Layout, Plan, Tape, ZERO};
use crate::field::fold::Sampler;
use std::{fmt::Write, hint::black_box, time::Instant};

const REPS: usize = 7;

fn source(shape: &str, count: usize, bits: usize) -> String {
    let mut s = format!("NO-NAT-1 {bits}\nk 3\n");
    match shape {
        "chain" | "sum" | "cut" => {
            // The chain adds a public literal, the sum one fresh input
            // each time. The cut adds a square before the final equality.
            s.push_str("v\n");
            let mut prev = 1;
            for _ in 0..count {
                let rhs = if shape == "sum" {
                    s.push_str("v\n");
                    prev + 1
                } else {
                    0
                };
                let next = prev.max(rhs) + 1;
                writeln!(s, "v\nadd {prev} {rhs} {next}").unwrap();
                prev = next;
            }
            if shape == "cut" {
                writeln!(s, "v\nmul {prev} {prev} {}", prev + 1).unwrap();
                prev += 1;
            }
            writeln!(s, "eq {prev} {prev}").unwrap();
        }
        "scale" | "square" => {
            for i in 0..count {
                let (x, y) = (2 * i + 1, 2 * i + 2);
                if shape == "scale" {
                    writeln!(s, "v\nv\nmul {x} 0 {y}\neq {y} {y}").unwrap();
                } else {
                    writeln!(s, "v\nv\nmul {x} {x} {y}").unwrap();
                }
            }
        }
        _ => unreachable!(),
    }
    s
}

fn measure(f: &Field, shape: &str, count: usize, bits: usize) -> Result<(), String> {
    let plan = Plan::parse(&source(shape, count, bits))?;
    let tape = Tape::compile(&plan)?;
    let active = tape.committed(Layout::Residual).count();
    let n = active.next_power_of_two().max(2);
    let u = f.encode(3);
    let weights = || f.reverse_lagrange(n, active, u);
    let header = crate::opening::integer_hasher(&plan, &[0; 32]).count() as usize;
    let width = bits / 8;
    let mut reference = vec![[ZERO; 3]; plan.wires.len()];
    let offsets = basis(&tape, f, weights, |id, c| reference[id] = c)?;
    let mut seen = vec![false; plan.wires.len()];
    let (actual, cells) = tape.coefficients(Layout::Residual, f, weights(), |id, c| {
        assert!(!std::mem::replace(&mut seen[id], true));
        assert_eq!(c, reference[id]);
    })?;
    assert_eq!(offsets, actual);
    assert_eq!(seen.iter().filter(|&&b| b).count(), tape.slots());
    drop((seen, reference));

    let mut times = [[0u128; REPS]; 3];
    for rep in 0..=REPS {
        for i in 0..times.len() {
            let mode = (i + rep) % times.len();
            let start = Instant::now();
            let consume = |id, c| {
                black_box((id, c));
            };
            let bias = match mode {
                0 => basis(&tape, f, weights, consume)?,
                1 => {
                    tape.coefficients(Layout::Residual, f, weights(), consume)?
                        .0
                }
                _ => {
                    tape.coefficients(Layout::Residual, f, weights(), |id, c| {
                        expand(f, header + id * width, width, c, consume)
                    })?
                    .0
                }
            };
            let ns = start.elapsed().as_nanos();
            assert_eq!(bias, offsets);
            if rep != 0 {
                times[mode][rep - 1] = ns;
            }
        }
    }
    let [basis, stream, bytes] = times.map(|mut t| {
        t.sort_unstable();
        t[REPS / 2]
    });
    let dense = (header + plan.wires.len() * width) * 3 * size_of::<super::Element>();
    let live = (active + cells) * size_of::<super::Element>();
    println!(
        "{shape},{count},{bits},{active},{},{live},{dense},{basis},{stream},{bytes}",
        tape.slots()
    );
    Ok(())
}

pub(super) fn run() -> Result<(), String> {
    let f = Field::select(&[73; 32])?;
    println!("shape,operations,bits,active,inputs,reverse_bytes,dense_bytes,basis_ns,stream_ns,expand_ns");
    for shape in ["chain", "sum"] {
        for count in [16, 256, 1024] {
            measure(&f, shape, count, 512)?;
        }
    }
    for shape in ["scale", "square"] {
        for (count, bits) in [(16, 16), (64, 256), (256, 512)] {
            measure(&f, shape, count, bits)?;
        }
    }
    Ok(())
}

// Count successful verifier calls and the separate disclosed responses
// on the same bytes, field and challenge. Instrumentation is untimed.
pub(super) fn reads() -> Result<(), String> {
    use super::{response, verify_reads, Producer, Public, Trace};
    let nonce = [77; 32];
    println!("shape,adds,bits,residual,compact_words,hashed_words,hashed_bytes,literal_loads,supplied_loads,scratch_loads,projections,stream_words,stream_bytes");
    for shape in ["chain", "sum"] {
        for count in [16, 256, 1024] {
            let bits = 512;
            let p = Plan::parse(&source(shape, count, bits))?;
            let tape = Tape::compile(&p)?;
            let compact = format!("$boundary{}", " 1".repeat(tape.supplied()));
            let root = p.opening(&compact)?.commitment(&nonce)?;
            let proof = p.opening(&compact)?.prove(
                root,
                &nonce,
                Layout::Residual,
                Producer::Tape { stats: false },
            )?;
            let r = verify_reads(&p, &compact, root, &nonce, &proof)?;
            let message = p.record(&compact)?.message_bytes(&nonce);
            assert_eq!(r.hash_bytes, message.len() as u64);
            let claim = Public::parse(&proof.statement)?;
            let Trace::Residual(active) = claim.trace else {
                unreachable!()
            };
            let f = Field::select(&root)?;
            let u = f.outside_point(
                Sampler::Legacy,
                root,
                claim.table,
                claim.size,
                f.coset_shift(claim.size),
            )?;
            let mut words = 0;
            let answer = response(
                &tape,
                &f,
                f.reverse_lagrange(claim.size / 4, active, u),
                &message,
                |_, _| words += 1,
                |_, _| {},
            )?;
            answer.check(&f, &proof.proof)?;
            let mut literal = 0;
            let mut supplied = 0;
            let mut scratch = 0;
            for &id in &r.loads {
                if p.wires[id].is_some() {
                    literal += 1
                } else if r.slots[id] == r.peak {
                    supplied += 1
                } else {
                    scratch += 1
                }
            }
            assert_eq!(active, 1);
            assert_eq!(r.projections.len(), 1);
            assert_eq!(words, tape.supplied());
            assert_eq!(answer.bytes, words * (bits / 8));
            println!("{shape},{count},{bits},{active},{},{},{},{literal},{supplied},{scratch},{},{words},{}",
                r.supplied,r.hashed.len(),r.hash_bytes,r.projections.len(),answer.bytes);
        }
    }
    Ok(())
}

fn elapsed<T>(run: impl FnOnce() -> Result<T, String>) -> Result<u128, String> {
    let start = Instant::now();
    let value = run()?;
    let cost = start.elapsed().as_nanos();
    black_box(value);
    Ok(cost)
}

// Compile and hash once for each resident path. Verification draws its
// challenge from the proof afresh. Only the two query controls reuse u.
pub(super) fn resident() -> Result<(), String> {
    use super::{response, verify_reads, PreparedReplies, Producer, Public, VerificationOrder};
    let nonce = [77; 32];
    let layout = Layout::Residual;
    println!("shape,adds,active,field_attempts,hashed_bytes,projected_words,requested_bytes,forward_resident,reverse_resident,reverse_scratch,forward_setup_ns,reverse_setup_ns,pinned_ns,forward_verify_ns,reverse_verify_ns,forward_query_ns,reverse_query_ns");
    for shape in ["chain", "sum", "cut"] {
        for adds in [16, 256, 1024] {
            let p = Plan::parse(&source(shape, adds, 512))?;
            let tape = Tape::compile(&p)?;
            let line = format!("$boundary{}", " 1".repeat(tape.supplied()));
            let root = p.opening(&line)?.commitment(&nonce)?;
            let proof = p
                .opening(&line)?
                .prove(root, &nonce, layout, Producer::Horner)?;
            let public = &proof.statement;
            let bytes = &proof.proof;
            let read = verify_reads(&p, &line, root, &nonce, &proof)?;
            let claim = Public::parse(public)?;
            let active = tape.committed(layout).count();
            assert_eq!(active, if shape == "cut" { 2 } else { 1 });
            let n = claim.size / 4;
            let f = Field::select(&root)?;
            let u = f.outside_point(
                Sampler::Legacy,
                root,
                claim.table,
                claim.size,
                f.coset_shift(claim.size),
            )?;
            let prepare = || p.prepare_projection(root, &nonce, layout, &line);
            let collect = || PreparedReplies::new(&p, root, &nonce, &line);
            let forward = prepare()?;
            let reverse = collect()?;
            let forward_query = || forward.inspect().2.evaluate(&f, n, u);
            let observed = reverse.verify(public, bytes)?;
            let disclosed = p.record(&line)?.message_bytes(&nonce);
            let reference = response(
                &tape,
                &f,
                f.reverse_lagrange(n, active, u),
                &disclosed,
                |_, _| {},
                |_, _| {},
            )?;
            assert_eq!(read.hash_bytes as usize, disclosed.len());
            assert_eq!(read.projections.len(), forward.projected_words());
            assert_eq!(observed.bytes, reference.bytes);
            assert_eq!(observed.values, reference.values);
            assert_eq!(observed.bias, reference.bias);
            assert_eq!(observed.openings(&f), forward_query()?);
            assert_eq!(observed.openings(&f), reference.check(&f, bytes)?);
            let mut times = [[0u128; REPS]; 7];
            for rep in 0..=REPS {
                for j in 0..times.len() {
                    let k = (j + rep) % times.len();
                    let ns = match k {
                        0 => elapsed(prepare)?,
                        1 => elapsed(collect)?,
                        2 => elapsed(|| {
                            p.opening(&line)?.verify_projection(
                                root,
                                &nonce,
                                public,
                                bytes,
                                VerificationOrder::PinnedStream,
                            )
                        })?,
                        3 => elapsed(|| forward.verify(public, bytes))?,
                        4 => elapsed(|| reverse.verify(public, bytes))?,
                        5 => elapsed(forward_query)?,
                        6 => elapsed(|| reverse.reply(n, u))?,
                        _ => unreachable!(),
                    };
                    if rep > 0 {
                        times[k][rep - 1] = ns;
                    }
                }
            }
            print!(
                "{shape},{adds},{active},{},{},{},{},{},{},{}",
                f.attempts,
                read.hash_bytes,
                forward.projected_words(),
                observed.bytes,
                forward.retained_bytes(),
                reverse.retained_bytes(),
                observed.scratch_bytes
            );
            for mut samples in times {
                samples.sort_unstable();
                print!(",{}", samples[REPS / 2]);
            }
            println!();
        }
    }
    Ok(())
}
