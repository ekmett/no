//! Only the standalone benchmark supplies a device. No tape or backend
//! selection is exposed by the normal Gold writer.
use super::{
    agreement::{column, Cpu, Helpers},
    cyclic::Trace,
    domain::Domain,
    layout::Mode,
    G,
};
use crate::GoldAdmission;
use std::{
    fs::File,
    io::Read,
    time::{Duration, Instant},
};
use winterfell::math::StarkField;

/// Column-major Montgomery residues. The untimed control supplies
/// n/2 inverse, n/2 forward and 4n normalized coset factors once.
pub struct Batch<'a> {
    pub n: usize,
    pub tables: Option<&'a [u64]>,
    pub input: &'a [u64],
    pub output: &'a mut [u64],
}

type Device<'a> = dyn FnMut(Batch<'_>) -> Result<(), String> + 'a;

struct Timed<'a, 'b> {
    device: Option<&'a mut Device<'b>>,
    check: bool,
    elapsed: Option<Duration>,
}

impl Helpers for Timed<'_, '_> {
    fn extend(&mut self, domain: &Domain, trace: &Trace<'_>) -> Result<[Vec<G>; 27], String> {
        if self.elapsed.is_some() {
            return Err("repeated helper batch".into());
        }
        let start = Instant::now();
        let cols = if let Some(run) = &mut self.device {
            let n = trace.helper.len();
            let input: Vec<_> = (0..27)
                .flat_map(|j| column(trace, j))
                .map(|x| x.inner())
                .collect();
            let mut output = vec![G::MODULUS; 27 * 4 * n];
            let tables = self.check.then(|| domain.tables());
            run(Batch {
                n,
                tables: tables.as_deref(),
                input: &input,
                output: &mut output,
            })?;
            if output.iter().any(|&word| word >= G::MODULUS) {
                return Err("missing or unreduced helper evaluation".into());
            }
            if self.check {
                for (j, actual) in output.chunks_exact(4 * n).enumerate() {
                    let reference = domain.extend(column(trace, j).collect());
                    if let Some(i) = reference
                        .iter()
                        .zip(actual)
                        .position(|(x, &y)| x.inner() != y)
                    {
                        return Err(format!("helper mismatch at column {j}, row {i}"));
                    }
                }
            }
            let mut chunks = output.chunks_exact(4 * n);
            std::array::from_fn(|_| {
                chunks
                    .next()
                    .unwrap()
                    .iter()
                    .copied()
                    .map(G::from_mont)
                    .collect()
            })
        } else {
            Cpu.extend(domain, trace)?
        };
        self.elapsed = Some(start.elapsed());
        Ok(cols)
    }
}

/// Public controls only. Use one fresh test tape to compare every helper
/// word and the entire encoded packet. Require identical tape consumption.
pub fn control(plan: &str, values: &str, run: &mut Device<'_>) -> Result<Vec<u8>, String> {
    let statement = GoldAdmission::new(Mode::Padded, plan)?;
    let mut tape = vec![0; statement.padded_limit()? as usize];
    File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut tape))
        .map_err(|e| e.to_string())?;
    let (mut first, mut second) = (&tape[..], &tape[..]);
    let cpu = statement.prove_using(values, || Ok(&mut first), &mut Cpu)?;
    let mut helpers = Timed {
        device: Some(run),
        check: true,
        elapsed: None,
    };
    let gpu = statement.prove_using(values, || Ok(&mut second), &mut helpers)?;
    if helpers.elapsed.is_none() || first.len() != second.len() || cpu != gpu {
        return Err("padded helper replay mismatch".into());
    }
    Ok(gpu)
}

/// Fresh issuance, including admission and encoding. The helper interval
/// includes packing, transport, validation and conversion back to columns.
pub fn measure(
    plan: &str,
    values: &str,
    device: Option<&mut Device<'_>>,
) -> Result<(Vec<u8>, Duration, Duration), String> {
    let start = Instant::now();
    let statement = GoldAdmission::new(Mode::Padded, plan)?;
    let mut helpers = Timed {
        device,
        check: false,
        elapsed: None,
    };
    let proof = statement.prove_using(values, || File::open("/dev/urandom"), &mut helpers)?;
    Ok((
        proof,
        start.elapsed(),
        helpers.elapsed.ok_or("missing helper batch")?,
    ))
}

#[test]
fn helper_failure_stops_issuance() {
    let plan = "NO-NAT-1 64\nv\nv\neq 0 1\n";
    let values = "$values 2 2";
    let mut calls = 0;
    let error = measure(
        plan,
        values,
        Some(&mut |_| {
            calls += 1;
            Err("transform failed".into())
        }),
    )
    .unwrap_err();
    assert_eq!(error, "transform failed");
    assert_eq!(calls, 1);

    // A complete batch of reduced words can still be wrong. Change
    // just the last evaluation after extending every input on the CPU.
    let error = control(plan, values, &mut |batch| {
        let n = batch.n;
        let domain = Domain::new(n);
        for (src, dst) in batch
            .input
            .chunks_exact(n)
            .zip(batch.output.chunks_exact_mut(4 * n))
        {
            let input = src.iter().copied().map(G::from_mont).collect();
            for (word, x) in dst.iter_mut().zip(domain.extend(input)) {
                *word = x.inner();
            }
        }
        let last = batch.output.last_mut().unwrap();
        *last = u64::from(*last == 0);
        Ok(())
    })
    .unwrap_err();
    assert!(
        error.starts_with("helper mismatch at column 26,"),
        "{error}"
    );
}
