//! Only the standalone benchmark supplies a device. No tape or backend
//! selection is exposed by the normal Gold writer.
use super::{
    agreement::{Cpu, Helpers},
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
    pub columns: usize,
    pub tables: Option<&'a [u64]>,
    pub input: &'a [u64],
    pub output: &'a mut [u64],
}

type Device<'a> = dyn FnMut(Batch<'_>) -> Result<(), String> + 'a;

struct Timed<'a, 'b> {
    device: Option<&'a mut Device<'b>>,
    check: bool,
    early: bool,
    elapsed: [Option<Duration>; 2],
}

impl Helpers for Timed<'_, '_> {
    fn extend<const W: usize, I: ExactSizeIterator<Item = G>>(
        &mut self,
        domain: &Domain,
        column: impl Fn(usize) -> I,
    ) -> Result<[Vec<G>; W], String> {
        let stage = match (W, self.elapsed) {
            (8, [None, None]) => 0,
            (27, [Some(_), None]) => 1,
            _ => return Err("unexpected extension batch".into()),
        };
        let start = Instant::now();
        let device = self.device.as_mut().filter(|_| self.early || W == 27);
        let cols = if let Some(run) = device {
            let n = column(0).len();
            let input: Vec<_> = (0..W).flat_map(&column).map(|x| x.inner()).collect();
            let mut output = vec![G::MODULUS; W * 4 * n];
            let tables = (self.check && (W == 8 || !self.early)).then(|| domain.tables());
            run(Batch {
                n,
                columns: W,
                tables: tables.as_deref(),
                input: &input,
                output: &mut output,
            })?;
            if output.iter().any(|&word| word >= G::MODULUS) {
                return Err("missing or unreduced helper evaluation".into());
            }
            if self.check {
                for (j, actual) in output.chunks_exact(4 * n).enumerate() {
                    let reference = domain.extend(column(j).collect());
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
            Cpu.extend(domain, column)?
        };
        self.elapsed[stage] = Some(start.elapsed());
        Ok(cols)
    }
}

/// For public controls, compare every word, the full packet and tape consumption.
/// With early enabled, check both calls in order on a single test tape.
/// Only the first device call supplies tables, shared by both batches.
pub fn control_batches(
    plan: &str,
    values: &str,
    early: bool,
    run: &mut Device<'_>,
) -> Result<Vec<u8>, String> {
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
        early,
        elapsed: [None; 2],
    };
    let gpu = statement.prove_using(values, || Ok(&mut second), &mut helpers)?;
    if helpers.elapsed[1].is_none() || first.len() != second.len() || cpu != gpu {
        return Err("padded helper replay mismatch".into());
    }
    Ok(gpu)
}

/// Fresh issuance, including admission and encoding. The helper interval
/// includes packing, transport, validation and conversion back to columns.
/// Times are returned in commitment order, early bits then helpers.
pub fn measure_batches(
    plan: &str,
    values: &str,
    early: bool,
    device: Option<&mut Device<'_>>,
) -> Result<(Vec<u8>, Duration, [Duration; 2]), String> {
    let start = Instant::now();
    let statement = GoldAdmission::new(Mode::Padded, plan)?;
    let mut helpers = Timed {
        device,
        check: false,
        early,
        elapsed: [None; 2],
    };
    let proof = statement.prove_using(values, || File::open("/dev/urandom"), &mut helpers)?;
    Ok((
        proof,
        start.elapsed(),
        [
            helpers.elapsed[0].ok_or("missing early batch")?,
            helpers.elapsed[1].ok_or("missing helper batch")?,
        ],
    ))
}

#[test]
fn helper_failure_stops_issuance() {
    let plan = "NO-NAT-1 64\nv\nv\neq 0 1\n";
    let values = "$values 2 2";
    fn extend(batch: &mut Batch<'_>) {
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
    }

    for (early, fail_at, expected) in [
        (false, 27, &[27][..]),
        (true, 8, &[8][..]),
        (true, 27, &[8, 27][..]),
    ] {
        let mut seen = Vec::new();
        let error = measure_batches(
            plan,
            values,
            early,
            Some(&mut |mut batch| {
                seen.push(batch.columns);
                if batch.columns == fail_at {
                    return Err("transform failed".into());
                }
                extend(&mut batch);
                Ok(())
            }),
        )
        .unwrap_err();
        assert_eq!(error, "transform failed");
        assert_eq!(seen, expected);

        // A complete batch of reduced words can still be wrong. Change
        // just the last evaluation of each batch in turn.
        let error = control_batches(plan, values, early, &mut |mut batch| {
            extend(&mut batch);
            if batch.columns == fail_at {
                let last = batch.output.last_mut().unwrap();
                *last = u64::from(*last == 0);
            }
            Ok(())
        })
        .unwrap_err();
        assert!(
            error.starts_with(&format!("helper mismatch at column {},", fail_at - 1)),
            "{error}"
        );
    }

    for early in [false, true] {
        let mut seen = Vec::new();
        let proof = control_batches(plan, values, early, &mut |mut batch| {
            assert_eq!(batch.tables.is_some(), seen.is_empty());
            seen.push(batch.columns);
            extend(&mut batch);
            Ok(())
        })
        .unwrap();
        assert_eq!(seen, if early { vec![8, 27] } else { vec![27] });
        GoldAdmission::new(Mode::Padded, plan)
            .unwrap()
            .verify_reader(&proof[..])
            .unwrap();
    }
}
