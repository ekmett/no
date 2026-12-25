//! Optional accelerator boundary for the residual tape prover. No device code
//! is linked into the library. Each column must equal the degree < n
//! interpolant of its input evaluated at shift * root^i, for 0 <= i < 4n.
use super::{padding::RATE, Element, Field, Limbs, Table};
use crate::{Layout, Opening, Producer, Proof};
use std::time::{Duration, Instant};

/// All values except the modulus are reduced Montgomery residues, least
/// significant limb first. The inverse generator has order n, root has 4n.
#[repr(C)]
pub struct Domain {
    pub q: Limbs,
    pub one: Limbs,
    pub inverse: Limbs,
    pub root: Limbs,
    pub shift: Limbs,
    pub scale: Limbs,
}

/// Five consecutive columns in each buffer. The caller owns the length.
pub struct Batch<'a> {
    pub domain: Domain,
    pub n: usize,
    pub input: &'a [Limbs],
    pub output: &'a mut [Limbs],
}

type Device<'a> = dyn FnMut(Batch<'_>) -> Result<(), String> + 'a;

fn offload(
    field: &Field,
    table: &mut Table,
    shift: Element,
    run: &mut Device<'_>,
) -> Result<(), String> {
    let n = table[0].len();
    let size = n * RATE;
    let domain = Domain {
        q: field.q,
        one: field.one.0,
        inverse: field.pow(field.generator(n), (n - 1) as u128).0,
        root: field.generator(size).0,
        shift: shift.0,
        scale: field.inverse_size(n).0,
    };
    let input: Vec<_> = table.iter().flatten().map(|x| x.0).collect();
    // The sentinel also detects missing writes, including for zero columns.
    let mut output = vec![field.q; size * table.len()];
    run(Batch {
        domain,
        n,
        input: &input,
        output: &mut output,
    })?;
    if output.iter().any(|&x| !super::sub(x, field.q).1) {
        return Err("unreduced extension value".into());
    }
    for (col, words) in table.iter_mut().zip(output.chunks_exact(size)) {
        col.clear();
        col.extend(words.iter().copied().map(Element));
    }
    Ok(())
}

/// The returned duration covers the entire extension, including domain
/// preparation, host data conversion and any device work or transfers.
pub fn measure(
    opening: Opening<'_>,
    pin: [u8; 32],
    nonce: &[u8; 32],
    device: Option<&mut Device<'_>>,
) -> Result<(Proof, Duration), String> {
    let mut elapsed = Duration::ZERO;
    let proof = opening.prove_using(
        pin,
        nonce,
        Layout::Residual,
        Producer::Tape { stats: false },
        |field, table, shift| {
            let start = Instant::now();
            match device {
                None => field.extend(table, shift)?,
                Some(run) => offload(field, table, shift, run)?,
            }
            elapsed = start.elapsed();
            Ok(())
        },
    )?;
    Ok((proof, elapsed))
}

#[test]
fn transport_requires_reduced_residues_and_preserves_the_cpu_proof() {
    let plan = crate::Plan::parse("NO-NAT-1 16\nv\nv\nv\nmul 0 1 2\neq 2 2\n").unwrap();
    let record = plan.record("$values 3 4 12\n").unwrap();
    let compact = plan.boundary("$values 3 4 12\n").unwrap();
    let opening = || plan.opening(&compact).unwrap();
    let nonce = [37; 32];
    let pin = record.root(&nonce);
    let control = record.prove(pin, &nonce, Producer::Horner).unwrap();
    let wrong = measure(
        opening(),
        pin,
        &[0; 32],
        Some(&mut |_| panic!("invalid pin reached device")),
    );
    assert!(matches!(wrong, Err(msg) if msg == "integer commitment mismatch"));
    // Interpolate two points directly at ±1. This checks the transform
    // interface without a device or the prover's FFT.
    let f = Field::select(&pin).unwrap();
    let mut linear = |batch: Batch<'_>| {
        assert_eq!(batch.n, 2);
        let d = batch.domain;
        for (xy, out) in batch
            .input
            .chunks_exact(2)
            .zip(batch.output.chunks_exact_mut(2 * RATE))
        {
            let (x, y, half) = (Element(xy[0]), Element(xy[1]), Element(d.scale));
            let a = f.mul(f.add(x, y), half);
            let b = f.mul(f.sub(x, y), half);
            let mut t = Element(d.shift);
            for value in out {
                *value = f.add(a, f.mul(b, t)).0;
                t = f.mul(t, Element(d.root));
            }
        }
        Ok(())
    };
    for implementation in [None, Some(&mut linear as &mut Device<'_>)] {
        let (proof, _) = measure(opening(), pin, &nonce, implementation).unwrap();
        assert_eq!(proof.statement, control.statement);
        assert_eq!(proof.proof, control.proof);
    }
    let bad = measure(
        opening(),
        pin,
        &nonce,
        Some(&mut |batch| {
            batch.output.fill(batch.domain.q);
            Ok(())
        }),
    );
    assert!(matches!(bad, Err(msg) if msg.contains("unreduced")));
}
