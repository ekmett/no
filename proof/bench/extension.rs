//! Optional accelerator boundary for the residual tape prover. No device code
//! is linked into the library. Each column must equal the degree < n
//! interpolant of its input evaluated at shift * root^i, for 0 <= i < 4n.
#[cfg(feature = "experimental-gold")]
pub use super::gold::helpers;
use super::{
    padding::{Blend, RATE},
    Element, Extended, Field, Limbs, Table, ZERO,
};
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

/// Composition is requested only after the committed table fixes the
/// opening point and the tape produces its five claims.
#[repr(C)]
pub struct Parameters {
    pub point: Limbs,
    pub reciprocal: Limbs,
    pub vanishing: [Limbs; 4],
    pub factors: [[Limbs; 5]; 4],
    pub slopes: [Limbs; 5],
    pub bias: Limbs,
}

pub struct Composition<'a> {
    pub params: Parameters,
    pub output: &'a mut [Limbs],
}

type Compose<'a> = dyn FnMut(Composition<'_>) -> Result<(), String> + 'a;

// One row on the extended domain contributes
//    constraint * vanishing_inverse + Σ factors[j] * v[j]
//        + (bias + Σ slopes[j] * v[j]) / (x - point).
// Both the vanishing inverse and the five factors repeat every four rows.
fn parameters(job: &Blend<'_>) -> Parameters {
    let Blend {
        field: f,
        mix,
        point,
        shift,
        size,
        ..
    } = job;
    // The coset has even cardinality. Its product of all (x - point)
    // is point^size - shift^size, nonzero by outside_point.
    let total = f.sub(f.pow(*point, *size as u128), f.pow(*shift, *size as u128));
    let mut bias = ZERO;
    for ([_, _, slope], value) in mix.weights.into_iter().zip(mix.openings) {
        bias = f.sub(bias, f.mul(slope, value));
    }
    Parameters {
        point: point.0,
        reciprocal: f.inverse(total).0,
        vanishing: mix.inverse.map(|x| x.0),
        factors: mix
            .powers
            .map(|power| mix.weights.map(|[a, b, _]| f.add(a, f.mul(b, power)).0)),
        slopes: mix.weights.map(|[_, _, c]| c.0),
        bias: bias.0,
    }
}

struct Timed<'a, 'b> {
    compose: Option<&'a mut Compose<'b>>,
    elapsed: &'a mut Duration,
}

impl Extended for Timed<'_, '_> {
    fn blend(self, job: Blend<'_>) -> Result<Vec<Element>, String> {
        let start = Instant::now();
        let values = if let Some(run) = self.compose {
            let mut output = vec![job.field.q; job.size];
            run(Composition {
                params: parameters(&job),
                output: &mut output,
            })?;
            if output.iter().any(|&x| !super::sub(x, job.field.q).1) {
                return Err("unreduced composition value".into());
            }
            output.into_iter().map(Element).collect()
        } else {
            job.host(None)?
        };
        *self.elapsed = start.elapsed();
        Ok(values)
    }
}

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
    measure_stages(opening, pin, nonce, device, None).map(|(proof, times)| (proof, times[0]))
}

/// Time extension and composition separately, including parameter
/// preparation, transport and validation. A composer must consume the
/// same table produced by the immediately preceding extension.
pub fn measure_stages(
    opening: Opening<'_>,
    pin: [u8; 32],
    nonce: &[u8; 32],
    device: Option<&mut Device<'_>>,
    compose: Option<&mut Compose<'_>>,
) -> Result<(Proof, [Duration; 2]), String> {
    if device.is_none() && compose.is_some() {
        return Err("composition requires a resident extension".into());
    }
    let mut extension = Duration::ZERO;
    let mut composition = Duration::ZERO;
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
            extension = start.elapsed();
            Ok(Timed {
                compose,
                elapsed: &mut composition,
            })
        },
    )?;
    Ok((proof, [extension, composition]))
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
    let resident = std::cell::RefCell::new(Vec::new());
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
        *resident.borrow_mut() = batch.output.to_vec();
        Ok(())
    };
    for implementation in [None, Some(&mut linear as &mut Device<'_>)] {
        let (proof, _) = measure(opening(), pin, &nonce, implementation).unwrap();
        assert_eq!(proof.statement, control.statement);
        assert_eq!(proof.proof, control.proof);
    }
    // Independently divide each row, then compare the complete proof.
    // The accelerator uses one inverse for the entire column instead.
    let mut compose = |batch: Composition<'_>| {
        let d = batch.params;
        let values = resident.borrow();
        let size = batch.output.len();
        assert_eq!(values.len(), 5 * size);
        let mut product = f.one;
        for (i, x) in f.points(size, f.coset_shift(size)).enumerate() {
            let row = std::array::from_fn(|j| Element(values[j * size + i]));
            let [a, b, c, add, mul] = row;
            let s = f.mul(add, f.sub(f.add(a, b), c));
            let m = f.mul(mul, f.sub(f.mul(a, b), c));
            let mut value = f.mul(f.add(s, m), Element(d.vanishing[i % 4]));
            let mut slope = Element(d.bias);
            for (j, v) in row.into_iter().enumerate() {
                value = f.add(value, f.mul(Element(d.factors[i % 4][j]), v));
                slope = f.add(slope, f.mul(Element(d.slopes[j]), v));
            }
            let den = f.sub(x, Element(d.point));
            product = f.mul(product, den);
            batch.output[i] = f.add(value, f.mul(slope, f.inverse(den))).0;
        }
        assert_eq!(f.mul(product, Element(d.reciprocal)), f.one);
        Ok(())
    };
    let (proof, _) = measure_stages(
        opening(),
        pin,
        &nonce,
        Some(&mut linear),
        Some(&mut compose),
    )
    .unwrap();
    assert_eq!(proof.statement, control.statement);
    assert_eq!(proof.proof, control.proof);
    let incomplete = measure_stages(
        opening(),
        pin,
        &nonce,
        Some(&mut linear),
        Some(&mut |_| Ok(())),
    );
    assert!(matches!(incomplete, Err(msg) if msg == "unreduced composition value"));
    // Canonical words must still pass the prover's normal CPU self-check.
    let incorrect = measure_stages(
        opening(),
        pin,
        &nonce,
        Some(&mut linear),
        Some(&mut |batch| {
            batch.output.fill([0; 4]);
            Ok(())
        }),
    );
    assert!(matches!(incorrect, Err(msg) if msg == "quotient composition mismatch"));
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
