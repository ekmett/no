//! Standalone driver for residual.cu. Only this executable links CUDA.
use no_proof::{
    field::bench::{measure, Batch, Domain},
    verify_fri, Plan, Producer,
};
use std::{
    collections::BTreeMap,
    ffi::{c_char, c_void, CStr},
    fmt::Write,
    io::Write as _,
    time::Instant,
};

const NONCE: [u8; 32] = [37; 32];
const MAX_N: usize = 16384;

extern "C" {
    fn residual_new(max_n: i32, workspace: *mut *mut c_void) -> *const c_char;
    fn residual_free(workspace: *mut c_void);
    fn residual_run(
        workspace: *mut c_void,
        n: i32,
        domain: *const Domain,
        input: *const [u64; 4],
        output: *mut [u64; 4],
        ms: *mut f32,
    ) -> *const c_char;
}

struct Device(*mut c_void);

impl Drop for Device {
    fn drop(&mut self) {
        // SAFETY: new created exactly one workspace and we own it.
        unsafe { residual_free(self.0) }
    }
}

impl Device {
    fn new() -> Result<Self, String> {
        let mut workspace = std::ptr::null_mut();
        // SAFETY: residual_new sets the out pointer on success.
        unsafe { check(residual_new(MAX_N as i32, &mut workspace))? }
        Ok(Self(workspace))
    }

    fn run(&self, batch: Batch<'_>, ms: &mut [f32; 4]) -> Result<(), String> {
        let n = batch.n;
        assert!((2..=MAX_N).contains(&n) && n.is_power_of_two());
        assert_eq!(batch.input.len(), 5 * n);
        assert_eq!(batch.output.len(), 20 * n);
        // SAFETY: the buffers have the checked lengths, the domain has C
        // layout and the call synchronizes before returning to Rust.
        unsafe {
            check(residual_run(
                self.0,
                n as i32,
                &batch.domain,
                batch.input.as_ptr(),
                batch.output.as_mut_ptr(),
                ms.as_mut_ptr(),
            ))
        }
    }
}

// The CUDA entry points return null on success or a static error string.
unsafe fn check(error: *const c_char) -> Result<(), String> {
    if error.is_null() {
        Ok(())
    } else {
        Err(unsafe { CStr::from_ptr(error) }
            .to_string_lossy()
            .into_owned())
    }
}

// The first axis is reconstructed by affine replay. The second is private.
// Sharing equal products keeps the 96 x 96 case under the wire limit.
fn instance(side: usize) -> (String, String) {
    let mut plan = String::from("NO-NAT-1 256\n");
    let mut record = String::from("$values");
    let mut wires = 0;
    let mut declare = |value: usize, zeros| {
        plan.push_str("v\n");
        write!(record, " {value}{}", "0".repeat(zeros)).unwrap();
        wires += 1;
        wires - 1
    };
    let x: Vec<_> = (1..=side + 1).map(|i| declare(i, 32)).collect();
    let y: Vec<_> = (1..=side).map(|j| declare(j, 32)).collect();
    let mut gates = String::new();
    for pair in x.windows(2) {
        writeln!(gates, "add {} {} {}", x[0], pair[0], pair[1]).unwrap();
    }
    let mut products = BTreeMap::new();
    for (i, a) in x[1..].iter().enumerate() {
        for (j, b) in y.iter().enumerate() {
            let value = (i + 2) * (j + 1);
            let z = products.entry(value).or_insert_with(|| declare(value, 64));
            writeln!(gates, "mul {a} {b} {z}").unwrap();
        }
    }
    plan.push_str(&gates);
    record.push('\n');
    (plan, record)
}

fn compare(side: usize, reps: usize, gpu: &Device) -> Result<(), String> {
    let (source, full) = instance(side);
    let plan = Plan::parse(&source)?;
    let compact = plan.boundary(&full)? + "\n";
    let pin = plan.record(&full)?.root(&NONCE);
    let control = plan.record(&full)?.prove(pin, &NONCE, Producer::Horner)?;
    // Binary stdout is compared across host builds by residual.sh.
    let mut out = std::io::stdout().lock();
    out.write_all(&pin).unwrap();
    out.write_all(&control.statement.len().to_le_bytes())
        .unwrap();
    out.write_all(&control.proof.len().to_le_bytes()).unwrap();
    out.write_all(control.statement.as_bytes()).unwrap();
    out.write_all(&control.proof).unwrap();

    let n = (side * side).next_power_of_two().max(2);
    let mut samples = [Vec::new(), Vec::new()];
    for r in 0..=reps {
        for i in [r % 2, 1 - r % 2] {
            let mut ms = [0.0; 4];
            let mut run = |batch: Batch<'_>| {
                assert_eq!(batch.n, n);
                gpu.run(batch, &mut ms)
            };
            let start = Instant::now();
            let (proof, extension) = measure(
                plan.opening(&compact)?,
                pin,
                &NONCE,
                if i == 0 { None } else { Some(&mut run) },
            )?;
            let prove = start.elapsed();
            assert_eq!(proof.statement, control.statement);
            assert!(proof.proof == control.proof, "changed proof at n={n}");
            let verify = |record| verify_fri(pin, &proof.statement, &proof.proof, record);
            let start = Instant::now();
            verify(Some((plan.record(&full)?, &NONCE)))?;
            let linked = start.elapsed();
            let start = Instant::now();
            verify(None)?;
            let sampled = start.elapsed();
            if r > 0 {
                let [upload, factors, fft, download] = ms.map(|v| (v * 1e6).round() as u128);
                samples[i].push([
                    upload,
                    factors,
                    fft,
                    download,
                    extension.as_nanos(),
                    prove.as_nanos(),
                    linked.as_nanos(),
                    sampled.as_nanos(),
                ]);
            }
        }
    }
    for (target, mut times) in ["cpu", "cuda"].into_iter().zip(samples) {
        eprint!("{target},{side},{n},{}", control.proof.len());
        for k in 0..times[0].len() {
            times.sort_unstable_by_key(|s| s[k]);
            eprint!(",{}", times[reps / 2][k]);
        }
        eprintln!();
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1).map(|s| {
        s.parse::<usize>()
            .map_err(|_| format!("invalid integer {s}"))
    });
    let reps = args.next().transpose()?.unwrap_or(3);
    let mut sides = args.collect::<Result<Vec<_>, _>>()?;
    if sides.is_empty() {
        sides = vec![1, 2, 3, 4, 5, 6, 8, 16, 32, 64, 96];
    }
    if reps % 2 != 1 || sides.iter().any(|s| !(1..=96).contains(s)) {
        return Err("expected odd repetitions and sides 1..96".into());
    }
    let start = Instant::now();
    let gpu = Device::new()?;
    eprintln!("setup_ns={}", start.elapsed().as_nanos());
    eprintln!("target,side,padded,proof_bytes,upload_ns,factors_ns,resident_ns,download_ns,extension_ns,prove_ns,linked_ns,sampled_ns");
    for side in sides {
        compare(side, reps, &gpu)?;
    }
    Ok(())
}
