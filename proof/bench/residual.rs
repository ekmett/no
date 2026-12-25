//! Standalone driver for residual.cu. Only this executable links CUDA.
mod products;
use no_proof::{
    field::bench::{measure_stages, Batch, Composition, Domain, Parameters},
    verify_fri, Plan, Producer,
};
use std::{
    ffi::{c_char, c_void, CStr},
    io::Write as _,
    time::Instant,
};

const NONCE: [u8; 32] = [37; 32];
const MAX_N: usize = 16384;

extern "C" {
    fn residual_new(max_n: i32, workspace: *mut *mut c_void, bytes: *mut usize) -> *const c_char;
    fn residual_free(workspace: *mut c_void);
    fn residual_run(
        workspace: *mut c_void,
        n: i32,
        domain: *const Domain,
        input: *const [u64; 4],
        output: *mut [u64; 4],
        ms: *mut f32,
    ) -> *const c_char;
    fn residual_blend(
        workspace: *mut c_void,
        size: i32,
        params: *const Parameters,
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
    fn new() -> Result<(Self, usize), String> {
        let mut workspace = std::ptr::null_mut();
        let mut bytes = 0;
        // SAFETY: both outputs are valid and the workspace is set on success.
        unsafe { check(residual_new(MAX_N as i32, &mut workspace, &mut bytes))? }
        Ok((Self(workspace), bytes))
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

    fn compose(&self, batch: Composition<'_>, ms: &mut [f32; 3]) -> Result<(), String> {
        let size = batch.output.len();
        assert!((8..=4 * MAX_N).contains(&size) && size.is_power_of_two());
        // SAFETY: residual_blend checks the resident length against size
        // and synchronizes all uses of the host buffers before returning.
        unsafe {
            check(residual_blend(
                self.0,
                size as i32,
                &batch.params,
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

fn compare(side: usize, reps: usize, gpu: &Device, first: bool) -> Result<(), String> {
    let (source, full) = products::instance(side);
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
    let mut samples = [Vec::new(), Vec::new(), Vec::new()];
    for r in 0..=reps {
        for i in [(r + 2) % 3, r % 3, (r + 1) % 3] {
            let mut ms = [0.0; 4];
            let mut mix = [0.0; 3];
            let mut run = |batch: Batch<'_>| {
                assert_eq!(batch.n, n);
                gpu.run(batch, &mut ms)
            };
            let mut compose = |batch: Composition<'_>| gpu.compose(batch, &mut mix);
            let start = Instant::now();
            let (proof, [extension, composition]) = measure_stages(
                plan.opening(&compact)?,
                pin,
                &NONCE,
                if i == 0 { None } else { Some(&mut run) },
                if i == 2 { Some(&mut compose) } else { None },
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
            if first && r == 0 && i == 2 {
                eprintln!("first_resident_ns={} first_padded={n}", prove.as_nanos());
                eprintln!("target,side,padded,proof_bytes,up_bytes,down_bytes,upload_ns,factors_ns,fft_ns,download_ns,extension_ns,inverse_ns,blend_ns,readback_ns,composition_ns,prove_ns,linked_ns,sampled_ns");
            }
            if r > 0 {
                let [upload, factors, fft, download] = ms.map(|v| (v * 1e6).round() as u128);
                let [division, blend, readback] = mix.map(|v| (v * 1e6).round() as u128);
                samples[i].push([
                    upload,
                    factors,
                    fft,
                    download,
                    extension.as_nanos(),
                    division,
                    blend,
                    readback,
                    composition.as_nanos(),
                    prove.as_nanos(),
                    linked.as_nanos(),
                    sampled.as_nanos(),
                ]);
            }
        }
    }
    for (i, mut times) in samples.into_iter().enumerate() {
        let target = ["cpu", "cuda", "resident"][i];
        // Bulk column transfers only. The kernels also receive small
        // fixed-size domain parameters, independent of the table size.
        let (up, down) = match i {
            0 => (0, 0),
            1 => (5 * n, 20 * n),
            _ => (5 * n, 24 * n),
        };
        eprint!(
            "{target},{side},{n},{},{},{}",
            control.proof.len(),
            up * 32,
            down * 32
        );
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
    let (gpu, bytes) = Device::new()?;
    eprintln!(
        "setup_ns={} device_bytes={bytes}",
        start.elapsed().as_nanos()
    );
    for (index, side) in sides.into_iter().enumerate() {
        compare(side, reps, &gpu, index == 0)?;
    }
    Ok(())
}
