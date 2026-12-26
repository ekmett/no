//! Standalone CUDA benchmark for public plans. Verify every packet with
//! the ordinary CPU no-gold executable outside the issuance interval.
use no_proof::field::bench::helpers::{control_batches, measure_batches, Batch};
use std::{
    ffi::c_void,
    io::Write,
    path::Path,
    process::{Command, Stdio},
    time::Instant,
};

extern "C" {
    fn helpers_start();
    fn helpers_new(n: i32, tables: *const u64) -> *mut c_void;
    fn helpers_run(w: *mut c_void, columns: i32, input: *const u64, output: *mut u64, ms: *mut f32);
    fn helpers_free(w: *mut c_void);
}

struct Device {
    workspace: *mut c_void,
    n: usize,
}

impl Drop for Device {
    fn drop(&mut self) {
        // SAFETY: one successful helpers_new per device, exclusively owned.
        unsafe { helpers_free(self.workspace) }
    }
}

impl Device {
    fn new(n: usize, tables: &[u64]) -> Self {
        assert!(n.is_power_of_two() && (2..=1 << 18).contains(&n));
        assert_eq!(tables.len(), 5 * n);
        // SAFETY: helpers_new copies exactly 5n words before returning.
        let workspace = unsafe { helpers_new(n as i32, tables.as_ptr()) };
        assert!(!workspace.is_null());
        Self { workspace, n }
    }

    fn run(&mut self, batch: Batch<'_>, ms: &mut [f32; 3]) -> Result<(), String> {
        assert_eq!(batch.n, self.n);
        assert!(matches!(batch.columns, 8 | 27));
        assert_eq!(batch.input.len(), batch.columns * self.n);
        assert_eq!(batch.output.len(), 4 * batch.input.len());
        // SAFETY: the lengths match this workspace. The call synchronizes all
        // work and writes three event intervals before returning.
        unsafe {
            helpers_run(
                self.workspace,
                batch.columns as i32,
                batch.input.as_ptr(),
                batch.output.as_mut_ptr(),
                ms.as_mut_ptr(),
            );
        }
        Ok(())
    }
}

fn verify(checker: &Path, plan: &str, proof: &[u8]) -> Result<(), String> {
    let mut child = Command::new(checker)
        .args(["verify", "padded", plan, "/dev/stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .map_err(|e| e.to_string())?;
    let sent = child.stdin.take().unwrap().write_all(proof);
    let status = child.wait().map_err(|e| e.to_string())?;
    if !status.success() {
        return Err(format!("CPU verification failed ({status})"));
    }
    sent.map_err(|e| e.to_string())
}

fn save_control(path: &Path, proof: &[u8]) -> std::io::Result<()> {
    use std::os::unix::fs::OpenOptionsExt;
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?
        .write_all(proof)
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().collect();
    let early = args.get(1).is_some_and(|arg| arg == "--early");
    let (path, values, count, save) = match &args[1 + usize::from(early)..] {
        [plan, values, count] => (plan, values, count, None),
        [plan, values, count, flag, dest] if flag == "--save-control" => {
            (plan, values, count, Some(Path::new(dest)))
        }
        _ => return Err(
            "usage: bench-helpers [--early] PLAN VALUES POSITIVE_SAMPLES [--save-control NEW_PATH]"
                .into(),
        ),
    };
    let count: usize = count
        .parse()
        .ok()
        .filter(|&n| n > 0)
        .ok_or("invalid sample count")?;
    eprintln!("Use public inputs only. Proofs can disclose witness data.");
    let checker = std::env::current_exe()
        .map_err(|e| e.to_string())?
        .with_file_name("no-gold");
    let plan = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let values = std::fs::read_to_string(values).map_err(|e| e.to_string())?;
    let gpu = std::env::var("CUDA_VISIBLE_DEVICES").map_err(|_| "select one GPU explicitly")?;
    if gpu.is_empty() || gpu.contains(',') {
        return Err("select one GPU explicitly".into());
    }
    let start = Instant::now();
    // SAFETY: no pointer arguments. All CUDA failures terminate the driver.
    unsafe { helpers_start() };
    eprintln!("context_ms={:.3}", start.elapsed().as_secs_f64() * 1e3);

    let mut device = None;
    let proof = control_batches(&plan, &values, early, &mut |batch| {
        if let Some(tables) = batch.tables {
            assert!(device.is_none());
            let start = Instant::now();
            device = Some(Device::new(batch.n, tables));
            eprintln!(
                "rows={} setup_ms={:.3} table_bytes={}",
                batch.n,
                start.elapsed().as_secs_f64() * 1e3,
                std::mem::size_of_val(tables)
            );
        }
        let mut cold = [0.; 3];
        let columns = batch.columns;
        let bytes = std::mem::size_of_val(batch.input);
        device
            .as_mut()
            .ok_or("missing helper tables")?
            .run(batch, &mut cold)?;
        eprintln!(
            "columns={columns} h2d_bytes={bytes} d2h_bytes={} first_h2d_kernel_d2h_ms={cold:?}",
            4 * bytes
        );
        Ok(())
    })?;
    verify(&checker, path, &proof)?;
    eprintln!(
        "control passed {} columns, tape consumption, packet bytes and CPU verification",
        if early { "8 + 27" } else { "27" }
    );
    if let Some(dest) = save {
        save_control(dest, &proof)
            .map_err(|e| format!("cannot write new control file {}: {e}", dest.display()))?;
    }
    let mut device = device.ok_or("missing device control")?;

    let extra = if early {
        ",early_ms,early_h2d_ms,early_kernel_ms,early_d2h_ms"
    } else {
        ""
    };
    println!("sample,backend,proof_bytes,issue_ms,helpers_ms,h2d_ms,kernel_ms,d2h_ms{extra}");
    for i in 0..count {
        for gpu in [i % 2 == 1, i % 2 == 0] {
            let mut ms = [0.; 3];
            let mut bits = [0.; 3];
            let (proof, total, [first, helpers]) = if gpu {
                measure_batches(
                    &plan,
                    &values,
                    early,
                    Some(&mut |batch| {
                        let events = if batch.columns == 8 {
                            &mut bits
                        } else {
                            &mut ms
                        };
                        device.run(batch, events)
                    }),
                )?
            } else {
                measure_batches(&plan, &values, early, None)?
            };
            verify(&checker, path, &proof)?;
            print!(
                "{i},{},{},{:.3},{:.3},{:.3},{:.3},{:.3}",
                if gpu { "cuda" } else { "cpu" },
                proof.len(),
                total.as_secs_f64() * 1e3,
                helpers.as_secs_f64() * 1e3,
                ms[0],
                ms[1],
                ms[2]
            );
            if early {
                print!(
                    ",{:.3},{:.3},{:.3},{:.3}",
                    first.as_secs_f64() * 1e3,
                    bits[0],
                    bits[1],
                    bits[2]
                );
            }
            println!();
        }
    }
    Ok(())
}
