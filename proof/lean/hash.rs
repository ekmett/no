//! Standard unkeyed XOFs for the separate Lean executable.
//! The C shim owns both buffers. No proof or transcript types cross this ABI.
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::slice;

/// # Safety
/// Both buffers must be non-null, initialized, disjoint and valid for
/// their byte lengths for this call. The output is exclusively writable.
#[no_mangle]
pub unsafe extern "C" fn no_blake3_xof(src: *const u8, len: usize, dst: *mut u8, n: usize) {
    // SAFETY: hash.c borrows the input and allocates a fresh output.
    let input = unsafe { slice::from_raw_parts(src, len) };
    let output = unsafe { slice::from_raw_parts_mut(dst, n) };
    blake3::Hasher::new()
        .update(input)
        .finalize_xof()
        .fill(output);
}

/// # Safety
/// The same buffer contract as `no_blake3_xof` applies.
#[no_mangle]
pub unsafe extern "C" fn no_shake256_xof(src: *const u8, len: usize, dst: *mut u8, n: usize) {
    // SAFETY: hash.c borrows the input and allocates a fresh output.
    let input = unsafe { slice::from_raw_parts(src, len) };
    let output = unsafe { slice::from_raw_parts_mut(dst, n) };
    let mut state = Shake256::default();
    state.update(input);
    state.finalize_xof().read(output);
}
