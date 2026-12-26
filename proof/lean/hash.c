#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <string.h>
#include <unistd.h>

typedef void xof(const uint8_t *, size_t, uint8_t *, size_t);
extern xof no_blake3_xof;
extern xof no_shake256_xof;

static lean_obj_res hash(xof *fill, b_lean_obj_arg input, b_lean_obj_arg count) {
    // ByteArray lengths and small Nat values fit Rust's isize. Check before
    // unboxing so a large request can never wrap to a shorter output.
    size_t len = lean_sarray_size(input);
    if (len > PTRDIFF_MAX || !lean_is_scalar(count))
        lean_internal_panic_out_of_memory();
    size_t n = lean_unbox(count);
    lean_object *result = lean_alloc_sarray(1, n, n);
    uint8_t *out = lean_sarray_cptr(result);
    // Rust's mutable slice requires initialized bytes even for a write-only XOF.
    memset(out, 0, n);
    fill(lean_sarray_cptr(input), len, out, n);
    return result;
}

lean_obj_res no_lean_blake3(b_lean_obj_arg input, b_lean_obj_arg count) {
    return hash(no_blake3_xof, input, count);
}

lean_obj_res no_lean_shake256(b_lean_obj_arg input, b_lean_obj_arg count) {
    return hash(no_shake256_xof, input, count);
}

// Only the optional producer calls this, after the proof has been built.
lean_obj_res no_lean_write_fresh(b_lean_obj_arg path, b_lean_obj_arg bytes, lean_obj_arg world) {
    (void)world;
    int fd = open(lean_string_cstr(path), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
    if (fd >= 0) {
        size_t left = lean_sarray_size(bytes);
        const uint8_t *p = lean_sarray_cptr(bytes);
        while (left) {
            ssize_t n = write(fd, p, left);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) break;
            p += n;
            left -= (size_t)n;
        }
        if (close(fd) == 0 && !left)
            return lean_io_result_mk_ok(lean_box(0));
    }
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("cannot write fresh proof file")));
}
