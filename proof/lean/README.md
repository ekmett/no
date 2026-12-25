# Checking a native projection in Lean

Build this optional executable with the project's Rust and Lean toolchains
and a C compiler. From the checkout root, run

```sh
proof/lean/build.sh
cargo build --release --locked --manifest-path proof/Cargo.toml --bin no-replay
r=${CARGO_TARGET_DIR:-proof/target}/release/no-replay
k=proof/lean/.lake/build/bin/no-lean-projection
python3 tests/lean_projection.py "$r" "$k"
```

The test creates fresh native proofs, runs the compiled Lean verifier for
both layouts and both opening encodings, then changes individual inputs.
For an existing proof, supply the same arguments as for the linked Rust
check. Pin the root, plan and complete public statement independently.

```sh
"$k" --verify-projection "$root" "$plan" "$record" "$nonce" "$statement" "$proof"
```

The [driver](CheckProjection.lean) parses the canonical statement with
`NativeFri.parse` and derives the layout from the presence of the active
count, including zero. [NativeProjection](../../formal/NativeProjection.lean)
checks the opening against the pinned root, selects the late prime, checks
the sampled proof and compares the five outside evaluations with the plan.
On a full record it checks side comparisons and omitted definitions exactly.
The sampled proof covers retained ring gates. Compact reconstruction also
checks every integer gate exactly. This public check discloses the assignment.

An invalid input or failed check returns a nonzero status. The nonce must
be 32 bytes and the proof may be at most 2 MiB. This driver allows up to
256 draws per field challenge. Exhaustion rejects, even if a longer stream
would have succeeded. The Rust sampler has no corresponding inner limit.

## Runtime boundary

The optional Lake package imports the formal verifier. Its hash functions
are parameters in the formal library. [RuntimeHash](RuntimeHash.lean) supplies
them only to this executable and its [known-answer checks](HashCases.lean).
The [C shim](hash.c) borrows a Lean byte array and allocates a fresh output.
The [Rust archive](hash.rs) fills it using only unkeyed BLAKE3 XOF and
SHAKE256 from the existing [locked dependencies](../Cargo.lock). The input
is a byte string and the count is in bytes. No statement, transcript,
challenge selection or acceptance logic is delegated to Rust.

The checker trusts the compiler, runtime and these hash implementations.
The build runs vectors covering empty and multi-block input, partial output
and multiple output blocks. These are interoperability checks. The library
axiom audit covers the parameterized Lean definitions and theorems. It does
not prove the linked hash implementations or the executable correct. The
ordinary `no-lean` and formal audit builds are unchanged.
