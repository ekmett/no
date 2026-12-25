import RuntimeHash

-- BLAKE3 test-vector input pattern, checked against the upstream portable
-- C implementation. SHAKE256 answers from Python hashlib on the same bytes.
private def check (hash : List UInt8 → Nat → List UInt8)
    (len : Nat) (expected : String) : IO Unit := do
  let input := (List.range len).map (fun i => (i % 251).toUInt8)
  for n in [0, 1, 32, 64, 65, expected.length / 2] do
    let out := hash input n
    let hex := out.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]
    unless hex == expected.toList.take (2*n) do
      throw (IO.userError s!"XOF mismatch for {len} input bytes and {n} output bytes")

def main : IO Unit := do
  check No.RuntimeHash.blake3 0
    ("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262e00f03" ++
     "e7b69af26b7faaf09fcd333050338ddfe085b8cc869ca98b206c08243a26f5487789e8" ++
     "f660afe6c99ef9e0c52b92e7393024a80459cf91f476f9ffdbda7001c22e159b402631" ++
     "f277ca96f2defdf1078282314e763699a31c5363165421cce14d")
  check No.RuntimeHash.shake256 0
    ("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4" ++
     "ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be141e96616fb1" ++
     "3957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853349ec75546f58fb7c2" ++
     "775c38462c5010d846c185c15111e595522a6bcd16cf86f3d122109e3b1fdd94")
  check No.RuntimeHash.blake3 1025
    ("d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444f4c4a2" ++
     "2b4b399155358a994e52bf255de60035742ec71bd08ac275a1b51cc6bfe332b0ef84b4" ++
     "09108cda080e6269ed4b3e2c3f7d722aa4cdc98d16deb554e5627be8f955c98e1d5f95" ++
     "65a9194cad0c4285f93700062d9595adb992ae68ff12800ab67a")
  check No.RuntimeHash.shake256 1025
    ("35c3d95330b0077c02f14876e922c64a447205bc68f447f62092f7369c4dd79a5f4285" ++
     "e6b67154ec95a9336de7eb0379490ed4d7da1c4a65f5e8cdcc7a6249123cfb59eab5e7" ++
     "d381238174f0aa6b49fdd60a54b32cd12bf43886f71db1584ebce48cae48bbc0454035" ++
     "c8b0ccea048ace6e5bd29c397ba135278b2805ed181eb1055035393b5aa13062")
