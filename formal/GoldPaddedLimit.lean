import GoldPaddedStream

/- Check the native padded byte allowance against the stream budget. -/
namespace No.GoldPaddedStream
open GoldPaddedTape (saltCount)
open ProtectedPrefix (rows)

-- The early domain rounds the strict lower bound up to a power of
-- two. At an exact power of two it must therefore double.
private theorem round_strict (x : Nat) (positive : 2 ≤ x) :
    (x+1).nextPowerOfTwo = 2^(x.log2+1) := by
  have high : x < 2^(x.log2+1) := Nat.lt_log2_self
  obtain ⟨lo,hi⟩ := FriSize.padded_to (k:=x.log2+1) (by omega) (x+1) high
  unfold NativeProjection.size at lo hi
  obtain ⟨j,pow⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (x+1)
  have lt : x.log2 < j := (Nat.log2_lt (by omega)).mpr (by omega)
  exact Nat.le_antisymm (by omega) (pow.symm ▸ Nat.pow_le_pow_right (by decide) lt)

-- Arithmetic of Instance::padded_limit, with the retained payload and
-- active gates of the effective plan. The hypotheses are the existing
-- geometry checks. Each word count and byte subtotal is bounded by
-- the full sum. This result concerns the arithmetic expressions alone.
theorem limit_layout {P : Record.Plan} (lim : ProtectedSetup.Limits P) :
    let active := GoldRequest.active P
    let bytes := GoldRequest.payload P + 3*64
    let late := (active + 4*512 + 1).nextPowerOfTwo
    let n := (max bytes 231 + 2048 + 1).nextPowerOfTwo
    let salts := 4 * (3*n + 2*late)
    let bits := 8 * (n - bytes)
    let native := 2*late + 3*(late-active)
    let helpers := 3*(n-231) + 24*(n-max bytes 231)
    let remaining := helpers + 3*(2*n)
    let words := fun k => 3*(k+256)
    active + 4*512 + 1 ≤ late ∧ late ≤ 2^15 ∧ max bytes 231 + 2048 < n ∧ n ≤ 2^18 ∧
    (∀ k ∈ [salts,bits,native,helpers,remaining], k < 2^32) ∧
    limit P = 3*64 + 32 + 32*salts + 8*words bits + 32*words native + 8*words remaining ∧
    limit P < 2^29 := by
  have count := ProtectedSetup.size_eq P
  have reserve := (GoldRequest.spares_spec P).1
  have late : (GoldRequest.active P + 4*512 + 1).nextPowerOfTwo = rows P := by
    unfold ProtectedPrefix.rows NativeProjection.size at count ⊢
    exact (Nat.max_eq_right (show 2 ≤ (GoldRequest.active P+2049).nextPowerOfTwo by omega)).symm
  let bytes := GoldRequest.scalarBytes P
  let n := ProtectedBytes.earlyRows P
  have tight : max bytes 231 + 2048 < 2^18 := by
    have h : bytes + 2048 < 2^18 := lim.early
    omega
  have early : (max bytes 231 + 2048 + 1).nextPowerOfTwo = n :=
    round_strict _ (by omega)
  have room : max bytes 231 + 2048 < n := Nat.lt_log2_self
  have bound : n ≤ 2^18 := Nat.pow_le_pow_right (by decide)
    (show (max bytes 231 + 2048).log2 < 18 from (Nat.log2_lt (by omega)).mpr tight)
  have salts : 32*saltCount P = 32*(4*n+4*rows P+4*rows P+4*n+4*n) := by
    rw [GoldPaddedTape.salt_count]
    exact ProtectedBytes.length P lim.native
  have cap := lim.native
  dsimp only
  rw [late,show GoldRequest.payload P + 3*64 = bytes from rfl,early]
  refine ⟨by omega,cap,room,bound,?_,?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    omega
  · unfold limit ProtectedBytes.firstCount ProtectedBytes.remaining
    rw [show ProtectedTape.body P = bytes from rfl]
    simp only [n] at *
    omega

#print axioms limit_layout

end No.GoldPaddedStream
