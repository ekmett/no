import GoldPlainMix
import GoldReady

/- The unblinded early packet contains the FRI prefix and two base
   tables. Only the signed rows and their rotations need paths. -/
namespace No.GoldPlainEarlySize
open Encoding GoldPlainMix
open GoldMixHonest (bits helpers)
open EarlyGeometry (depth)
variable {hash : NativeFri.Suite} {w : Nat}

private theorem emit_length {A : Type} (code : GoldMerkle.Code A) (x : A) :
    (code.emit x).length = (code.degree * code.width) * 8 := by
  simp only [GoldMerkle.Code.emit,GoldMerkle.Code.repr,cells,List.length_flatMap,
    two_bytes,little_length,List.map_const',List.length_map,List.length_ofFn,
    List.sum_replicate_nat]

private theorem table {A : Type} (code : GoldMerkle.Code A) (row : Nat → A)
    {draws : List Nat} (count : draws.length = 512) (limit : depth w ≤ 18) :
    let m := (batch hash w code row draws).length
    m ≤ GoldSizes.batch 20 2048 (code.degree*code.width*8) ∧ m % 8 = 0 := by
  have seen : (GoldMerkle.indices (depth w) draws).length ≤ 2048 := by
    rw [GoldMerkle.indices,List.length_append,List.length_map,GoldSizes.paired_length,count]
    decide
  have width := sized hash w code
  have upper := GoldSizes.payload_le width code.emit (emit_length code) row _
    (GoldMerkle.range _ _) seen
  exact ⟨Nat.le_trans upper (GoldSizes.batch_mono (by omega)),
    GoldSizes.payload_mod width code.emit (emit_length code) row _ _ (by omega) rfl⟩

theorem bound {out : GoldFriBuild.Output} {ctx : Bytes} {V : GoldCubic.E → GoldCubic.E}
    (t : GoldMixHonest.Trace) (depth : EarlyGeometry.depth w ≤ 18)
    (done : GoldFriBuild.build hash.b3 (2^EarlyGeometry.depth w) ctx V = some out) :
    let opening := GoldPlainMix.opening hash w t out
    0 < opening.length ∧ opening.length ≤ 5*2^20-249 ∧ opening.length % 8 = 0 := by
  have stream := GoldEnvelope.scalar_size depth done
  have count := (GoldFriBuild.dimensions done).2
  have first := table (hash:=hash) GoldMerkle.early (bits w t) count depth
  have last := table (hash:=hash) GoldMerkle.late (helpers w t) count depth
  change _ ≤ 786400 ∧ _ at first
  change _ ≤ 1097696 ∧ _ at last
  dsimp only [GoldPlainMix.opening]
  rw [List.length_append,List.length_append]
  omega

#print axioms bound
end No.GoldPlainEarlySize
