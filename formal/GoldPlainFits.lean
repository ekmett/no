import GoldPlainMix
import GoldEnvelopeAccept

/- The unsalted early proof still uses local quotients for bit
   constraints. Its schedule is the masked equation family with zero
   reserve rows and an identically zero cubic composition mask. -/
namespace No.GoldPlainEarly
open GoldMixHonest (Trace planAt vectorAt)
open GoldCubic (E)
open Goldilocks (F encoding)
open EarlyGeometry (depth)
open Encoding (Bytes)
open GoldMix (Spec)

def Valid (s : Spec) (t : Trace) :=
  let w := GoldMix.width 0 s
  let k := depth w
  (∀ i, Polynomial.Degree (2^k-1) (fun x => t x i)) ∧
    EarlyAgreement.Valid (2^k) (EarlyGeometry.g encoding w)
      (EarlyMasked.residual encoding s k (EarlyGeometry.h encoding w)) (fun i x => t x i)

theorem depths {s : Spec} (room : GoldMix.width 0 s < 2^18) :
    8 ≤ depth (GoldMix.width 0 s) ∧ depth (GoldMix.width 0 s) ≤ 18 := by
  have lo : 231 ≤ GoldMix.width 0 s := by
    change 231 ≤ max s.bytes 231 + 0
    omega
  unfold depth
  have hi : max (GoldMix.width 0 s) 231 < 2^18 := by omega
  have upper := (Nat.log2_lt (by omega : max (GoldMix.width 0 s) 231 ≠ 0)).mpr hi
  have lower : 7 ≤ (max (GoldMix.width 0 s) 231).log2 :=
    (Nat.le_log2 (by omega)).mpr (by omega)
  omega

-- Embed each of the 177 tests from the Goldilocks trace before
-- combining it with the cubic weights. This allows arbitrary weights.
theorem fits {s : Spec} {t : Trace} (room : GoldMix.width 0 s < 2^18)
    (good : Valid s t) (ws : List E) :
    let n := 2^depth (GoldMix.width 0 s)
    Composition.Fits (GoldFriBuild.domain n) (2*n-1) (vectorAt 0 s ws t (fun _ => 0)) := by
  let p := planAt 0 s ws
  have cap : depth p.w ≤ 30 := Nat.le_trans (depths room).2 (by decide)
  have low : Composition.Fits p.xs (2*p.n-1) (Batch.sum (fun _ => 0) (p.weighted t)) := by
    apply HonestFri.mix_degree ⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩
    intro v hv
    obtain ⟨⟨f,weight⟩,mem,rfl⟩ := List.mem_map.mp hv
    obtain ⟨col,hit,rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).1
    exact p.ι.fit (EarlyComplete.column_fits (EarlyGeometry.roots p.e p.w cap)
      (EarlyGeometry.domain p.e p.w cap) (EarlyGeometry.perm p.e p.w cap)
      (EarlyMasked.bound p.e p.s _ _) good.1 good.2 (fun _ _ _ => rfl) col hit)
  change Composition.Fits (GoldFriBuild.domain (2^depth p.w)) (2*p.n-1)
    (MaskedView.mix p.xs (fun _ => 0) (p.weighted t))
  rw [GoldEnvelope.gold_domain _ cap]
  obtain ⟨q,deg,onGrid⟩ := low
  exact ⟨q,deg,fun x hx => (onGrid x hx).trans (if_pos hx).symm⟩

-- Precisely the streams used in this execution. The draw of the
-- weights occurs before computing the mixed vector and its folds.
def Drawn (hash : NativeFri.Suite) (s : Spec) (t : Trace) (late : Bytes) :=
  let w := GoldMix.width 0 s
  let keys := GoldPlainMix.keys hash w t
  let msg := GoldMix.seed late keys ++ "weights".toUTF8.data.toList
  let ctx := GoldMix.context hash.b3 late keys
  ∃ ws, GoldSampler.challenges 177 (hash.b3 msg (8*1024)) = some ws ∧
    ∀ input ∈ GoldFriBuild.inputs hash.b3 (2^depth w) ctx (vectorAt 0 s ws t (fun _ => 0)),
      ∃ b, GoldSampler.challenge (hash.b3 input (8*256)) = some b

theorem drawn {hash : NativeFri.Suite} {s : Spec} {t : Trace} {late : Bytes}
    (weights : ∀ msg, ∃ ws, GoldSampler.challenges 177 (hash.b3 msg (8*1024)) = some ws)
    (folds : ∀ msg, ∃ b, GoldSampler.challenge (hash.b3 msg (8*256)) = some b) :
    Drawn hash s t late := by
  unfold Drawn
  intro w keys msg ctx
  obtain ⟨ws,h⟩ := weights msg
  exact ⟨ws,h,fun input _ => folds input⟩

theorem built {hash : NativeFri.Suite} {s : Spec} {t : Trace} {late : Bytes}
    (law : NativeJoint.Xof hash) (room : GoldMix.width 0 s < 2^18)
    (good : Valid s t) (ok : Drawn hash s t late) :
    let w := GoldMix.width 0 s
    let keys := GoldPlainMix.keys hash w t
    ∃ ws out, GoldMix.weights hash.b3 late keys = some ws ∧
      GoldFriBuild.build hash.b3 (2^depth w) (GoldMix.context hash.b3 late keys)
        (vectorAt 0 s ws t (fun _ => 0)) = some out := by
  intro w keys
  obtain ⟨ws,selected,ready⟩ := ok
  have count : ws.length = 177 := by
    unfold GoldSampler.challenges at selected
    dsimp only at selected
    split at selected
    · rename_i le
      cases selected
      rw [List.length_take,Nat.min_eq_left le]
    · contradiction
  have size (msg n) : (hash.b3 msg n).length = n := law.size .blake msg n
  have result : GoldMix.weights hash.b3 late keys = some ws := by
    simp [GoldMix.weights,size,guard,keys,w,selected,count]
  obtain ⟨lo,hi⟩ := depths room
  have bounds : (GoldMix.context hash.b3 late keys).length = 32 ∧
      256 ≤ 2^depth w ∧ 2^depth w ≤ 2^30 ∧ 2^((2^depth w : Nat).log2) = 2^depth w :=
    ⟨size _ _,Nat.pow_le_pow_right (by decide : 0 < 2) lo,
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans hi (by decide)),
      by rw [Nat.log2_two_pow]⟩
  obtain ⟨out,hit⟩ :=
    GoldFriBuild.available bounds (fits room good ws) (fun m => size m _) ready
  exact ⟨ws,out,result,hit⟩

#print axioms fits
#print axioms drawn
#print axioms built
end No.GoldPlainEarly
