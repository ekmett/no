import GoldBatchSource
import GoldWriterPrivacy

/- Fix the suite before supplying one fresh production tape. Average
   over nonce, keys and physical salt words without charging for them.
   The three rejection scans account for the entire discrepancy. -/
namespace No.GoldWriterBatch
open Encoding (Bytes)
open NativeFri (Suite)
open SingleRelease (Source Original nonces)
open OrdinaryPrivacy (RecordInput)
open ProtectedCausal (base)
open LateMask (Close)
open GoldWriterSpace (Supply Keys bits tail)
open GoldWriterHeader (salts join)
open GoldWriterScan (drawsAt laterIdeal budget)
open GoldWriterPool (average commute)
open GoldView.Script (groups)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} (c : Source P) (supply : Supply P) (h : Suite)
  (w : RecordInput P) (xs : List Nat)

-- The seed lists put salts last. Their order is independent of the
-- sampler order and only changes the enumeration of the finite law.
private theorem move_salts (b : Bytes) (keys : Keys) :
    let f := drawsAt h c w.r.words supply (NativeMerkle.pin b) keys
    ((salts P).flatMap fun ss => f (SimulationStep.table P ss.val)).Perm
      ((bits P).flatMap fun bs => (tail P).flatMap fun pads =>
        supply.tables.flatMap fun t => (base P).independent.map fun salt =>
          GoldPaddedWriter.ideal h c w.r.words ⟨keys.val,NativeMerkle.pin b,salt,bs⟩ t pads) := by
  intro f
  have table := (GoldWriterHeader.table P).flatMap_right f
  rw [List.flatMap_map] at table
  refine table.trans ?_
  apply (commute (base P).independent (bits P) _).trans
  apply groups
  intro bs _
  apply (commute (base P).independent (tail P) _).trans
  apply groups
  intro pads _
  exact MaskedView.swap _ _ _

private theorem by_nonce (valid : Record.check P xs = true) (orig : Original w xs)
    (b : Bytes) (hb : b ∈ nonces) :
    let m := budget P 256
    Close 1 (3*2^256)
      ((LateMask.raw 3).attach.flatMap fun keys => (salts P).flatMap fun ss =>
        (ProverBytes.tape m).map fun body => release c h xs (join b keys ss body))
      ((seeds supply b).map (issue c h w)) := by
  intro m
  have nonce : (NativeMerkle.pin b).val = b := by
    have size : b.length = 32 := LateMask.draw_length hb
    simp [NativeMerkle.pin,size]
  simp only [seeds,List.map_flatMap,List.map_map,Function.comp_def,issue]
  apply average _
    (N:=(salts P).length*(ProverBytes.tape m).length)
    (M:=(bits P).length*((tail P).length*(supply.tables.length*(base P).independent.length)))
  · intro _ _
    simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
  · intro _ _
    simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
  intro keys _
  refine FrameView.permute ?_ (move_salts c supply h w b keys)
  apply average _
    (N:=(ProverBytes.tape m).length)
    (M:=(bits P).length*((tail P).length*supply.tables.length))
  · exact fun _ _ => List.length_map ..
  · intro _ _
    simp only [drawsAt,laterIdeal,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat]
  intro ss _
  have law := (GoldWriterScan.issued h c supply (NativeMerkle.pin b) keys ss
    (L:=256) (by decide) valid orig m (Nat.le_refl _)).symm
  have same : GoldWriterScan.issue h c (NativeMerkle.pin b) keys ss xs =
      fun body => release c h xs (join b keys ss body) := by
    funext body
    rw [GoldWriterScan.issue,nonce,release,GoldPaddedStream.exact]
  rw [same] at law
  exact law

theorem action (valid : Record.check P xs = true) (orig : Original w xs) :
    Close 1 (3*2^256)
      ((ProverBytes.tape (GoldPaddedStream.limit P)).map (release c h xs))
      ((population supply).map (issue c h w)) := by
  let m := budget P 256
  rw [← GoldWriterRelease.allowance, GoldWriterRelease.required]
  have perm := (GoldWriterHeader.tape P m).map (release c h xs)
  apply LateMask.Close.symm
  refine FrameView.permute ?_ perm
  apply LateMask.Close.symm
  simp only [population,List.map_flatMap,List.map_map,Function.comp_def]
  apply average _
    (N:=(LateMask.raw 3).attach.length * ((salts P).length * (ProverBytes.tape m).length))
    (M:=count supply)
  · intro _ _
    simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
  · intro b _
    rw [List.length_map,seeds_length]
  exact by_nonce c supply h w xs valid orig

#print axioms action
end
end No.GoldWriterBatch
