import GoldRefusals

/- A refusal and a successful emission are disjoint on every view.
   The converse uses the physical size bounds and honest geometry. -/
namespace No.GoldEnvelope
open Encoding ProtectedPrefix
open ProtectedDraws (start table nativeDraw)
open ProtectedWire.Shape (Parts serialize)
open SaltedBatch.Schedule (Roots)
open ScalarView.Script (Observation)
open NativeProjection (Selection)
open LinkedComplete (Field)
open Goldilocks (F)
open GoldCubic (E)
noncomputable section

section
open GoldFriBuild GoldFri HonestFri
open CausalFri (Strategy)

private theorem played {hash : GoldFri.Hash} {g s : E} {msg : Bytes}
    {d : Nat} {V : E → E} {a : Strategy E d V} {result}
    (ok : play hash g s msg a = some result) :
    ∀ m ∈ requests hash g s msg a, GoldSampler.challenge (hash m (8*256)) ≠ none := by
  induction a generalizing g s msg result with
  | last => simp [requests]
  | @step r f next fold more ih =>
    rw [play] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,success,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,rest,_⟩ := Option.bind_eq_some_iff.mp ok
    rw [requests,List.forall_mem_cons,success]
    exact ⟨by simp,ih b rest⟩

private theorem played_all {hash : GoldFri.Hash} {n : Nat} {ctx : Bytes}
    {V : E → E} {out : Output} (ok : build hash n ctx V = some out) :
    ∀ m ∈ inputs hash n ctx V, GoldSampler.challenge (hash m (8*256)) ≠ none := by
  unfold build at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i fit
  obtain ⟨_,ran,_⟩ := Option.bind_eq_some_iff.mp ok
  unfold inputs
  rw [dif_pos fit]
  exact played ran
end

variable {p : Prefix} {P : Record.Plan} {sel : Selection} {u : Field sel}
  {r : Roots} {o : Observation sel F E} {parts : Parts} {packets : SaltedBatch.Schedule.View}

private theorem sampled {a : AdaptiveScaled.Head (Field sel)} {base d ws}
    (hb : binding p P (start p P r) (word (r[1]?.getD 0)) (word (r[2]?.getD 0)) = some base)
    (hd : table p P sel u r a = some d)
    (ok : ProtectedWeights.native p P sel u r a = some ws) :
    ¬WeightStop p P sel u r a base d := by
  unfold ProtectedWeights.native at ok
  dsimp only at ok
  rw [hb] at ok
  simp only [Option.bind_eq_bind,Option.bind_some,hd] at ok
  obtain ⟨w,first,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,second,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,third,_⟩ := Option.bind_eq_some_iff.mp ok
  intro bad
  rcases bad with stop | ⟨_,_,stop|⟨_,_,stop⟩⟩
  · rw [stop] at first; contradiction
  · rw [stop] at second; contradiction
  · rw [stop] at third; contradiction

theorem disjoint {b : Bytes} (ok : ProtectedWeights.bytes p P sel u r o packets = some b) :
    ¬ Refused p P sel u r o := by
  obtain ⟨nativeOK,goldOK,tape,_,_,ctx,out,_,_,hc,built,_⟩ :=
    ProtectedWeights.revealed _ _ _ _ _ _ ok
  rintro ⟨base,d,hb,hd,bad|⟨_,_,bad|⟨c,ran,stop⟩⟩⟩
  · exact sampled hb hd nativeOK bad
  · rw [bad.1] at tape; contradiction
  · rcases stop with failed | ⟨_,m,used,failed⟩
    · rw [ProtectedWeights.gold,ran] at goldOK
      simp only [GoldMix.weights,Option.bind_eq_bind,Option.bind_some,failed,
        Option.bind_none] at goldOK
      obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp goldOK
      contradiction
    · rw [context,ran] at hc
      cases hc
      exact played_all built m used failed

theorem emits_iff (size : ∀ m n, (p.hash.b3 m n).length = n)
    (limit : ProtectedSetup.Limits P) (fit : Fits P sel u o) (nonce : p.nonce.length = 32)
    (nz : (layout P).shift sel ≠ 0) (small : GoldParts.Bounded parts)
    (rows : serialize packets = some parts) (five : r.length = 5)
    (agrees : parts.roots = r.map word) :
    (ProtectedWeights.bytes p P sel u r o packets).isSome ↔ ¬Refused p P sel u r o := by
  constructor
  · intro sent
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp sent
    exact disjoint ok
  · intro live
    obtain ⟨⟨_,a⟩,⟨_,b⟩,fit⟩ := (complete r size limit fit nonce nz small).resolve_right live
    simp only [ProtectedWeights.bytes,rows,a,b,Option.bind_eq_bind,Option.bind_some]
    exact (success p P sel u r o parts five agrees).mpr fit

#print axioms disjoint
#print axioms emits_iff
end
end No.GoldEnvelope
