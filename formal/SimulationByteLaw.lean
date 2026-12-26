import SimulationBytes
import GoldWriterExtension

/- The byte allowance is fixed by the public shape and observer
   budget. The ideal conditional populations can have different
   sizes for different selected fields. -/
namespace No.SimulationBytes
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeWorld (hashes)
open SingleRelease (Source Space Index Observation Allocated Logs)
open ProverBytes (tape)
open SimulationIndexed (Action)
open SimulationStep (sites words table)
open SimulationFields (need)
open SimulationWords (labels stream)
open GoldWriterScan (overhead)
open LateMask (Close)
open GoldView.Script (groups)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A B : Type}

private theorem block {A X D : Type} {n m : Nat} {xs : List X}
    {read : Bytes → D} {decode : X → D}
    (perm : ((tape n).map read).Perm (xs.map decode)) (k : D → Bytes → A) :
    ((tape (n + m)).map fun b => k (read (b.take n)) (b.drop n)).Perm
      (xs.flatMap fun x => (tape m).map (k (decode x))) := by
  have law := perm.flatMap_right (fun d => (tape m).map (k d))
  rw [List.flatMap_map,List.flatMap_map] at law
  apply List.Perm.trans _ law
  rw [tape,FrameView.split_draws,List.map_flatMap]
  apply GoldView.Script.groups
  intro b hit
  have len := LateMask.draw_length hit
  simp only [List.map_map,Function.comp_def,List.take_left' len,List.drop_left' len]
  exact .refl _

def distribution (c : Source P) (s : Space P) (budget L : Nat) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A) :=
  s.suites.flatMap fun x =>
    (tape (size P budget L)).map (replay c (hashes x) budget before after)

theorem positive (c : Source P) (s : Space P) (budget L : Nat) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A) :
    0 < (distribution c s budget L before after).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map,ProverBytes.size]
  exact Nat.pow_pos (by decide)

variable (c : Source P) (budget L : Nat) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A)

private def worlds (P : Record.Plan) (budget : Nat) : List SimulationDemand.World :=
  (words P).flatMap fun ls => (SimulationBackground.seeds budget).map (ls,·)

private def trial (a : Action c A) :=
  (words P).flatMap fun salt =>
    (tape (need P L)).map fun bs => finish a (table P salt) bs

private def sampled (i : Index) (w : SimulationDemand.World) :=
  trial c L (SimulationIndexed.run c (hashes i.1) i.2 budget before after (table P w.1) w.2)

private theorem rearrange (s : Space P) :
    (distribution c s budget L before after).Perm
      (s.indices.flatMap fun i => (worlds P budget).flatMap (sampled c budget L before after i)) := by
  rw [SingleRelease.Space.indices,List.flatMap_assoc]
  apply groups
  intro x _
  rw [List.flatMap_map]
  let branch := fun b ls bg =>
    SimulationIndexed.run c (hashes x) b budget before after ls bg
  let width := 32*sites P
  let next := fun b ls bg (zs : Bytes) =>
    finish (branch b ls bg) (labels P ⟨(zs.take width).toArray⟩) (zs.drop width)
  let more := fun b ls (ys : Bytes) =>
    next b ls (stream ⟨(ys.take (32*budget)).toArray⟩) (ys.drop (32*budget))
  let body := fun b (xs : Bytes) =>
    more b (labels P ⟨(xs.take width).toArray⟩) (xs.drop width)
  apply (block (n:=32) (m:=width+(32*budget+(width+need P L)))
    (read:=id) (decode:=id) (xs:=SingleRelease.nonces) (.refl _) body).trans
  apply groups
  intro b _
  rw [worlds,List.flatMap_assoc]
  have tab := SimulationWords.table c.limits
  apply (block (m:=32*budget+(width+need P L)) tab (more b)).trans
  apply groups
  intro ls _
  rw [List.flatMap_map]
  have back : ((tape (32*budget)).map fun xs => stream ⟨xs.toArray⟩).Perm
      ((SimulationBackground.seeds budget).map id) := by
    rw [List.map_id]; exact SimulationWords.background budget
  apply (block (m:=width+need P L) back (next b (table P ls))).trans
  apply groups
  intro draw _
  exact block (m:=need P L) tab (finish (branch b (table P ls) draw))

private theorem live_words (P : Record.Plan) : 0 < (words P).length := by
  rw [words,Sampling.total,List.length_finRange]
  exact Nat.pow_pos (Nat.two_pow_pos _)

private theorem trial_length (a : Action c A) :
    (trial c L a).length = (words P).length * (tape (need P L)).length := by
  simp only [trial,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

private theorem live_trial (a : Action c A) : 0 < (trial c L a).length := by
  rw [trial_length,ProverBytes.size]
  exact Nat.mul_pos (live_words P) (Nat.pow_pos (by decide))

-- Only a selected continuation can exhaust its two field scans.
-- Map an actual shortage to the supplied fallback, without conditioning
-- either side on emission or on a particular stopping time.
private theorem action (range : L ≤ 512) (a : Action c A) :
    Close 1 (2*overhead L) (trial c L a) a.law := by
  cases a with
  | done result =>
    have h := GoldWriterScan.fixed (n:=need P L) (e:=2*overhead L)
      result [()] _ (Nat.le_refl _)
    apply ProtectedCounts.close_copies h.symm (live_words P)
    simp only [trial,finish,List.flatMap_def,List.map_const',ProverBytes.Draw.copiesOf]
    exact .refl _
  | draw s fail send =>
    have h := SimulationFields.law c.limits s.2.property range _ (Nat.le_refl _)
    rw [trial,Action.law]
    apply GoldWriterPool.average (words P) _ _ (fun _ _ => List.length_map ..)
      (fun _ _ => List.length_map ..)
    intro salt _
    have lifted := h.symm.map (fun z => match z with
      | none => fail ()
      | some t => send (table P salt) t)
    simpa only [List.map_map,Function.comp_def,finish] using lifted

private theorem mix {X I : Type} (is : List I) (f g : I → List X) {n e : Nat}
    (live : 0 < (DependentMixture.mix is g).length)
    (pos : ∀ i, 0 < (f i).length) (len : ∀ i, (f i).length = n)
    (close : ∀ i, Close 1 e (f i) (g i)) :
    Close 1 e (is.flatMap f) (DependentMixture.mix is g) := by
  apply ProtectedCounts.uniform_mix _ _ _ _ (fun i _ => len i) (fun i _ => close i)
  intro i hi
  refine ⟨pos i, List.length_pos_iff.mpr ?_⟩
  intro empty
  rw [DependentMixture.empty_fiber hi empty] at live
  exact Nat.not_lt_zero _ live

private theorem selected (range : L ≤ 512) (s : Space P) (i : Index) :
    Close 1 (2*overhead L) ((worlds P budget).flatMap (sampled c budget L before after i))
      (SimulationDemand.fiber budget before after c i) := by
  have enough := (SimulationDemand.fiber_live budget before after c s i).1
  apply mix (worlds P budget) _ _ enough (fun _ => live_trial c L _) (fun _ => trial_length c L _)
  intro w
  rw [← SimulationIndexed.run_eq]
  exact action c L range _

-- First compare to the same simulation with exact conditional field
-- draws. The outer suite and nonce keep their original multiplicities.
theorem demand (s : Space P) (range : L ≤ 512) :
    Close 1 (2*overhead L) (distribution c s budget L before after)
      (SimulationDemand.ideal budget before after c s) := by
  apply LateMask.Close.symm
  apply FrameView.permute _ (rearrange c budget L before after s).symm
  apply LateMask.Close.symm
  apply mix s.indices _ _ (SimulationDemand.ideal_live budget c s) (n:=(worlds P budget).length *
    ((words P).length * (tape (need P L)).length)) _ _
    (selected c budget L before after range s)
  · intro _
    apply SaltedBatch.Schedule.positive_flat
    · apply SaltedBatch.Schedule.positive_flat (live_words _)
      intro _
      rw [List.length_map]
      exact SimulationBackground.live _
    intro _
    exact live_trial c L _
  · intro _
    simp only [sampled,List.length_flatMap,trial_length,List.map_const',List.sum_replicate_nat]

variable {before after L} (s : Space P) (f : RawManifest.Profile before after)

-- The finite oracle support is needed to compare laws only. No table
-- of all possible post-release queries is constructed by replay.
theorem approximates {a k} (ok : Allocated c s a k) (logs : Logs f s) (range : L ≤ 512) :
    Close 1 (2*overhead L) (distribution c s f.N L before after)
      (SimulationRelease.ideal f.N before after c s) :=
  SimulationDemand.replace (SimulationDemand.ideal_live f.N c s)
    (demand c f.N L before after s range)
    (fun event => (SimulationDemand.ideal_eq c s f ok logs event).symm)

#print axioms positive
#print axioms demand
#print axioms approximates
end
end No.SimulationBytes
