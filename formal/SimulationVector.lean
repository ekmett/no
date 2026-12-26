import FriEnvelope
import SimulationStep
import GoldEnvelopeAccept

/- One pair of FRI runs from the two independent mixed vectors. Stream
   fallbacks are needed for the oracle even when no frame is released.
   They must never turn a sampling refusal into bytes. -/
namespace No.SimulationVector
open ProtectedPrefix ProtectedSetup
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open SaltedBatch.Schedule (Roots)
open ProtectedDraws (Stream)
open ScalarView.Script (Observation)
open Goldilocks (F)
open GoldCubic (E)
open Encoding (Bytes)

structure Pass (P : Record.Plan) (sel : Selection) where
  late : ProtectedDraws.Stream (Field sel) (height P+1)
  early : ProtectedDraws.Stream E (gold P+1)
  nativeWeights : Option (ProtectedWeights.Native sel)
  goldWeights : Option (List E)
  packet : Option (GoldEnvelope.Native sel)
  folds : Option FriVector.Early

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
  (roots : Roots) (i : FriEnvelope.Input sel)

def drive : Pass P sel :=
  let native := ProtectedWeights.native p P sel u roots i.claim
  let digest := ProtectedDraws.table p P sel u roots i.claim
  let late := digest.bind fun d => FriEnvelope.lateTape p P sel roots i d
  let packet := digest.bind fun d => late.bind (FriEnvelope.nativeAfter p P sel u roots i d)
  let commit := packet.bind (FriEnvelope.commitment p P sel roots i.claim)
  let keys := GoldEnvelope.keys p roots
  let weights := commit.bind fun c => GoldMix.weights p.hash.b3 c keys
  let folds := commit.bind fun c =>
    FriVector.early p.hash.b3 (2^gold P) (GoldMix.context p.hash.b3 c keys) i.early
  ⟨Stream.ofOption late, Stream.ofOption (folds.bind (FriEnvelope.earlyStream (gold P))),
    native,weights,packet,folds⟩

def Pass.ids (a : Pass P sel) := (a.late.ids,a.early.ids)

def Pass.emit (a : Pass P sel) (v : SaltedBatch.Schedule.View) : Option Bytes := do
  let _ ← a.nativeWeights
  let _ ← a.goldWeights
  let parts ← ProtectedWire.Shape.serialize v
  guard (roots.length = 5 ∧ parts.roots = roots.map word)
  let t ← a.packet
  let out ← a.folds
  FriEnvelope.finish p sel roots parts t out

theorem packet :
    (drive p P sel u roots i).packet = FriEnvelope.native p P sel u roots i := by
  unfold drive FriEnvelope.native
  cases ProtectedDraws.table p P sel u roots i.claim <;> rfl

def commit :=
  (FriEnvelope.native p P sel u roots i).bind (FriEnvelope.commitment p P sel roots i.claim)

theorem weights :
    (drive p P sel u roots i).goldWeights =
      (commit p P sel u roots i).bind fun c => GoldMix.weights p.hash.b3 c (GoldEnvelope.keys p roots) := by
  unfold commit
  rw [← packet]
  rfl

theorem folded :
    (drive p P sel u roots i).folds =
      (commit p P sel u roots i).bind fun c =>
        FriVector.early p.hash.b3 (2^gold P) (GoldMix.context p.hash.b3 c (GoldEnvelope.keys p roots)) i.early := by
  unfold commit
  rw [← packet]
  rfl

theorem emit (v : SaltedBatch.Schedule.View) :
    (drive p P sel u roots i).emit p P sel roots v =
      (do let _ ← ProtectedWeights.native p P sel u roots i.claim
          let _ ← (drive p P sel u roots i).goldWeights
          FriEnvelope.render p P sel u roots i (ProtectedWire.Shape.serialize v)) := by
  unfold Pass.emit FriEnvelope.render
  rw [packet,folded]
  unfold commit
  cases h : FriEnvelope.native p P sel u roots i with
  | none => rfl
  | some t =>
    simp only [Option.bind_eq_bind,Option.bind_some,FriEnvelope.context,Option.bind_assoc]
    rfl

variable (o : Observation sel F E)
  (cap : rows P ≤ 2^15) (nz : (layout P).shift sel ≠ 0)
  (late : FriEnvelope.LateFits P sel o.1.2.1)
  (early : FriEnvelope.EarlyFits P o.2.2.2.1)

include cap nz late in
theorem commit_eq :
    commit p P sel u roots (FriEnvelope.input P sel o) = GoldEnvelope.commitment p P sel u roots o.1 := by
  unfold commit
  rw [FriEnvelope.native_eq _ _ _ _ _ _ cap nz late]
  rfl

include cap nz late in
theorem late_eq :
    (drive p P sel u roots (FriEnvelope.input P sel o)).late =
      (ProtectedWeights.streams p P sel u).late roots o := by
  have cert := ProtectedDraws.Profile.cert P sel cap
  rw [Nat.pow_succ'] at cert
  simp only [drive,FriEnvelope.input,FriEnvelope.lateTape,ProtectedDraws.Draws.late,
    ProtectedWeights.streams,ProtectedDraws.build,ProtectedDraws.nativeDraw,
    FriVector.late_eq _ _ _ _ _ cert nz late]
  rfl

include cap nz late early in
theorem early_eq :
    (drive p P sel u roots (FriEnvelope.input P sel o)).early =
      (ProtectedWeights.streams p P sel u).early roots o := by
  let d := drive p P sel u roots (FriEnvelope.input P sel o)
  change Stream.ofOption (d.folds.bind (FriEnvelope.earlyStream (gold P))) = _
  unfold d
  rw [folded,commit_eq _ _ _ _ _ _ cap nz late]
  have earlyHit (c : Bytes) := FriEnvelope.earlyDraw_eq p.hash.b3 c early
  unfold FriEnvelope.earlyDraw at earlyHit
  simp only [Option.bind_eq_bind] at earlyHit
  simp only [Option.bind_assoc,FriEnvelope.input,earlyHit,ProtectedDraws.Draws.early,
    ProtectedWeights.streams,ProtectedDraws.build,GoldEnvelope.context,Option.bind_eq_bind]
  rfl

include cap nz late in
theorem weights_eq :
    (drive p P sel u roots (FriEnvelope.input P sel o)).goldWeights =
      ProtectedWeights.gold p P sel u roots o.1 := by
  rw [weights,commit_eq _ _ _ _ _ _ cap nz late]
  rfl

include cap nz late early in
theorem bytes_eq (v : SaltedBatch.Schedule.View) :
    (drive p P sel u roots (FriEnvelope.input P sel o)).emit p P sel roots v =
      ProtectedWeights.bytes p P sel u roots o v := by
  rw [emit,weights_eq _ _ _ _ _ _ cap nz late,
    FriEnvelope.render_of_degrees _ _ _ _ _ _ cap nz late early]
  rfl

#print axioms late_eq
#print axioms early_eq
#print axioms weights_eq
#print axioms bytes_eq
end No.SimulationVector
