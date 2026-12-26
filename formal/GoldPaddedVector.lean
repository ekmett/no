import GoldPaddedFolds
import SimulationVector
import GoldHonest

/- The native fold determines the protected commitment. Draw the
   early weights now, before constructing the mixed cubic array. The
   final stage resumes from this saved packet and context. -/
namespace No.GoldPaddedVector
open ProtectedPrefix
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
open ProtectedDraws (Stream)
open AdaptiveScaled (Head)
open ScalarView.Script (Observation)
open Goldilocks (F)
open GoldCubic (E)
open Encoding (Bytes)
open SimulationVector (Pass drive)

structure Start (P : Record.Plan) (sel : Selection) where
  late : ProtectedDraws.Stream (Field sel) (height P+1)
  nativeWeights : Option (ProtectedWeights.Native sel)
  packet : Option (GoldEnvelope.Native sel)
  context : Option Bytes

def Start.ok {P sel} (s : Start P sel) : Bool :=
  s.nativeWeights.isSome && s.packet.isSome

structure Prepared (P : Record.Plan) (sel : Selection) where
  late : ProtectedDraws.Stream (Field sel) (height P+1)
  nativeWeights : Option (ProtectedWeights.Native sel)
  goldWeights : Option (List E)
  packet : Option (GoldEnvelope.Native sel)
  context : Option Bytes

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
    (roots : Roots)

private def startWith (claim : Head (Field sel)) (late : Array (Field sel)) : Start P sel :=
  let i : FriEnvelope.Input sel := ⟨claim,late,#[]⟩
  let native := ProtectedWeights.native p P sel u roots claim
  let digest := ProtectedDraws.table p P sel u roots claim
  let phase := digest.bind (GoldPaddedFolds.phase p P sel u roots i)
  let tape := phase.map Prod.fst
  let packet := phase.bind Prod.snd
  let commit := packet.bind (FriEnvelope.commitment p P sel roots claim)
  ⟨Stream.ofOption tape,native,packet,commit⟩

-- The native draw cannot depend on either later root. This is the
-- point where a failing writer may stop before drawing more padding.
def start (bits trace aux : SaltedBatch.Word) (claim : Head (Field sel))
    (late : Array (Field sel)) : Start P sel :=
  startWith p P sel u [bits,trace,aux] claim late

def resume (s : Start P sel) : Prepared P sel :=
  let weights := s.context.bind fun c => GoldMix.weights p.hash.b3 c (GoldEnvelope.keys p roots)
  ⟨s.late,s.nativeWeights,weights,s.packet,s.context⟩

def prepare (claim : Head (Field sel)) (late : Array (Field sel)) : Prepared P sel :=
  resume p P sel roots (startWith p P sel u roots claim late)

theorem resume_eq (a b c d e : SaltedBatch.Word) (claim : Head (Field sel))
    (late : Array (Field sel)) :
    resume p P sel [a,b,c,d,e] (start p P sel u a b c claim late) =
      prepare p P sel u [a,b,c,d,e] claim late := by
  unfold prepare start
  apply congrArg (resume p P sel _)
  rfl

def finish (s : Prepared P sel) (early : Array E) : Pass P sel :=
  let folds := s.context.bind fun c =>
    FriVector.early p.hash.b3 (2^gold P) (GoldMix.context p.hash.b3 c (GoldEnvelope.keys p roots)) early
  ⟨s.late,Stream.ofOption (folds.bind (FriEnvelope.earlyStream (gold P))),
    s.nativeWeights,s.goldWeights,s.packet,folds⟩

theorem refused (s : Start P sel) (bad : s.ok = false) (early : Array E)
    (packets : SaltedBatch.Schedule.View) :
    (finish p P sel roots (resume p P sel roots s) early).emit p P sel roots packets = none := by
  rcases s with ⟨_,_ | native,_ | packet,_⟩ <;>
    simp [Start.ok,finish,resume,Pass.emit] at bad ⊢

theorem finish_eq (i : FriEnvelope.Input sel) :
    finish p P sel roots (prepare p P sel u roots i.claim i.late) i.early =
      drive p P sel u roots i := by
  cases i with
  | mk claim late early =>
    dsimp only [finish,prepare,resume,startWith,drive]
    cases digest : ProtectedDraws.table p P sel u roots claim with
    | none => rfl
    | some d =>
      simp only [Option.bind_some,GoldPaddedFolds.phase_eq]
      rw [show FriEnvelope.lateTape p P sel roots ⟨claim,late,early⟩ d =
        FriEnvelope.lateTape p P sel roots ⟨claim,late,#[]⟩ d from rfl]
      cases tape : FriEnvelope.lateTape p P sel roots ⟨claim,late,#[]⟩ d <;> rfl

theorem weights_eq (o : Observation sel F E) (cap : rows P ≤ 2^15)
    (nz : (layout P).shift sel ≠ 0) (late : FriEnvelope.LateFits P sel o.1.2.1) :
    let i := FriEnvelope.input P sel o
    (prepare p P sel u roots i.claim i.late).goldWeights.getD [] =
      ProtectedWeights.early p P sel u roots o.1 := by
  dsimp only
  rw [ProtectedWeights.early,← SimulationVector.weights_eq p P sel u roots o cap nz late,
    ← finish_eq]
  rfl

section Honest
open ProtectedSetup (Limits Chosen script)
open GoldLateActual (observation)
variable {P sel u} (lim : Limits P) (ok : Chosen P sel u)
  (z : List LateMask.Coin → ScalarView.Script.Data F)
  (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots)
  (x : (script lim ok).Input) (c : SaltedBatch.Coins)

theorem output_eq (fit : GoldEnvelope.Fits P sel u (observation p lim ok z data rs x)) :
    let o := observation p lim ok z data rs x
    let i := FriEnvelope.input P sel o
    let pass := finish p P sel rs (prepare p P sel u rs i.claim i.late) i.early
    pass.ids P sel = GoldHonest.ids p lim ok z data rs x ∧
      pass.emit p P sel rs (GoldHonest.packets p lim ok z data rs x c) =
        GoldHonest.output p lim ok z data rs x c := by
  intro o i
  rw [finish_eq]
  constructor
  · rw [Pass.ids,SimulationVector.late_eq p P sel u rs o lim.native ok.nz fit.late,
      SimulationVector.early_eq p P sel u rs o lim.native ok.nz fit.late fit.early]
    rfl
  · exact SimulationVector.bytes_eq p P sel u rs o lim.native ok.nz fit.late fit.early _
-- The executable writer can supply arbitrary arrays, provided the
-- native and early table builders agree with the observed values.
theorem tables (fit : GoldEnvelope.Fits P sel u (observation p lim ok z data rs x))
    (claim : Head (Field sel)) (late : Array (Field sel)) (early : Array E)
    (head : claim = (FriEnvelope.input P sel (observation p lim ok z data rs x)).claim)
    (native : late = (FriEnvelope.input P sel (observation p lim ok z data rs x)).late)
    (cubic : early = (FriEnvelope.input P sel (observation p lim ok z data rs x)).early) :
    let pass := finish p P sel rs (prepare p P sel u rs claim late) early
    pass.ids P sel = GoldHonest.ids p lim ok z data rs x ∧
      pass.emit p P sel rs (GoldHonest.packets p lim ok z data rs x c) =
        GoldHonest.output p lim ok z data rs x c := by
  subst claim late early
  exact output_eq p lim ok z data rs x c fit
end Honest

#print axioms resume_eq
#print axioms refused
#print axioms finish_eq
#print axioms weights_eq
#print axioms output_eq
#print axioms tables
end No.GoldPaddedVector
