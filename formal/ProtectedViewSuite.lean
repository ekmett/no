import ProtectedCongruence
import GoldFriSuite
import ProtectedInputs

/- At fixed protected labels, all public requests and arithmetic
   mixtures are invariant under changes in the salted leaf table. -/
namespace No.ProtectedSuite.Agrees
open Encoding
open LinkedComplete (Field)
open NativeProjection (Selection)
open ProtectedPrefix (Prefix)
open ScalarView.Script (Late Observation)
open SaltedBatch.Schedule (Roots)

variable {p : Prefix} {full : NativeFri.Suite} (eq : Agrees p.hash full)
    {P : Record.Plan} (parsed : TextRecord.decodePlan p.source = some P)
    (sel : Selection) (u : Field sel) (roots : Roots)
    (a : AdaptiveScaled.Head (Field sel)) (v : Late sel)

include eq parsed
theorem startEq :
    ProtectedDraws.start {p with hash:=full} P roots = ProtectedDraws.start p P roots := by
  exact eq.pin parsed _

theorem tableEq :
    ProtectedDraws.table {p with hash:=full} P sel u roots a =
      ProtectedDraws.table p P sel u roots a := by
  simp only [ProtectedDraws.table,eq.startEq parsed,eq.binding parsed,eq.rotated_digest]

theorem nativeDraw (V : Field sel → Field sel) :
    ProtectedDraws.nativeDraw {p with hash:=full} P sel u roots a V =
      ProtectedDraws.nativeDraw p P sel u roots a V := by
  simp only [ProtectedDraws.nativeDraw,eq.tableEq parsed,eq.startEq parsed,eq.draw]

theorem nativeWeights :
    ProtectedWeights.native {p with hash:=full} P sel u roots a =
      ProtectedWeights.native p P sel u roots a := by
  simp only [ProtectedWeights.native,eq.startEq parsed,eq.binding parsed,eq.tableEq parsed,
    eq.mix,eq.extraWeights,ProtectedWeights.quotient,eq.quotientWeight]

theorem envelopeNative :
    GoldEnvelope.native {p with hash:=full} P sel u roots v =
      GoldEnvelope.native p P sel u roots v := by
  simp only [GoldEnvelope.native,eq.startEq parsed,eq.tableEq parsed,
    eq.nativeDraw parsed,eq.mix,eq.transcript,eq.scheme]

theorem commitment :
    GoldEnvelope.commitment {p with hash:=full} P sel u roots v =
      GoldEnvelope.commitment p P sel u roots v := by
  simp only [GoldEnvelope.commitment,eq.envelopeNative parsed,eq.startEq parsed,
    eq.late_context]

theorem envelopeContext :
    GoldEnvelope.context {p with hash:=full} P sel u roots v =
      GoldEnvelope.context p P sel u roots v := by
  simp only [GoldEnvelope.context,eq.commitment parsed,eq.gold_context]
  rfl

theorem goldWeights :
    ProtectedWeights.gold {p with hash:=full} P sel u roots v =
      ProtectedWeights.gold p P sel u roots v := by
  simp only [ProtectedWeights.gold,eq.commitment parsed,eq.gold_weights]
  rfl

omit parsed in
theorem goldDraw (g : Nat) (ctx : Bytes) (f : GoldCubic.E → GoldCubic.E) :
    ProtectedDraws.goldDraw full.b3 g ctx f = ProtectedDraws.goldDraw p.hash.b3 g ctx f := by
  unfold ProtectedDraws.goldDraw
  split <;> rename_i hit <;> rw [eq.gold_build] at hit
  · split
    · rfl
    · rename_i other; rw [hit] at other; contradiction
  · split
    · rename_i other; rw [hit] at other; contradiction
    · rename_i out other
      cases Option.some.inj (hit.symm.trans other)
      rfl

theorem streams :
    ProtectedWeights.streams {p with hash:=full} P sel u =
      ProtectedWeights.streams p P sel u := by
  simp only [ProtectedWeights.streams,ProtectedDraws.build,eq.nativeDraw parsed,
    eq.envelopeContext parsed,eq.goldDraw]

variable (o : Observation sel Goldilocks.F GoldCubic.E)

omit parsed in
theorem assemble (P : Record.Plan) (parts : ProtectedWire.Shape.Parts)
    (n : GoldEnvelope.Native sel) (out : GoldFriBuild.Output) :
    GoldEnvelope.assemble {p with hash:=full} P sel roots parts n out =
      GoldEnvelope.assemble p P sel roots parts n out := by
  simp only [GoldEnvelope.assemble,eq.gold_stream]

theorem render (parts : Option ProtectedWire.Shape.Parts) :
    GoldEnvelope.render {p with hash:=full} P sel u roots o parts =
      GoldEnvelope.render p P sel u roots o parts := by
  cases parts with
  | none => simp [GoldEnvelope.render]
  | some parts =>
    apply Option.ext
    intro b
    rw [GoldEnvelope.render_iff,GoldEnvelope.render_iff]
    simp only [eq.envelopeNative parsed,eq.envelopeContext parsed,
      eq.gold_build,eq.assemble,eq.raw parsed]

theorem bytes (packets : SaltedBatch.Schedule.View) :
    ProtectedWeights.bytes {p with hash:=full} P sel u roots o packets =
      ProtectedWeights.bytes p P sel u roots o packets := by
  simp only [ProtectedWeights.bytes,eq.nativeWeights parsed,eq.goldWeights parsed,
    eq.render parsed]

#print axioms streams
#print axioms nativeWeights
#print axioms goldWeights
#print axioms envelopeContext
#print axioms bytes
end No.ProtectedSuite.Agrees
