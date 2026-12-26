import PublicPrefix
import LateSupport
import GoldHonest
import GoldFriSupport

/- Finite public dependence of the honest padded release. Only a successful
   intermediate digest is used to construct its successors. The same bound
   applies on every refusal branch and for every choice of private coins. -/
namespace No.PublicSupport
open Encoding
open LinkedComplete (Field)
open NativeProjection (Selection)
open ProtectedPrefix (Prefix word height)
open ProtectedSetup (Limits Chosen script)
open ProtectedDraws (table start)
open ScalarView.Script (Late Observation)
open SaltedBatch.Schedule (Roots)
open GoldLateActual (observation)
open Goldilocks (F)
open GoldCubic (E)

private theorem step {A B : Type} {v : Option A} {f g : A → Option B}
    (next : ∀ x, v = some x → f x = g x) : (v >>= f) = (v >>= g) := by
  cases v with
  | none => rfl
  | some x => exact next x rfl

variable {p : Prefix} {P : Record.Plan} {full : NativeFri.Suite} {L : Nat}
    {sel : Selection} {u : Field sel} {roots : Roots} {a : AdaptiveScaled.Head (Field sel)}
    {v : Late sel}

private theorem base_size {pin x y b : Bytes}
    (hit : ProtectedPrefix.binding p P pin x y = some b) : b.length = 32 := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  simpa [guard] using ok

private theorem commit_size {b : Bytes}
    (hit : GoldEnvelope.commitment p P sel u roots v = some b) : b.length = 32 := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  simpa [guard] using ok

private theorem table_size {b : Bytes} (hit : table p P sel u roots a = some b) : b.length = 32 := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  simpa [guard] using ok

private theorem sameStream {base : NativeFri.Suite} (eq : Agree L base full) (room : 8192 ≤ L)
    (g : Nat) (ctx : Bytes) (f : E → E) :
    ProtectedDraws.goldDraw full.b3 g ctx f = ProtectedDraws.goldDraw base.b3 g ctx f := by
  unfold ProtectedDraws.goldDraw
  split <;> rename_i hit <;> rw [eq.gold_build room] at hit
  · split
    · rfl
    · rename_i other; rw [hit] at other; contradiction
  · split
    · rename_i other; rw [hit] at other; contradiction
    · rename_i out other
      cases Option.some.inj (hit.symm.trans other)
      rfl

namespace Agree
variable (eq : Agree L p.hash full) (le : prefixSize P p.source p.fuel ≤ L)
    (nonce : p.nonce.length = 32) (room : 8192 + p.fuel*32 + 64*(height P+1) ≤ L)
    (sel : Selection) (u : Field sel) (roots : Roots)
    (a : AdaptiveScaled.Head (Field sel)) (v : Late sel)

include eq in
private theorem start_size (P : Record.Plan) : (start p P roots).length = 32 :=
  eq.left.size .blake _ _

include eq le in
private theorem baseEq :
    ProtectedPrefix.binding {p with hash:=full} P (start p P roots)
        (word (roots[1]?.getD 0)) (word (roots[2]?.getD 0)) =
      ProtectedPrefix.binding p P (start p P roots)
        (word (roots[1]?.getD 0)) (word (roots[2]?.getD 0)) :=
  eq.binding le (eq.start_size roots P) (little_length ..) (little_length ..)

include eq le nonce room

private theorem tableEq :
    table {p with hash:=full} P sel u roots a = table p P sel u roots a := by
  simp only [table,eq.startEq le nonce,eq.baseEq le]
  apply step
  intro b hit
  rw [eq.rotated_digest _ _ _ _ _ (by omega) (base_size hit)]

private theorem nativeDraw (V : Field sel → Field sel) :
    ProtectedDraws.nativeDraw {p with hash:=full} P sel u roots a V =
      ProtectedDraws.nativeDraw p P sel u roots a V := by
  simp only [ProtectedDraws.nativeDraw,eq.tableEq le nonce room,eq.startEq le nonce]
  apply step
  intro t hit
  exact eq.draw _ _ _ _ _ _ _ _ _ (by omega) (eq.start_size roots P) (table_size hit)

private theorem nativeWeights :
    ProtectedWeights.native {p with hash:=full} P sel u roots a =
      ProtectedWeights.native p P sel u roots a := by
  simp only [ProtectedWeights.native,eq.startEq le nonce,eq.baseEq le,eq.tableEq le nonce room]
  apply step
  intro b bind
  apply step
  intro t hit
  have len := table_size hit
  rw [eq.mix _ _ _ _ _ _ (by omega) (eq.start_size roots P) len]
  apply step
  intro ws _
  rw [eq.extraWeights _ _ _ _ _ _ _ (by omega) (base_size bind)]
  apply step
  intro more _
  unfold ProtectedWeights.quotient
  rw [eq.quotientWeight p.fuel _ (by omega) len]

private theorem envelopeNative :
    GoldEnvelope.native {p with hash:=full} P sel u roots v =
      GoldEnvelope.native p P sel u roots v := by
  simp only [GoldEnvelope.native,eq.startEq le nonce,eq.tableEq le nonce room,
    eq.nativeDraw le nonce room]
  apply step
  intro t hit
  apply step
  intro tape _
  have len := table_size hit
  have hp := eq.start_size roots P
  rw [eq.mix _ _ _ _ _ _ (by omega) hp len]
  apply step
  intro ws _
  rw [eq.transcript _ _ _ _ _ _ _ _ _ _ _ (by omega) hp len,
    eq.scheme _ _ _ _ (by omega)]

private theorem commitment :
    GoldEnvelope.commitment {p with hash:=full} P sel u roots v =
      GoldEnvelope.commitment p P sel u roots v := by
  simp only [GoldEnvelope.commitment,eq.envelopeNative le nonce room,eq.startEq le nonce]
  apply step
  intro n hit
  obtain ⟨t,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact eq.late_context _ _ _ _ _ _ _ _ _ _ (l:=height P) (by omega)
    (eq.start_size roots P) (little_length ..) (little_length ..) rfl
    (lateShape (fun m => eq.left.size .blake m 32) (table_size read))

private theorem envelopeContext :
    GoldEnvelope.context {p with hash:=full} P sel u roots v =
      GoldEnvelope.context p P sel u roots v := by
  simp only [GoldEnvelope.context,eq.commitment le nonce room]
  apply step
  intro c hit
  rw [eq.gold_context (by omega) _ _ (commit_size hit)]
  rfl

private theorem goldWeights :
    ProtectedWeights.gold {p with hash:=full} P sel u roots v =
      ProtectedWeights.gold p P sel u roots v := by
  simp only [ProtectedWeights.gold,eq.commitment le nonce room]
  apply step
  intro c hit
  exact eq.gold_weights (by omega) _ _ (commit_size hit)

private theorem bothStreams :
    ProtectedWeights.streams {p with hash:=full} P sel u =
      ProtectedWeights.streams p P sel u := by
  simp only [ProtectedWeights.streams,ProtectedDraws.build,eq.nativeDraw le nonce room,
    eq.envelopeContext le nonce room,sameStream eq (by omega)]

omit le nonce in
private theorem assemble (parts : ProtectedWire.Shape.Parts)
    (n : GoldEnvelope.Native sel) (out : GoldFriBuild.Output) :
    GoldEnvelope.assemble {p with hash:=full} P sel roots parts n out =
      GoldEnvelope.assemble p P sel roots parts n out := by
  simp only [GoldEnvelope.assemble,eq.gold_stream (by omega)]

private theorem render (o : Observation sel F E) (parts : Option ProtectedWire.Shape.Parts) :
    GoldEnvelope.render {p with hash:=full} P sel u roots o parts =
      GoldEnvelope.render p P sel u roots o parts := by
  cases parts with
  | none => simp [GoldEnvelope.render]
  | some parts =>
    apply Option.ext
    intro b
    rw [GoldEnvelope.render_iff,GoldEnvelope.render_iff]
    simp only [eq.envelopeNative le nonce room,eq.envelopeContext le nonce room,
      eq.gold_build (by omega),eq.assemble room,eq.raw le]

private theorem bytes (o : Observation sel F E) (packets : SaltedBatch.Schedule.View) :
    ProtectedWeights.bytes {p with hash:=full} P sel u roots o packets =
      ProtectedWeights.bytes p P sel u roots o packets := by
  simp only [ProtectedWeights.bytes,eq.nativeWeights le nonce room,eq.goldWeights le nonce room,
    eq.render le nonce room]

private theorem weights :
    ProtectedWeights.weights {p with hash:=full} P sel u = ProtectedWeights.weights p P sel u := by
  funext r h
  rw [ProtectedWeights.weights,ProtectedWeights.weights,eq.nativeWeights le nonce room]

private theorem early :
    ProtectedWeights.early {p with hash:=full} P sel u = ProtectedWeights.early p P sel u := by
  funext r l
  rw [ProtectedWeights.early,ProtectedWeights.early,eq.goldWeights le nonce room]

variable {sel : Selection} {u : Field sel} (lim : Limits P) (ok : Chosen P sel u)

-- Give the common policy type explicitly to keep the kernel from
-- normalizing two complete scripts when comparing their types.
theorem policy :
    @Eq (Roots → AdaptiveScaled.Policy (script lim ok).late)
      (ProtectedPrivacy.run {p with hash:=full} lim ok).c.policy
      (ProtectedPrivacy.run p lim ok).c.policy := by
  let pol := ProtectedDraws.Profile.policy (ProtectedPrivacy.run p lim ok) lim.native
  have same := congr (congrArg pol (eq.bothStreams le nonce room sel u)) (eq.weights le nonce room sel u)
  exact same

variable (z : List LateMask.Coin → ScalarView.Script.Data F)
    (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots) (x : (script lim ok).Input)
    (c : SaltedBatch.Coins)

private theorem obs :
    observation {p with hash:=full} lim ok z data rs x =
      observation p lim ok z data rs x := by
  let emit := fun pol e (d : ProtectedDraws.Draws sel (height P) (ProtectedPrefix.gold P)) =>
    AdaptiveMerkle.emit (script lim ok) pol e (d.observer (script lim ok)) z data rs x
  have same := congr (congr (congrArg emit (eq.policy le nonce room lim ok))
    (eq.early le nonce room sel u)) (eq.bothStreams le nonce room sel u)
  exact same

theorem output :
    GoldHonest.output {p with hash:=full} lim ok z data rs x c =
      GoldHonest.output p lim ok z data rs x c := by
  let draw := fun pair : List Nat × List Nat =>
    let s := ProtectedBatch.schedule (height P) (ProtectedPrefix.gold P)
    (s.select (ProtectedBatch.choice _ _ pair.1 pair.2)).packets c
      (GoldHonest.rows p lim ok z data x) c.opened
  have packed (w : Prefix) :
      GoldHonest.packets w lim ok z data rs x c =
        draw (GoldHonest.ids w lim ok z data rs x) := by
    unfold GoldHonest.packets observation
    dsimp only
    rw [ProtectedPrivacy.actual w lim ok rs z data x]
    rfl
  rw [GoldHonest.output,GoldHonest.output,eq.bytes le nonce room,packed,packed,
    GoldHonest.ids,GoldHonest.ids,eq.obs le nonce room,eq.bothStreams le nonce room]

end Agree

-- This envelope depends only on the public plan, source and retry fuel.
-- No prefix or opening log, branch, or proof-byte length is an input.
theorem output_bound (P : Record.Plan) (source : String) (fuel : Nat)
    (_parsed : TextRecord.decodePlan source = some P) (lim : Limits P) :
    ∃ L, ∀ (p : Prefix) (full : NativeFri.Suite), p.source = source → p.fuel = fuel →
      p.nonce.length = 32 → Agree L p.hash full →
      ∀ {sel u} (ok : Chosen P sel u) z data rs x c,
        GoldHonest.output {p with hash:=full} lim ok z data rs x c =
          GoldHonest.output p lim ok z data rs x c := by
  refine ⟨max (prefixSize P source fuel) (8192 + fuel*32 + 64*(height P+1)),?_⟩
  intro p full hs hf nonce eq sel u ok
  subst source fuel
  exact eq.output (Nat.le_max_left ..) nonce (Nat.le_max_right ..) lim ok

#print axioms Agree.policy
#print axioms output_bound
end No.PublicSupport
