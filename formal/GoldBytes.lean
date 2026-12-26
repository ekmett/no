import GoldTransport

/- The checked plan and its UTF-8 spelling are fixed once. One
   product carries both writer modes, the observer and the verifier.
   Query bytes and checked assignments need no larger product. -/
namespace No.GoldWire
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldProtocol (Mode)
open GoldClaim (Query Satisfied Agrees)
open GoldVerifierInput (Relation Bounded Decoded)
open GoldFinish (Observer)
open GoldShared (PlainSource PaddedSource)
open Distance (count)
open SimulationVerify (View after accepted)
open SingleRelease (Source Space)
noncomputable section
set_option exponentiation.threshold 520

variable {A B : Type} {P : Record.Plan} {text : String} {plan : ByteArray}
  {q : Query} {rel : Option (Relation ByteArray)} {xs : List Nat}

variable {s : Support} {h : Nat}

def Assignment (plan : ByteArray) (text : String) (P : Record.Plan) (values : ByteArray) :=
  ∃ xs, GoldWriterInput.parse plan values = .ok (text,xs) ∧ Record.check P xs = true

theorem assignment (exactPlan : Bounded plan text) (agree : Agrees q text P) :
    Satisfied q text ↔ ∃ values : ByteArray, values.size ≤ 638984 ∧ Assignment plan text P values := by
  rw [agree.exact]
  constructor
  · rintro ⟨xs,valid⟩
    exact ⟨GoldValues.encode xs,(GoldValues.encoded agree.parsed valid).1,xs,
      GoldValues.accepted exactPlan.1 exactPlan.2 agree.parsed valid,valid⟩
  · rintro ⟨_,_,xs,_,valid⟩
    exact ⟨xs,valid⟩

def Plain (plan : ByteArray) (src : GoldPlain.Source P) (s : Support) (h : Nat) :=
  let r := GoldTrial.cap P + 1
  let trials := GoldPlainRate.worlds r (pool s h)
  0 < trials.length ∧
  ∀ rel q, Decoded rel q → GoldShared.Linked q src.text P →
    ∀ values, Assignment plan src.text P values →
    count trials (fun z =>
      ¬ Issued plan values rel .plain (hashes z.2) z.1.flatten) ≤
      r * GoldSelection.misses^NativeProjection.limit * trials.length /
        (2^256)^NativeProjection.limit +
          (GoldPlainRate.pairs r + GoldPlainRate.memberLoss r) * trials.length / 2^256

theorem plain_bound {src : GoldPlain.Source P} (exactPlan : Bounded plan src.text)
    (law : GoldShared.Plain src s h) : Plain plan src s h := by
  refine ⟨law.1,?_⟩
  rintro rel q source agree values ⟨xs,read,valid⟩
  apply Nat.le_trans _ (law.2 q agree xs valid)
  exact Distance.mono fun _ hit no written => no ((plain exactPlan source valid read hit).mpr written)

variable (src : Source P) (history : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

def Replayed (plan : ByteArray) (rel : Option (Relation ByteArray)) (v : View B A) :=
  ∃ hash, NativeJoint.Xof hash ∧ v.2.2 = (after src probe v.1 v.2.1).run hash ∧
    accepted v = (v.2.1.map (read plan rel .padded hash)).getD false

def Padded (plan : ByteArray) (f : RawManifest.Profile before (after src probe))
    (s : Support) (h : Nat) :=
  ∃ space : Space P, space.support = s ∧ space.blocks = h ∧
    let worlds := pool s h
    let trials := GoldPaddedRate.population P worlds
    let sim := SimulationDemand.ideal f.N before (after src probe) src space
    let err := GoldWriterRelease.cost history f 256
    let refuse := GoldPaddedRate.price worlds.length (2^20+68)
    ∀ rel q, Decoded rel q → GoldShared.Linked q src.text P → GoldShared.Holds q src.text P →
      0 < sim.length ∧
      (∀ v ∈ sim, Replayed src probe plan rel v) ∧
      2^512 * worlds.length * count sim (fun v => accepted v = false) ≤
        (2^256 * refuse + err * worlds.length) * sim.length ∧
      ∀ values, Assignment plan src.text P values →
        let out := observations src before probe plan values rel space
        0 < out.length ∧ out.length = trials.length ∧
        2^256 * worlds.length * count trials
          (fun z => ¬ Issued plan values rel .padded (hashes z.1) z.2) ≤
          refuse * trials.length ∧
        LateMask.Close 1 err out sim ∧
        ∀ v ∈ out, Replayed src probe plan rel v ∧ accepted v = SimulationVerify.emitted v

theorem padded_bound (fuel : src.fuel = 256)
    {f : RawManifest.Profile before (after src probe)}
    (exactPlan : Bounded plan src.text)
    (law : GoldShared.Padded src history before probe f s h) :
    Padded src history before probe plan f s h := by
  obtain ⟨space,raw,blocks,law⟩ := law
  refine ⟨space,raw,blocks,?_⟩
  intro worlds trials sim err refuse rel q source agree sat
  have trace {v} (yes : GoldShared.Replayed src probe q v) : Replayed src probe plan rel v := by
    obtain ⟨hash,xof,run,verdict⟩ := yes
    refine ⟨hash,xof,run,?_⟩
    rw [funext (GoldWire.verdict exactPlan source hash .padded)]
    exact verdict
  obtain ⟨live,reached,simulated,honest⟩ := law q agree sat
  refine ⟨live,fun v mem => trace (reached v mem),simulated,?_⟩
  rintro values ⟨xs,read,checked⟩ out
  have eq := replay src before probe fuel exactPlan source agree checked read space
  obtain ⟨pos,len,ready,close,real⟩ := honest xs checked
  unfold out
  rw [eq]
  refine ⟨pos,len,?_,close,fun v mem => ⟨trace (real v mem).1,(real v mem).2⟩⟩
  apply Nat.le_trans _ ready
  apply Nat.mul_le_mul_left
  exact Distance.mono fun _ hit no written => no ((padded fuel exactPlan source checked read hit).mpr written)

variable (obs : Observer) {Q N : Nat}
    (early : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N)

structure Correct (plan : ByteArray) (P : Record.Plan) (text : String)
    (s : Support) (h : Nat) : Prop where
  live : 0 < (pool s h).length
  claims : ∀ q, Agrees q text P →
    (Satisfied q text ↔ ∃ values : ByteArray, values.size ≤ 638984 ∧ Assignment plan text P values)
  sound : ∀ m, Sound P text plan obs m s h
  plain : ∀ src : PlainSource P text, Plain plan src.val s h
  padded : ∀ src : PaddedSource P text, Padded src.val history before probe plan
    (SimulationVerify.profile src.val before probe early later) s h

theorem transfer (exactPlan : Bounded plan text) (parsed : TextRecord.decodePlan text = some P)
    (typed : GoldShared.Correct obs history before probe early later P text s h) :
    Correct history before probe obs early later plan P text s h := by
  refine ⟨typed.live,fun _ a => assignment exactPlan a,sound exactPlan parsed typed.covered,?_,?_⟩
  · intro c
    have fit : Bounded plan c.val.text := by rw [c.property]; exact exactPlan
    exact plain_bound fit (typed.plain c)
  · intro c
    have fit : Bounded plan c.val.text := by rw [c.property.1]; exact exactPlan
    exact padded_bound _ _ _ _ c.property.2 fit (typed.padded c)

/-- A single public allocation supports every bounded UTF-8 spelling
    of this plan. The source and proof bytes may vary on the same pool.
    Assignment bytes are independently constructed for every witness. -/
theorem bounded (parsed : TextRecord.decodePlan text = some P) :
    GoldShared.Eventually (fun s h => ∀ plan, Bounded plan text →
      Correct history before probe obs early later plan P text s h) := by
  obtain ⟨a,n,ready⟩ := GoldShared.bounded obs history before probe early later parsed
  exact ⟨a,n,fun incl room _ fit =>
    transfer history before probe obs early later fit parsed (ready incl room)⟩

theorem canonical (parsed : TextRecord.decodePlan text = some P) :
    Bounded text.toUTF8 text ∧
    ∀ q, (GoldVerifierInput.source q).toUTF8.size ≤ GoldWriterInput.planLimit →
      Decoded (some (GoldVerifierInput.encode q)) (some q) :=
  ⟨⟨GoldValues.plan_size parsed,Utf8.roundtrip text⟩,GoldVerifierInput.encoded⟩

-- Source length is a separate file limit for natural queries.
-- The signed declaration reader already establishes it.
theorem source_iff (q : Query) :
    Decoded (some (GoldVerifierInput.encode q)) (some q) ↔
      (GoldVerifierInput.source q).toUTF8.size ≤ GoldWriterInput.planLimit := by
  refine ⟨?_,GoldVerifierInput.encoded q⟩
  cases q with
  | natural _ => exact fun ok => ok.1
  | signed _ _ => exact fun ok => ok.2.1

theorem signed {width source : String} (agree : Agrees (.signed width source) text P) :
    Decoded (some (GoldVerifierInput.encode (.signed width source))) (some (.signed width source)) := by
  apply GoldVerifierInput.encoded
  obtain ⟨d,a⟩ := agree.linked
  have read := (SignedText.Application.parsed a.shape.1).1
  obtain ⟨_,size,_⟩ := Option.bind_eq_some_iff.mp read
  rw [GoldVerifierInput.source,String.size_toUTF8]
  simpa [guard,GoldWriterInput.planLimit] using size

theorem too_long {q : Query} (size : GoldWriterInput.planLimit <
    (GoldVerifierInput.source q).toUTF8.size) (h : Suite) (mode : Mode)
    (plan : ByteArray) (bytes : Bytes) :
    read plan (some (GoldVerifierInput.encode q)) mode h bytes = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,_,_,found,_⟩ := GoldVerifierInput.linked_iff.mp yes
  cases q <;> cases ‹Query› <;>
    simp only [GoldVerifierInput.source,GoldVerifierInput.encode,Decoded,Bounded] at size found <;>
    grind

/-- The decoded public plan itself fits the input limit. Honest
    linked calls additionally require the source file to fit.
    Soundness ranges over all attempted relation and proof bytes. -/
theorem correct (parsed : TextRecord.decodePlan text = some P) :
    let limits := SimulationVerify.budgets before probe (RawManifest.plan before probe)
    GoldShared.Eventually (Correct history before probe obs limits.1 limits.2
      text.toUTF8 P text) := by
  obtain ⟨a,n,ok⟩ := GoldShared.correct obs history before probe parsed
  exact ⟨a,n,fun sub room => transfer history before probe obs _ _
    (canonical parsed).1 parsed (ok sub room)⟩

#print axioms plain_bound
#print axioms padded_bound
#print axioms assignment
#print axioms transfer
#print axioms bounded
#print axioms canonical
#print axioms source_iff
#print axioms signed
#print axioms too_long
#print axioms correct
end
end No.GoldWire
