import PublicAdmission
import GoldAdmissionSound
import PublicGold
import GoldSpineSound

/- The public case and the original statement determine one admitted
   plan. Truth refers to that original case, including every mark. -/
namespace No.PublicAdmission
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldVerifierInput (Relation)
open GoldWriterInput (Job)
open Encoding (Bytes)
open PublicStatement (Statement Satisfied)
open GoldAdmission (Route select)
open GoldSpine (ObserverBound monitorPlan soundPlan)

variable {plan claims input : ByteArray} {relation : Relation ByteArray}
    {hash : Suite} {mode : Mode} {fuel : Nat} {line text : String}
    {d : Statement} {r : Route mode text} {job : Job} {tape proof : Bytes}

-- Direct cases have no residual text and stay outside the proof reader.
def compiled (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (mode : Mode) : Option String := do
  let d ← PublicStatement.read plan relation claims
  let text ← d.render
  return (← select mode text).text

theorem compiled_iff {effective : String} :
    compiled plan relation claims mode = some effective ↔
      ∃ d text, PublicStatement.read plan relation claims = some d ∧ d.render = some text ∧
        ∃ r : Route mode text, select mode text = some r ∧ r.text = effective := by
  simp only [compiled,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
  constructor
  · rintro ⟨d,hit,t,sent,r,chosen,eq⟩
    exact ⟨d,t,hit,sent,r,chosen,eq⟩
  · rintro ⟨d,t,hit,sent,r,chosen,eq⟩
    exact ⟨d,hit,t,sent,r,chosen,eq⟩

-- The source, marks and original plan are checked together. Lowering
-- receives only the canonical render of the independently derived residual.
theorem linked {effective : String} (found : compiled plan relation claims mode = some effective) :
    ∃ q src shown, ∃ (d : Statement) (text : String) (r : Route mode text),
      PublicStatement.decode plan relation claims = some (q,src,shown) ∧
      PublicStatement.Declared q src shown ∧ GoldClaim.Matches q src d.base ∧
      PublicStatement.read plan relation claims = some d ∧ d.render = some text ∧
      select mode text = some r ∧ r.original = d.plan ∧ r.text = effective ∧
      (if r.lowered then LimbSuffix.recover r.plan.slots else some effective) =
        some (Compare.render d.plan) := by
  obtain ⟨d,t,hit,sent,r,chosen,rfl⟩ := compiled_iff.mp found
  obtain ⟨q,src,shown,decoded,named,_⟩ := PublicStatement.read_iff.mp hit
  refine ⟨q,src,shown,d,t,r,decoded,PublicStatement.marks_select named,
    (PublicStatement.selected named).1,hit,sent,chosen,
    Option.some.inj (r.parsed.symm.trans (PublicStatement.render_ok sent).2.2.1),rfl,?_⟩
  obtain ⟨_,rfl,_⟩ := PublicStatement.render_ok sent
  cases low : r.lowered with
  | false => exact congrArg some (r.native low)
  | true => exact r.identity low

theorem exact (hit : PublicStatement.read plan relation claims = some d)
    (sent : d.render = some text) (_chosen : select mode text = some r) :
    Satisfied plan relation claims ↔ ∃ ys, Record.check r.plan ys = true := by
  have same := Option.some.inj ((PublicStatement.render_ok sent).2.2.1.symm.trans r.parsed)
  rw [PublicStatement.exact hit,same]
  exact r.exact

theorem verify_eq (hit : PublicStatement.read plan relation claims = some d)
    (sent : d.render = some text) (chosen : select mode text = some r) :
    accepts plan relation claims mode hash proof =
      GoldCRTReader.verify hash 256 mode r.text proof := by
  rw [accepts,prepare_iff.mpr ⟨d,text,hit,sent,rfl⟩]
  exact GoldAdmission.reader_eq chosen hash 256 proof

theorem reader :
    accepts plan relation claims mode hash proof = true ↔
      ∃ effective, compiled plan relation claims mode = some effective ∧
        GoldCRTReader.verify hash 256 mode effective proof = true := by
  constructor
  · intro ok
    unfold accepts at ok
    split at ok <;> try contradiction
    rename_i ready
    obtain ⟨d,t,hit,sent,rfl⟩ := prepare_iff.mp ready
    cases chosen : select mode t with
    | none => rw [GoldAdmission.reader_none chosen] at ok; contradiction
    | some r =>
      exact ⟨r.text,compiled_iff.mpr ⟨d,t,hit,sent,r,chosen,rfl⟩,
        (GoldAdmission.reader_eq chosen hash 256 proof).symm.trans ok⟩
  · rintro ⟨_,found,ok⟩
    obtain ⟨d,t,hit,sent,r,chosen,rfl⟩ := compiled_iff.mp found
    exact (verify_eq hit sent chosen).trans ok

theorem unavailable (absent : compiled plan relation claims mode = none) :
    accepts plan relation claims mode hash proof = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,hit,_⟩ := reader.mp ok
  rw [absent] at hit
  contradiction

theorem sound (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (mode : Mode) (obs : GoldFinish.Observer) :
    ObserverBound (monitorPlan (compiled plan relation claims mode) mode obs)
      (fun ω => (∃ b ∈ obs.value (NativeWorld.hashes ω),
        accepts plan relation claims mode (NativeWorld.hashes ω) b = true) ∧
        ¬Satisfied plan relation claims) := by
  refine soundPlan _ _ _ (accepts plan relation claims mode) (fun ok => reader.mp ok) ?_
  intro effective found
  obtain ⟨d,t,hit,sent,r,chosen,rfl⟩ := compiled_iff.mp found
  exact ⟨r.plan,r.decoded,(exact hit sent chosen).mpr⟩

-- Plain and already admitted padded residuals retain the same reader
-- and the same producer job, including failures and short reads.
theorem reader_native (hit : PublicStatement.read plan relation claims = some d)
    (sent : d.render = some text) (chosen : select mode text = some r)
    (native : r.lowered = false) :
    prepare hash fuel mode plan relation claims =
      PublicStatement.prepare hash fuel mode plan relation claims := by
  rw [PublicStatement.ready hit sent]
  exact prepare_iff.mpr ⟨d,text,hit,sent,(GoldAdmission.reader_native chosen native ..).symm⟩

theorem writer_native {values : ByteArray}
    (pub : PublicPublish.publish plan relation input = some line)
    (given : PublicStatement.compile plan relation line.toUTF8 (some input) =
      .ok (.files text.toUTF8 (some values)))
    (chosen : select mode text = some r) (native : r.lowered = false) :
    writer hash fuel mode plan relation input =
      PublicWriter.prepare hash fuel mode plan relation input := by
  unfold writer PublicWriter.prepare PublicWriter.prepareWith
  simp only [pub,given,GoldAdmission.writer_native
    ⟨GoldValues.plan_size r.parsed,Utf8.roundtrip text⟩ chosen native]

theorem issue_eq {t values : ByteArray} (pub : PublicPublish.publish plan relation input = some line)
    (given : PublicStatement.compile plan relation line.toUTF8 (some input) =
      .ok (.files t (some values))) :
    issue hash mode plan relation input tape = GoldAdmission.issue hash mode t values tape := by
  unfold issue writer PublicWriter.prepareWith GoldAdmission.issue
  rw [pub]
  simp only [given]
  cases GoldAdmission.prepareWriter hash 256 mode t values <;> rfl

-- Restore the checked projection before any change in representation.
theorem original (ready : writer hash fuel mode plan relation input = .ok (line,job)) :
    PublicPublish.publish plan relation input = some line ∧
    Satisfied plan relation line.toUTF8 ∧
    ∃ d t base xs ys,
      PublicStatement.read plan relation line.toUTF8 = some d ∧ d.render = some t ∧
      GoldWriterInput.parse plan input = .ok (base,xs) ∧
      d.project xs = some ys ∧ d.restore ys = some xs ∧
      Record.check d.base xs = true ∧ Record.check d.plan ys = true ∧
      GoldAdmission.prepareWriter hash fuel mode t.toUTF8 (GoldValues.encode ys) = .ok job := by
  obtain ⟨pub,_,_,given,send⟩ := writer_iff.mp ready
  obtain ⟨d,t,hit,sent,rfl,_⟩ := PublicStatement.files given
  obtain ⟨_,_,ys,_,parsed,out,back,yes,checked,_,_,_,rfl⟩ := PublicGold.original hit sent given
  exact ⟨pub,(PublicStatement.exact hit).mpr ⟨ys,checked⟩,d,t,_,_,ys,hit,sent,parsed,out,back,
    yes,checked,send⟩

theorem verified (law : NativeJoint.Xof hash)
    (ready : writer hash fuel mode plan relation input = .ok (line,job))
    (issued : GoldWriterInput.run job tape = some proof) :
    PublicPublish.publish plan relation input = some line ∧
    Satisfied plan relation line.toUTF8 ∧
    ∃ receive, prepare hash fuel mode plan relation line.toUTF8 = .ok receive ∧
      receive.run proof = true := by
  obtain ⟨pub,yes,d,t,_,_,_,hit,sent,_,_,_,_,_,send⟩ := original ready
  obtain ⟨_,utf,ok⟩ := GoldAdmission.verified law send issued
  cases Option.some.inj ((Utf8.roundtrip t).symm.trans utf)
  exact ⟨pub,yes,_,prepare_iff.mpr ⟨d,t,hit,sent,rfl⟩,ok⟩

#print axioms compiled_iff
#print axioms exact
#print axioms verify_eq
#print axioms reader
#print axioms linked
#print axioms unavailable
#print axioms sound
#print axioms reader_native
#print axioms writer_native
#print axioms issue_eq
#print axioms original
#print axioms verified
end No.PublicAdmission
