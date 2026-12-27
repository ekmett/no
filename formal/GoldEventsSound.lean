import GoldEvents
import GoldValuesRecord
import GoldLFSearchSound

/- A record for the regenerated event plan certifies this public
   caller. Event serialization is a separate, producer-side input. -/
namespace No.GoldEvents
set_option autoImplicit false
open NativeFri (Suite)
open GoldProtocol (Mode)
open Encoding (Bytes)
open GoldFinish (Observer)
open NativeWorld (hashes)
open EventProof (planText valuesText linkText)

variable {s : Files} {text dag code record : String} {input : ByteArray}
    {mode : Mode} {hash : Suite} {proof tape : Bytes} {job : GoldWriterInput.Job}

theorem load_iff : load s = some (dag,code) ↔
    GoldSpine.Original s.graph dag ∧ ∃ raw, GoldSpine.Original s.source raw ∧
      Literate.source s.path raw = .ok code := by
  have eq (t : Except String String) : t.toOption = some code ↔ t = .ok code := by
    cases t <;> simp [Except.toOption]
  simp [load,Option.bind_eq_some_iff,GoldSpine.decode_iff,eq]
  grind

theorem plan_iff : plan s = some text ↔
    ∃ dag code, load s = some (dag,code) ∧ planText dag code = some text := by
  simp only [plan,compile,Option.bind_eq_bind]
  cases load s with
  | none => simp
  | some pair =>
    obtain ⟨d,c⟩ := pair
    simp [EventProof.stage_plan,and_assoc]

theorem assignment_iff : assignment s input = .ok (text,record) ↔
    ∃ dag code rows, load s = some (dag,code) ∧ rowsText input = some rows ∧
      planText dag code = some text ∧ valuesText rows dag code = some record := by
  simp only [assignment,compile,Option.bind_eq_bind,←EventProof.stage_plan,←EventProof.stage_values]
  cases load s with
  | none => simp
  | some pair =>
    obtain ⟨d,c⟩ := pair
    simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq,and_assoc]
    cases st : EventProof.stage d c with
    | none => simp [st]
    | some info =>
      obtain ⟨t,make⟩ := info
      cases r : rowsText input with
      | none => simp
      | some rows => cases eq : make rows <;> simp [st,eq]

theorem assigned (hit : assignment s input = .ok (text,record)) :
    plan s = some text ∧ ∃ dag code rows h stmt j words,
      load s = some (dag,code) ∧ rowsText input = some rows ∧
      EventText.header code = some h ∧ IndexEvents.statement h dag = some stmt ∧
      EventProof.interpret h dag = some j ∧ IndexEvents.witness stmt rows = some words ∧
      Boundary.record (j.tape dag) record = some words ∧
      Record.check (j.tape dag) words = true ∧ j.valid := by
  obtain ⟨d,c,r,ok,table,built,values⟩ := assignment_iff.mp hit
  obtain ⟨h,stmt,j,xs,header,st,seen,witness,read,checked,valid⟩ :=
    EventProof.values_evidence values
  exact ⟨plan_iff.mpr ⟨_,_,ok,built⟩,d,c,r,h,stmt,j,xs,
    ok,table,header,st,seen,witness,read,checked,valid⟩

theorem writer_eq (hit : assignment s input = .ok (text,record)) :
    writer s input hash mode =
      GoldAdmission.prepareWriter hash 256 mode text.toUTF8 record.toUTF8 := by
  rw [writer,hit]; rfl

-- This binds a successful *writer* to all its inputs. An arbitrary
-- accepted packet makes no assertion about a submitted row file.
theorem prepared_rows (ready : writer s input hash mode = .ok job) :
    ∃ d c rows t r, load s = some (d,c) ∧ rows.toUTF8 = input ∧
      IndexEvents.validate rows d c = true ∧ valuesText rows d c = some r ∧
      planText d c = some t ∧ linkText d c t r = true ∧
      GoldAdmission.prepareWriter hash 256 mode t.toUTF8 r.toUTF8 = .ok job := by
  cases result : assignment s input with
  | error => rw [writer,result] at ready; contradiction
  | ok pair =>
    obtain ⟨t,r⟩ := pair
    rw [writer_eq result] at ready
    obtain ⟨d,c,rows,files,got,seen,values⟩ := assignment_iff.mp result
    obtain ⟨h,stmt,j,ws,parsed,atGraph,_,replay,_⟩ := EventProof.values_evidence values
    obtain ⟨raw,compiled,ok⟩ := EventProof.produced values
    cases Option.some.inj (compiled.symm.trans seen)
    refine ⟨d,c,rows,_,_,files,?_,?_,values,seen,ok,ready⟩
    · simp [rowsText,guard,Option.bind_eq_some_iff] at got
      exact got.2.2
    · simp [IndexEvents.validate_witness,parsed,atGraph,replay]

#print axioms prepared_rows

theorem verified (law : NativeJoint.Xof hash)
    (ready : writer s input hash mode = .ok job)
    (issued : GoldWriterInput.run job tape = some proof) :
    ∃ reader, prepare s hash mode = .ok reader ∧ reader.run proof = true := by
  cases result : assignment s input with
  | error => rw [writer,result] at ready; contradiction
  | ok pair =>
    obtain ⟨t,r⟩ := pair
    rw [writer_eq result] at ready
    obtain ⟨_,same,pass⟩ := GoldAdmission.verified law ready issued
    rw [Utf8.roundtrip] at same
    cases Option.some.inj same
    rw [prepare,(assigned result).1]
    exact ⟨_,rfl,pass⟩

#print axioms assignment_iff
#print axioms assigned
#print axioms verified

-- Choose the exact same bounded reader as --verify-gold on the
-- regenerated event text in this mode, including refusal to admit it.
theorem reader_eq (compiled : plan s = some text) :
    prepare s hash mode =
      GoldAdmission.prepareVerifier hash 256 mode text.toUTF8 none := by
  obtain ⟨_,_,_,built⟩ := plan_iff.mp compiled
  obtain ⟨_,_,_,_,_,decoded⟩ := EventProof.emitted built
  have seen := GoldVerifierInput.decode_iff.mpr (GoldWire.canonical decoded).1
  simp [prepare,compiled,GoldAdmission.prepareVerifier,seen,GoldVerifierInput.query,
    GoldVerifierInput.sourceCheck,GoldAdmission.routeBytes,GoldAdmission.prepareReader]
  cases GoldAdmission.select mode text <;> rfl

theorem serialized (hit : assignment s input = .ok (text,record)) :
    ∃ p words, TextRecord.decodePlan text = some p ∧ Record.check p words = true ∧
      record = GoldValues.render words := by
  obtain ⟨d,c,rows,_,_,plan',values⟩ := assignment_iff.mp hit
  simp [EventProof.valuesText,EventProof.fromRows,guard,Option.bind_eq_some_iff] at values
  obtain ⟨_,p,ho,decode,_,_,inputs,_,valid,_,rfl⟩ := values
  have eq : Compare.render p = text := by
    simpa [EventProof.planText,ho,decode,guard] using plan'
  exact ⟨p,inputs,eq ▸ decode,valid,rfl⟩

theorem ready_iff (s : Files) (input : ByteArray) (hash : Suite) (mode : Mode) :
    (∃ job, writer s input hash mode = .ok job) ↔
      ∃ text record, assignment s input = .ok (text,record) ∧ GoldLFSearch.Available mode text := by
  cases result : assignment s input with
  | error => simp [writer,result,bind,Except.bind]
  | ok pair =>
    obtain ⟨t,r⟩ := pair
    obtain ⟨_,_,decoded,checked,rfl⟩ := serialized result
    rw [writer_eq result]
    simpa using GoldLFSearch.admitted_iff decoded checked hash mode

#print axioms reader_eq
#print axioms ready_iff

-- The old integer link is an intermediate statement. No integer record
-- or event rows are inputs to the public reader.
def Established (s : Files) :=
  ∃ dag code text record, load s = some (dag,code) ∧
    planText dag code = some text ∧ linkText dag code text record = true

def Holds (s : Files) :=
  ∃ raw dag code h g j, GoldSpine.Original s.graph dag ∧ GoldSpine.Original s.source raw ∧
    Literate.source s.path raw = .ok code ∧ EventText.header code = some h ∧
    EventText.readGraph h dag = some g ∧ EventProof.interpret h dag = some j ∧
    EventText.manifest h g = some j.payload ∧ j.valid

theorem Established.holds (ok : Established s) : Holds s := by
  obtain ⟨dag,code,_,_,input,_,link⟩ := ok
  obtain ⟨graph,raw,source,lit⟩ := load_iff.mp input
  obtain ⟨h,g,j,parsed,seen,read,payload,_,_,valid⟩ := EventProof.linked_manifest link
  exact ⟨raw,dag,code,h,g,j,graph,source,lit,parsed,seen,read,payload,valid⟩

theorem established_iff {p} (compiled : plan s = some text)
    (decoded : TextRecord.decodePlan text = some p) :
    Established s ↔ ∃ words, Record.check p words = true := by
  constructor
  · rintro ⟨d,c,t,r,files,plan',linked⟩
    cases Option.some.inj (compiled.symm.trans (plan_iff.mpr ⟨_,_,files,plan'⟩))
    obtain ⟨_,_,ws,_,_,same,_,ok,_⟩ := EventProof.text_evidence linked
    cases Option.some.inj (decoded.symm.trans same)
    exact ⟨ws,ok⟩
  · rintro ⟨ws,pass⟩
    obtain ⟨d,c,files,emitted⟩ := plan_iff.mp compiled
    refine ⟨d,c,text,GoldValues.render ws,files,emitted,?_⟩
    simp [planText,guard,Option.bind_eq_some_iff] at emitted
    obtain ⟨_,_,got,db,rfl⟩ := emitted
    cases Option.some.inj (db.symm.trans decoded)
    simp [linkText,got,guard,db,GoldValues.record db pass,pass]

#print axioms established_iff
#print axioms Established.holds

-- Use the actual public statement chosen for this mode. In the
-- lowering case the observer bound uses the emitted limb plan.
def statement (s : Files) (mode : Mode) :=
  (plan s).bind fun text => (GoldAdmission.select mode text).map (·.text)

theorem statement_iff (chosen : statement s mode = some text) :
    ∃ p, TextRecord.decodePlan text = some p ∧
      (Established s ↔ ∃ words, Record.check p words = true) := by
  obtain ⟨_,original,next⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp next
  exact ⟨r.plan,r.decoded,(established_iff original r.parsed).trans r.exact⟩

theorem replay (ok : read s mode hash proof = true) :
    ∃ text, statement s mode = some text ∧ GoldCRTReader.verify hash 256 mode text proof = true := by

  cases emitted : plan s with
  | none => simp [read,prepare,emitted] at ok
  | some t =>
    have valid : (GoldAdmission.prepareReader hash 256 mode t).run proof = true := by
      simpa only [read,prepare,emitted] using ok
    cases route : GoldAdmission.select mode t with
    | none => rw [GoldAdmission.reader_none route] at valid; contradiction
    | some r =>
      rw [GoldAdmission.reader_eq route] at valid
      exact ⟨_,by simp [statement,emitted,route],valid⟩

theorem reports (s : Files) (mode : Mode) (obs : Observer) {claim : Prop}
    (consequence : Established s → claim) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement s mode) mode obs)
      (fun ω => (∃ b ∈ obs.value (hashes ω), read s mode (hashes ω) b = true) ∧ ¬claim) := by
  refine GoldSpine.soundPlan (statement s mode) mode obs (read s mode) replay ?_
  intro text chosen
  obtain ⟨p,decoded,meaning⟩ := statement_iff chosen
  exact ⟨p,decoded,fun h => consequence (meaning.mpr h)⟩

theorem sound (s : Files) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement s mode) mode obs)
      (fun ω => (∃ b ∈ obs.value (hashes ω), read s mode (hashes ω) b = true) ∧ ¬Holds s) :=
  reports s mode obs Established.holds

#print axioms statement_iff
#print axioms replay
#print axioms sound
end No.GoldEvents
