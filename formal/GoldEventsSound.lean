import GoldEvents
import LFRelativeJointSound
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
open EventRoute (planText valuesText linkText validate)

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
    simp [EventRoute.stage_plan,and_assoc]

theorem assignment_iff : assignment s input = .ok (text,record) ↔
    ∃ dag code rows, load s = some (dag,code) ∧ rowsText input = some rows ∧
      planText dag code = some text ∧ valuesText rows dag code = some record := by
  simp only [assignment,compile,Option.bind_eq_bind,←EventRoute.stage_plan,←EventRoute.stage_values]
  cases load s with
  | none => simp
  | some pair =>
    obtain ⟨d,c⟩ := pair
    simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq,and_assoc]
    cases st : EventRoute.stage d c with
    | none => simp [st]
    | some info =>
      obtain ⟨t,make⟩ := info
      cases r : rowsText input with
      | none => simp
      | some rows => cases eq : make rows <;> simp [st,eq]

theorem assigned (hit : assignment s input = .ok (text,record)) :
    plan s = some text ∧ ∃ dag code rows, load s = some (dag,code) ∧
      rowsText input = some rows ∧ validate rows dag code = true ∧
      planText dag code = some text ∧ valuesText rows dag code = some record ∧
      linkText dag code text record = true ∧ EventRoute.Holds dag code := by
  obtain ⟨d,c,r,ok,table,built,values⟩ := assignment_iff.mp hit
  obtain ⟨valid,_,_,_,compiled,linked,_⟩ := EventRoute.produced values
  cases Option.some.inj (compiled.symm.trans built)
  exact ⟨plan_iff.mpr ⟨_,_,ok,built⟩,d,c,r,ok,table,valid,built,values,linked,
    EventRoute.sound linked⟩

theorem writer_eq (hit : assignment s input = .ok (text,record)) :
    writer s input hash mode =
      GoldAdmission.prepareWriter hash 256 mode text.toUTF8 record.toUTF8 := by
  rw [writer,hit]; rfl

-- The source alone chooses the fixed-width reader. Its plan and
-- writer use exactly the same interpretation of the supplied graph.
theorem compile_single (files : load s = some (dag,code)) (single : EventRoute.select code = none) :
    compile s = EventV2.stage dag code := by
  rw [compile,files]
  exact EventRoute.stage_single single

theorem single_reader (files : load s = some (dag,code)) (single : EventRoute.select code = none) :
    prepare s hash mode =
      match EventV2.planText dag code with
      | none => .error badPlan
      | some t => .ok (GoldAdmission.prepareReader hash 256 mode t) := by
  rw [prepare,plan,compile_single files single,EventV2.stage_plan]
  cases EventV2.planText dag code <;> rfl

theorem single_writer {rows : String}
    (files : load s = some (dag,code)) (single : EventRoute.select code = none)
    (table : rowsText input = some rows)
    (built : EventV2.planText dag code = some text)
    (opened : EventV2.valuesText rows dag code = some record) :
    writer s input hash mode =
      GoldAdmission.prepareWriter hash 256 mode text.toUTF8 record.toUTF8 := by
  obtain ⟨prior,values,_⟩ := EventRoute.single (dag:=dag) (rows:=rows)
    (text:=text) (record:=record) single
  exact writer_eq (assignment_iff.mpr ⟨dag,code,rows,files,table,prior.trans built,
    values.trans opened⟩)

#print axioms single_reader
#print axioms single_writer

-- This binds a successful *writer* to all its inputs. An arbitrary
-- accepted packet makes no assertion about a submitted row file.
theorem prepared_rows (ready : writer s input hash mode = .ok job) :
    ∃ d c rows t r, load s = some (d,c) ∧ rows.toUTF8 = input ∧
      validate rows d c = true ∧ valuesText rows d c = some r ∧
      planText d c = some t ∧ linkText d c t r = true ∧
      GoldAdmission.prepareWriter hash 256 mode t.toUTF8 r.toUTF8 = .ok job := by
  cases result : assignment s input with
  | error => rw [writer,result] at ready; contradiction
  | ok pair =>
    obtain ⟨t,r⟩ := pair
    rw [writer_eq result] at ready
    obtain ⟨_,d,c,rows,files,got,valid,seen,values,ok,_⟩ := assigned result
    refine ⟨d,c,rows,_,_,files,?_,valid,values,seen,ok,ready⟩
    simp [rowsText,guard,Option.bind_eq_some_iff] at got
    exact got.2.2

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
  obtain ⟨_,decoded⟩ := EventRoute.emitted built
  have seen := GoldVerifierInput.decode_iff.mpr (GoldWire.canonical decoded).1
  simp [prepare,compiled,GoldAdmission.prepareVerifier,seen,GoldVerifierInput.query,
    GoldVerifierInput.sourceCheck,GoldAdmission.routeBytes,GoldAdmission.prepareReader]
  cases GoldAdmission.select mode text <;> rfl

theorem serialized (hit : assignment s input = .ok (text,record)) :
    ∃ p words, TextRecord.decodePlan text = some p ∧ Record.check p words = true ∧
      record = GoldValues.render words := by
  obtain ⟨d,c,rows,_,_,plan',values⟩ := assignment_iff.mp hit
  obtain ⟨_,_,p,xs,built,_,parsed,checked,spelling⟩ := EventRoute.produced values
  cases Option.some.inj (built.symm.trans plan')
  exact ⟨p,xs,parsed,checked,spelling⟩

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
  ∃ raw dag code, GoldSpine.Original s.graph dag ∧ GoldSpine.Original s.source raw ∧
    Literate.source s.path raw = .ok code ∧ EventRoute.Holds dag code

theorem Established.holds (ok : Established s) : Holds s := by
  obtain ⟨dag,code,_,_,input,_,link⟩ := ok
  obtain ⟨graph,raw,source,lit⟩ := load_iff.mp input
  exact ⟨raw,dag,code,graph,source,lit,EventRoute.sound link⟩

theorem holds_iff (files : load s = some (dag,code)) :
    Holds s ↔ EventRoute.Holds dag code := by
  constructor
  · rintro ⟨raw,d,c,graph,source,lit,ok⟩
    cases Option.some.inj (files.symm.trans (load_iff.mpr ⟨graph,raw,source,lit⟩))
    exact ok
  · intro ok
    obtain ⟨graph,raw,source,lit⟩ := load_iff.mp files
    exact ⟨raw,dag,code,graph,source,lit,ok⟩

-- Recover the former compilation and judgment together. Slot
-- preservation alone would not imply agreement of writer inputs.
theorem previous {h g} (files : load s = some (dag,code)) (single : EventRoute.select code = none)
    (src : EventText.header code = some h) (graph : EventText.readGraph h dag = some g) :
    compile s = EventProof.stage dag code ∧
      (Holds s ↔ ∃ j, EventProof.interpret h dag = some j ∧
        EventText.manifest h g = some j.payload ∧ j.valid) := by
  rw [compile,files,holds_iff files]
  exact ⟨(EventRoute.previous single src graph).1,
    EventRoute.previous_iff single src graph⟩

#print axioms previous

theorem single_iff (files : load s = some (dag,code)) (single : EventRoute.select code = none) :
    Holds s ↔ ∃ h g j, EventText.header code = some h ∧ EventText.eventGraph h dag = some g ∧
      EventV2.interpret h dag = some j ∧ EventText.manifest (h.withExtras g) g = some j.payload ∧
      EventRoute.Slots h g ∧ j.valid := by
  rw [holds_iff files,EventRoute.Holds,single]

-- This case includes every multiple schedule by EventRoute.multiple
-- and any singleton selected for the same certificate check.
theorem joint_iff {sch : LFRelative.Sequence.Schedule} (files : load s = some (dag,code))
    (joint : EventRoute.select code = some sch) :
    Holds s ↔ ∃ rs us, LFRelative.Sequence.Certificate code dag sch rs us := by
  rw [holds_iff files,EventRoute.Holds,joint]

private theorem prepared_reading {sch : LFRelative.Sequence.Schedule} {reader : GoldVerifierInput.Read}
    (files : load s = some (dag,code)) (joint : EventRoute.select code = some sch)
    (ready : prepare s hash mode = .ok reader) :
    Nonempty (LFRelative.Sequence.Reading sch dag) := by
  cases compiled : plan s with
  | none => rw [prepare,compiled] at ready; contradiction
  | some text =>
    obtain ⟨d,src,loaded,built⟩ := plan_iff.mp compiled
    cases Option.some.inj (loaded.symm.trans files)
    obtain ⟨t,_,_⟩ := (EventRoute.planned joint).mp built
    exact ⟨t.block.reading⟩

-- Even an unused source definition has a closed judgment at its
-- written position before the verifier reads any proof bytes.
open LFRelative.Sequence in
theorem prepared_declared {sch : Schedule} {reader : GoldVerifierInput.Read}
    {i : Nat} {t : Explicit.Raw} (files : load s = some (dag,code))
    (parsed : parseAny code = some sch) (written : sch.definitions[i]? = some t)
    (ready : prepare s hash mode = .ok reader) :
    ∃ d past, sch.decls[i]? = some d ∧ Installed sch.definitions past [] ∧
      FixedAt sch.decls.toArray past ⟨i,t,d.ty⟩ := by
  have joint := EventRoute.multiple (defined_multiple parsed written)
  obtain ⟨view⟩ := prepared_reading files joint ready
  exact (derive_ok view.typed).2.readings.declared (parseAny_iff.mp parsed)
    (authenticated view.inspected).slots written

#print axioms prepared_declared

-- The public event reader checks fixed assertions while rebuilding the
-- plan. Even before the proof is read, their histories contain the
-- checked source definitions and graph roots installed before each assertion.
open LFRelative.Sequence in
theorem prepared_fixed {sch : Schedule} {reader : GoldVerifierInput.Read}
    (files : load s = some (dag,code)) (joint : EventRoute.select code = some sch)
    (ready : prepare s hash mode = .ok reader) :
    ∃ roots, LFRelative.Sequence.read sch dag = some roots ∧
      ∀ c ∈ sch.checks, ∃ earlier later past,
        roots = earlier ++ later ∧ Installed sch.definitions past earlier ∧
        (∀ r ∈ later, c.stop ≤ r.ordinal) ∧ FixedAt sch.decls.toArray past c := by
  obtain ⟨view⟩ := prepared_reading files joint ready
  refine ⟨view.roots,view.inspected,?_⟩
  intro c mem
  simpa only [List.nil_append] using
    (derive_ok view.typed).2.fixed c mem [] (by simp [Installed])

#print axioms prepared_fixed

-- The original public plan commits to the source and the supplied DAG
-- before any mode-specific lowering of its arithmetic.
theorem joint_frame {sch : LFRelative.Sequence.Schedule} {p : Record.Plan}
    (files : load s = some (dag,code)) (joint : EventRoute.select code = some sch)
    (compiled : plan s = some text) (decoded : TextRecord.decodePlan text = some p) :
    ∃ front, p.slots = front ++ Compare.publicWords (LFRelative.Sequence.frame dag code) := by
  obtain ⟨d,c,input,built⟩ := plan_iff.mp compiled
  cases Option.some.inj (input.symm.trans files)
  exact EventRoute.bound joint built decoded

-- Equality of the regenerated event plans fixes the entire extracted
-- source, including checks that leave both roots and rows unchanged.
theorem joint_same {sch : LFRelative.Sequence.Schedule} {other : Files}
    (files : load s = some (dag,code)) (joint : EventRoute.select code = some sch)
    (left : plan s = some text) (right : plan other = some text) :
    load other = some (dag,code) := by
  obtain ⟨d,c,loaded,built⟩ := plan_iff.mp left
  cases Option.some.inj (loaded.symm.trans files)
  obtain ⟨x,y,input,also⟩ := plan_iff.mp right
  obtain ⟨_,decoded⟩ := EventRoute.emitted built
  obtain ⟨rfl,rfl⟩ := EventRoute.same joint built decoded also decoded rfl
  exact input

#print axioms joint_same

#print axioms single_iff
#print axioms joint_iff
#print axioms joint_frame

theorem established_iff {p} (compiled : plan s = some text)
    (decoded : TextRecord.decodePlan text = some p) :
    Established s ↔ ∃ words, Record.check p words = true := by
  constructor
  · rintro ⟨d,c,t,r,files,plan',linked⟩
    cases Option.some.inj (compiled.symm.trans (plan_iff.mpr ⟨_,_,files,plan'⟩))
    obtain ⟨ws,_,ok⟩ := (EventRoute.link_iff plan' decoded).mp linked
    exact ⟨ws,ok⟩
  · rintro ⟨ws,pass⟩
    obtain ⟨d,c,files,emitted⟩ := plan_iff.mp compiled
    exact ⟨d,c,text,GoldValues.render ws,files,emitted,
      (EventRoute.link_iff emitted decoded).mpr ⟨ws,GoldValues.record decoded pass,pass⟩⟩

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

theorem joint_sound {sch : LFRelative.Sequence.Schedule} (files : load s = some (dag,code))
    (joint : EventRoute.select code = some sch) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement s mode) mode obs)
      (fun ω => (∃ b ∈ obs.value (hashes ω), read s mode (hashes ω) b = true) ∧
        ¬∃ rs us, LFRelative.Sequence.Certificate code dag sch rs us) := by
  exact reports s mode obs (fun established => (joint_iff files joint).mp established.holds)

#print axioms joint_sound
#print axioms statement_iff
#print axioms replay
#print axioms sound
end No.GoldEvents
