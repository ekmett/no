import GoldSpineDispatchSound
import LFSequencePlanSound
import ChoiceReady

/- A single public file fixes the ordered obligations and the arithmetic
   plan. A graph can supply the assignment only to the proof writer. -/
namespace No.GoldSpineDispatch.Sequence
set_option autoImplicit false
open GoldProtocol (Mode)
open NativeFri (Suite)
open Encoding (Bytes)
open GoldFinish (Observer)
open NativeWorld (hashes)
open GoldWriterInput (Job)

variable {source path : String} {input graph : ByteArray}
    (t : LFSequencePlan.Target source path) (raw : GoldSpine.decode input = some source)
    {request : Option ByteArray} {ws : List Nat}
    {mode : Mode} {hash : Suite} {job : Job} {tape proof : Bytes}

theorem sequence_file {source path : String} {input : ByteArray}
    (t : LFSequencePlan.Target source path) (raw : GoldSpine.decode input = some source) :
    choose (.file path input) = .sequence t := by
  have selected : LFSequencePlan.select source path = some (some t) :=
    Option.join_eq_some_iff.mp t.chosen
  simp only [choose,chooseFile_eq,raw,selected]

-- A singleton sequence verdict is possible only where the previous
-- file compiler returned no statement, independently of any proof.
include raw in
theorem singleton_previous_none (single : t.s.multiple = false) :
    GoldLFAdmission.compile (.file path input) = none := by
  have miss := t.eligible.resolve_left (by simp [single])
  simp [GoldLFAdmission.compile,GoldRelative.plan,raw,LFRelativeRoute.planFile,miss]

#print axioms sequence_file
#print axioms singleton_previous_none

-- A parsed fixed check requires the sequence route. Failure to
-- compile every obligation cannot fall back to a singleton claim.
include raw in
theorem fixed_route {code : String} {sch : LFRelative.Sequence.Schedule}
    (loaded : Literate.source path source = .ok code)
    (parsed : LFRelative.Sequence.parseAny code = some sch)
    (fixed : sch.checks ≠ []) :
    choose (.file path input) =
      match LFSequencePlan.target source path with
      | none => .unsupportedSequence ((LFSequencePlan.chooseFile source path).diagnostic unsupported)
      | some t => .sequence t := by
  have selected : LFRelative.Sequence.parse code = some sch := by
    simp [LFRelative.Sequence.parse,parsed,LFRelative.Sequence.Schedule.multiple,fixed]
  have chosen : LFSequencePlan.select source path ≠ none := fun missing =>
    (LFSequencePlan.select_none.mp missing).1 ⟨code,sch,loaded,selected⟩
  rw [choose,chooseFile_eq,raw]
  cases hit : LFSequencePlan.select source path with
  | none => exact (chosen hit).elim
  | some result => cases result <;> simp [LFSequencePlan.target,hit]

#print axioms fixed_route

theorem graph_iff :
    sequenceAssignment t (some graph) = .ok ws ↔
      ∃ dag, GoldSpine.Original graph dag ∧ ∃ roots,
        LFSequencePlan.authenticate t.s dag = some roots ∧ Record.check t.tape ws = true ∧
          t.decode ws = some (roots.map LFRelative.Sequence.Root.term) ∧
          t.actuals ws = some (roots.map LFRelative.Sequence.Root.actual) := by
  unfold sequenceAssignment
  rw [assignment_graph_iff]
  simp only [t.project_iff]

theorem checked (ok : sequenceAssignment t request = .ok ws) :
    Record.check t.tape ws = true := by
  cases request with
  | none => exact t.solved ok
  | some graph =>
    obtain ⟨_,_,_,_,valid,_⟩ := (graph_iff t).mp ok
    exact valid

-- Source search and graph projection both keep a single checked
-- choice of goals and terms. Even proofs of one answer can differ.
theorem answers (ok : sequenceAssignment t request = .ok ws) :
    ∃ ts gs, t.decode ws = some ts ∧ t.actuals ws = some gs ∧
      LFSequencePlan.Answers t.s t.problem.start ts gs :=
  t.answers (checked t ok)

theorem same_record_iff {other : Option ByteArray} {ys : List Nat}
    (left : sequenceAssignment t request = .ok ws)
    (right : sequenceAssignment t other = .ok ys) :
    ws = ys ↔ t.actuals ws = t.actuals ys ∧ t.decode ws = t.decode ys := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · exact fun same => t.unique (checked t left) (checked t right) same

theorem native (mode : Mode) :
    ∃ r, GoldAdmission.select mode t.text = some r ∧ r.lowered = false := by
  obtain ⟨_,_,built,layout⟩ := t.physical
  have decoded := t.decoded
  rw [t.rendered,layout] at decoded ⊢
  exact ChoiceRelation.native built decoded mode

-- Equal public sequence plans retain the full source, even when
-- only an assertion changes and both private terms are identical.
theorem same_source {other file : String} (u : LFSequencePlan.Target other file)
    (same : t.text = u.text) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" := by
  have decoded := t.decoded
  rw [same,u.decoded] at decoded
  have slots := congrArg Record.Plan.slots (Option.some.inj decoded.symm)
  rw [t.layout,u.layout] at slots
  exact LFRelative.Tagged.injective 13 (xs:=t.block.plan.slots) (ys:=u.block.plan.slots) slots

#print axioms same_source

-- Infeasibility here concerns the compiled choices. An LF term
-- outside those choices may still inhabit the same declared goal.
abbrev Feasible := ∃ xs, Record.check t.tape xs = true

theorem admitted_iff (r : GoldAdmission.Route mode t.text) :
    (∃ xs, Record.check r.plan xs = true) ↔ Feasible t := by
  rw [← r.exact,Option.some.inj (r.parsed.symm.trans t.decoded)]

theorem meaning (valid : Feasible t) : LFSequencePlan.Established t.s := by
  obtain ⟨_,ok⟩ := valid
  exact t.sound ok

-- A sequence verdict identifies the exact bounded source. The private
-- assignment and the proof bytes play no role in selecting the claim.
theorem report_iff {s : GoldLFAdmission.Source} {file : GoldVerifierInput.Read}
    (hash : Suite) (mode : Mode) :
    (choose s).prepare hash mode = .ok (.sequence,file) ↔
      ∃ source path input, ∃ t : LFSequencePlan.Target source path,
        s = .file path input ∧ GoldSpine.Original input source ∧
          file = GoldAdmission.prepareReader hash 256 mode t.text := by
  constructor
  · intro ok
    by_cases old : Previous s
    · rw [reader_unchanged hash mode old] at ok
      cases h : GoldLFAdmission.prepare hash 256 mode s <;> simp [h,Except.map] at ok
    cases s with
    | modules snap =>
      rw [choose] at ok
      repeat' first | split at ok | simp [Route.prepare] at ok
    | file path bytes =>
      cases got : GoldSpine.decode bytes with
      | none => exact (old (by simp [Previous,got])).elim
      | some source =>
        cases selected : LFSequencePlan.select source path with
        | none => exact (old (by simp [Previous,got,selected])).elim
        | some result =>
          simp only [choose,chooseFile_eq,got,selected] at ok
          cases result with
          | none => simp [Route.prepare] at ok
          | some t =>
            simp only [Route.prepare] at ok
            exact ⟨source,path,bytes,t,rfl,GoldSpine.decode_iff.mp got,
              (Prod.mk.inj (Except.ok.inj ok)).2.symm⟩
  · rintro ⟨source,path,bytes,t,rfl,original,rfl⟩
    rw [sequence_file t (GoldSpine.decode_iff.mpr original)]; rfl

#print axioms report_iff

include raw

theorem reader (hash : Suite) (mode : Mode) :
    (choose (.file path input)).prepare hash mode =
      .ok (.sequence,GoldAdmission.prepareReader hash 256 mode t.text) := by
  rw [sequence_file t raw]
  rfl

theorem writer_eq (ok : sequenceAssignment t request = .ok ws) (hash : Suite) (mode : Mode) :
    (choose (.file path input)).writer hash mode request =
      GoldAdmission.prepareWriter hash 256 mode t.text.toUTF8 (GoldValues.encode ws) := by
  rw [sequence_file t raw,Route.writer,ok]
  rfl

theorem refusal {why : String} (miss : sequenceAssignment t request = .error why)
    (hash : Suite) (mode : Mode) :
    (choose (.file path input)).writer hash mode request = .error why := by
  rw [sequence_file t raw,Route.writer,miss]
  rfl

theorem ready_iff (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    (∃ j, (choose (.file path input)).writer hash mode request = .ok j) ↔
      ∃ xs, sequenceAssignment t request = .ok xs := by
  cases hit : sequenceAssignment t request with
  | error why => rw [refusal t raw hit]; simp
  | ok xs =>
    rw [writer_eq t raw hit]
    obtain ⟨_,_,built,layout⟩ := t.physical
    have decoded := t.decoded
    have valid := checked t hit
    rw [t.rendered,layout] at decoded ⊢
    rw [layout] at valid
    exact iff_of_true (ChoiceRelation.ready built decoded valid hash mode) ⟨_,rfl⟩

theorem graph_ready (hash : Suite) (mode : Mode) (graph : ByteArray) :
    (∃ j, (choose (.file path input)).writer hash mode (some graph) = .ok j) ↔
      ∃ xs dag, GoldSpine.Original graph dag ∧ ∃ roots,
        LFSequencePlan.authenticate t.s dag = some roots ∧ Record.check t.tape xs = true ∧
          t.decode xs = some (roots.map LFRelative.Sequence.Root.term) ∧
          t.actuals xs = some (roots.map LFRelative.Sequence.Root.actual) := by
  simp only [ready_iff t raw,graph_iff]

theorem search_ready (hash : Suite) (mode : Mode) :
    (∃ j, (choose (.file path input)).writer hash mode none = .ok j) ↔
      ∃ xs, t.solve = .ok xs :=
  ready_iff t raw hash mode none

theorem no_job (no : ¬Feasible t) (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    ∃ why, (choose (.file path input)).writer hash mode request = .error why := by
  cases hit : sequenceAssignment t request with
  | ok ws => exact (no ⟨ws,checked t hit⟩).elim
  | error why => exact ⟨why,refusal t raw hit hash mode⟩

include t in
theorem verified (law : NativeJoint.Xof hash)
    (ready : (choose (.file path input)).writer hash mode request = .ok job)
    (issued : GoldWriterInput.run job tape = some proof) :
    ∃ r, (choose (.file path input)).prepare hash mode = .ok (.sequence,r) ∧
      r.run proof = true := by
  obtain ⟨_,ok⟩ := (ready_iff t raw hash mode request).mp ⟨job,ready⟩
  rw [writer_eq t raw ok] at ready
  obtain ⟨_,same,pass⟩ := GoldAdmission.verified law ready issued
  rw [Utf8.roundtrip] at same
  cases Option.some.inj same
  exact ⟨_,reader t raw hash mode,pass⟩

#print axioms graph_iff
#print axioms checked
#print axioms answers
#print axioms same_record_iff
#print axioms native
#print axioms admitted_iff
#print axioms meaning
#print axioms reader
#print axioms ready_iff
#print axioms graph_ready
#print axioms search_ready
#print axioms no_job
#print axioms verified

theorem reports {claim : Prop} (valid : Feasible t → claim)
    (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some t.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧
          r.run b = true ∧ ¬ (c = .sequence ∧ claim)) := by
  obtain ⟨route,hit,unchanged⟩ := native t mode
  have bound := GoldSpine.soundPlan (some t.text) mode obs (claim:=claim)
    (fun h b => (GoldAdmission.prepareReader h 256 mode t.text).run b) (by
      intro h b pass
      dsimp only at pass
      rw [GoldAdmission.reader_eq hit,route.native unchanged] at pass
      exact ⟨_,rfl,pass⟩)
    (by
      intro text e
      cases e
      refine ⟨route.plan,?_,fun ok => valid ((admitted_iff t route).mp ok)⟩
      have decoded := route.decoded
      rw [route.native unchanged] at decoded
      exact decoded)
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,issued,c,r,ready,pass,bad⟩
  rw [reader t raw] at ready
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ready)
  exact ⟨⟨b,issued,pass⟩,fun ok => bad ⟨rfl,ok⟩⟩

theorem accepted (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some t.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧
          r.run b = true ∧ ¬ (c = .sequence ∧ LFSequencePlan.Established t.s)) :=
  reports t raw (meaning t) mode obs

-- The same binding terms support every written assertion at its
-- lexical stop. The observer bound concerns existence for this plan.
theorem accepted_fixed (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some t.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧ r.run b = true ∧
          ¬(c = .sequence ∧ ∃ ts gs, LFSequencePlan.Answers t.s t.problem.start ts gs ∧
            ∀ a ∈ t.s.checks, ∃ u,
              EventText.Subject.Replay.Has
                (LFRelative.Sequence.scope t.s.decls.toArray
                  (LFSequencePlan.history t.problem.start ts
                    (LFSequencePlan.Fixed.visible t.problem.start t.s.targets.length a) a.stop))
                a.term a.goal u ∧ Usage.run u [] = some [])) := by
  apply reports t raw _ mode obs
  rintro ⟨words,valid⟩
  obtain ⟨ts,gs,_,_,ok⟩ := t.answers valid
  refine ⟨ts,gs,ok,?_⟩
  intro a mem
  obtain ⟨u,typed,used⟩ := (ok.fixed a mem).2.2.proof
  exact ⟨u,typed.has,used⟩

#print axioms accepted_fixed

theorem unsatisfiable (no : ¬Feasible t) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some t.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧ r.run b = true) := by
  simpa using reports t raw (claim:=False) no mode obs

#print axioms reports
#print axioms accepted
#print axioms unsatisfiable
end No.GoldSpineDispatch.Sequence
