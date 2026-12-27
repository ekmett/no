import GoldSpineDispatchSound
import LFSequenceAssignment
import GoldSequenceAdmission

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
    (t : LFSequencePlan.Dispatch.Selected source path) (raw : GoldSpine.decode input = some source)
    {request : Option ByteArray} {ws : List Nat}
    {mode : Mode} {hash : Suite} {job : Job} {tape proof : Bytes}

theorem sequence_file {source path : String} {input : ByteArray}
    (t : LFSequencePlan.Dispatch.Selected source path) (raw : GoldSpine.decode input = some source) :
    choose (.file path input) = .sequence t := by
  have selected : LFSequencePlan.Dispatch.select source path = some (some t) :=
    Option.join_eq_some_iff.mp t.chosen
  simp only [choose,chooseFile_eq,raw,selected]

-- A singleton sequence verdict is possible only where the previous
-- file compiler returned no statement, independently of any proof.
include raw in
theorem singleton_previous_none (single : t.s.multiple = false) :
    GoldLFAdmission.compile (.file path input) = none := by
  have miss : LFRelativeRoute.select path source = none := by
    cases t with
    | finite p _ => exact p.eligible.resolve_left (by simpa using single)
    | payload p _ =>
      have many := (Option.filter_eq_some_iff.mp p.parsed).2
      exact False.elim (Bool.noConfusion (many.symm.trans single))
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
      match LFSequencePlan.Dispatch.target source path with
      | none => .unsupportedSequence ((LFSequencePlan.Dispatch.chooseFile source path).diagnostic unsupported)
      | some t => .sequence t := by
  have selected : LFRelative.Sequence.parse code = some sch := by
    simp [LFRelative.Sequence.parse,parsed,LFRelative.Sequence.Schedule.multiple,fixed]
  have chosen : LFSequencePlan.Dispatch.select source path ≠ none := fun missing =>
    (LFSequencePlan.select_none.mp (LFSequencePlan.Dispatch.select_none.mp missing)).1 ⟨code,sch,loaded,selected⟩
  rw [choose,chooseFile_eq,raw]
  cases hit : LFSequencePlan.Dispatch.select source path with
  | none => exact (chosen hit).elim
  | some result => cases result <;> simp [LFSequencePlan.Dispatch.target,hit]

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
      LFSequencePlan.Answers t.s t.start ts gs :=
  t.answers (checked t ok)

theorem same_record_iff {other : Option ByteArray} {ys : List Nat}
    (left : sequenceAssignment t request = .ok ws)
    (right : sequenceAssignment t other = .ok ys) :
    ws = ys ↔ t.actuals ws = t.actuals ys ∧ t.decode ws = t.decode ys := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · exact fun same => t.unique (checked t left) (checked t right) same

theorem native (t : LFSequencePlan.Target source path) (mode : Mode) :
    ∃ r, GoldAdmission.select mode t.text = some r ∧ r.lowered = false := by
  obtain ⟨_,_,built,layout⟩ := t.physical
  have decoded := t.decoded
  rw [t.rendered,layout] at decoded ⊢
  exact ChoiceRelation.native built decoded mode

theorem admitted (mode : Mode) :
    ∃ r, GoldAdmission.select mode t.text = some r := by
  cases t with
  | finite p _ =>
    obtain ⟨r,selected,_⟩ := native p mode
    exact ⟨_,selected⟩
  | payload p _ => exact p.admitted mode

-- Only the selected arithmetic route determines the observer's plan.
def statement (mode : Mode) :=
  (GoldAdmission.select mode t.text).map (·.text)

theorem finite_statement (p : LFSequencePlan.Target source path)
    (miss : (LFSequencePlan.Dispatch.inspect source path).1 = none) (mode : Mode) :
    statement (.finite p miss) mode = some p.text := by
  obtain ⟨r,hit,old⟩ := native p mode
  simp [statement,LFSequencePlan.Dispatch.Selected.text,hit,r.native old]

theorem same_source {other file : String} (u : LFSequencePlan.Dispatch.Selected other file)
    (same : t.text = u.text) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" :=
  t.same_source u same

private theorem original (r : GoldAdmission.Route mode t.text) :
    (LimbSuffix.recover r.plan.slots).getD r.text = t.text := by
  cases flag : r.lowered with
  | true => rw [r.identity flag]; rfl
  | false =>
    have same := r.native flag
    have eq := r.decoded
    rw [same,t.decoded] at eq
    rw [← Option.some.inj eq,t.no_limb,same]; rfl

theorem statement_injective {other file : String} (u : LFSequencePlan.Dispatch.Selected other file)
    (same : statement t mode = statement u mode) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" := by
  obtain ⟨r,first⟩ := admitted t mode
  obtain ⟨q,second⟩ := admitted u mode
  simp only [statement,first,second,Option.map_some,Option.some.injEq] at same
  have plan := r.decoded
  rw [same,q.decoded] at plan
  apply same_source t u
  exact (original t r).symm.trans (by rw [same,←Option.some.inj plan,original u q])

#print axioms statement_injective

-- Infeasibility here concerns the compiled choices. An LF term
-- outside those choices may still inhabit the same declared goal.
abbrev Feasible := ∃ xs, Record.check t.tape xs = true

theorem admitted_iff (r : GoldAdmission.Route mode t.text) :
    (∃ xs, Record.check r.plan xs = true) ↔ Feasible t := by
  rw [← r.exact,Option.some.inj (r.parsed.symm.trans t.decoded)]

theorem meaning (valid : Feasible t) : LFSequencePlan.Established t.s := by
  obtain ⟨_,ok⟩ := valid
  obtain ⟨_,_,_,_,typed⟩ := t.answers ok
  exact ⟨_,_,_,typed⟩

-- A sequence verdict identifies the exact bounded source. The private
-- assignment and the proof bytes play no role in selecting the claim.
theorem report_iff {s : GoldLFAdmission.Source} {file : GoldVerifierInput.Read}
    (hash : Suite) (mode : Mode) :
    (choose s).prepare hash mode = .ok (.sequence,file) ↔
      ∃ source path input, ∃ t : LFSequencePlan.Dispatch.Selected source path,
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
        cases selected : LFSequencePlan.Dispatch.select source path with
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
    apply iff_of_true _ ⟨_,rfl⟩
    have valid := checked t hit
    cases t with
    | payload p _ => exact (GoldLFSearch.admitted_iff p.decoded valid hash mode).mpr (p.available mode)
    | finite p _ =>
      obtain ⟨_,_,built,layout⟩ := p.physical
      have decoded := p.decoded
      rw [LFSequencePlan.Dispatch.Selected.text,p.rendered,layout]
      rw [p.rendered,layout] at decoded
      rw [LFSequencePlan.Dispatch.Selected.tape,layout] at valid
      exact ChoiceRelation.ready built decoded valid hash mode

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
#print axioms admitted
#print axioms finite_statement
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
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement t mode) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧
          r.run b = true ∧ ¬ (c = .sequence ∧ claim)) := by
  obtain ⟨route,hit⟩ := admitted t mode
  have bound := GoldSpine.soundPlan (statement t mode) mode obs (claim:=claim)
    (fun h b => (GoldAdmission.prepareReader h 256 mode t.text).run b) (by
      intro h b pass
      dsimp only at pass
      rw [GoldAdmission.reader_eq hit] at pass
      exact ⟨_,by rw [statement,hit]; rfl,pass⟩)
    (by
      intro text e
      simp only [statement,hit,Option.map_some,Option.some.injEq] at e
      cases e
      exact ⟨route.plan,route.decoded,fun ok => valid ((admitted_iff t route).mp ok)⟩)
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,issued,c,r,ready,pass,bad⟩
  rw [reader t raw] at ready
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ready)
  exact ⟨⟨b,issued,pass⟩,fun ok => bad ⟨rfl,ok⟩⟩

theorem accepted (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement t mode) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧
          r.run b = true ∧ ¬ (c = .sequence ∧ LFSequencePlan.Established t.s)) :=
  reports t raw (meaning t) mode obs

-- The same binding terms support every written assertion at its
-- lexical stop. The observer bound concerns existence for this plan.
theorem accepted_fixed (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement t mode) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧ r.run b = true ∧
          ¬(c = .sequence ∧ ∃ ts gs, LFSequencePlan.Answers t.s t.start ts gs ∧
            ∀ a ∈ t.s.checks, ∃ u,
              EventText.Subject.Replay.Has
                (LFRelative.Sequence.scope t.s.decls.toArray
                  (LFSequencePlan.history t.s.definitions t.start ts
                    (LFSequencePlan.Fixed.visible t.start t.s.targets.length a) a.stop))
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
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement t mode) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c r,
        (choose (.file path input)).prepare (hashes ω) mode = .ok (c,r) ∧ r.run b = true) := by
  simpa using reports t raw (claim:=False) no mode obs

#print axioms reports
#print axioms accepted
#print axioms unsatisfiable
end No.GoldSpineDispatch.Sequence
