import GoldSpineDispatch
import LFSequenceDispatchSound
import GoldOpenLawSound

/- A singleton may use the sequence route only after the previous
   compiler declined. Once selected, a plan controls both writers
   and the public reader, including failures. -/
namespace No.GoldSpineDispatch
set_option autoImplicit false
open GoldLFAdmission (Source)
open NativeFri (Suite)
open GoldProtocol (Mode)
open EventText.ModuleSnapshot (Snapshot)
open OpenLawRoute (dispatch_ordinary_iff dispatch_laws_iff decide_previous_iff)

variable {snap : Snapshot} {s : Source} (hash : Suite) (mode : Mode)

theorem prior {t : ModuleApplications.Target snap}
    (built : ModuleApplications.target snap = some t) :
    choose (.modules snap) = .prior t built := by
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans (decide_previous_iff.mpr (dispatch_ordinary_iff.mpr built))
  rfl

theorem selected (p : GoldOpenLaw.Plan snap) : choose (.modules snap) = .laws p := by
  have chosen := decide_previous_iff.mpr (dispatch_laws_iff.mpr p.service.chosen)
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans p.active
  rfl

theorem direct (v : OpenLawRoute.Selected snap) (no : v.target = none) :
    choose (.modules snap) = .direct := by
  have chosen := decide_previous_iff.mpr (dispatch_laws_iff.mpr v.chosen)
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans no
  rfl

-- Ordinary files use the same admission, writer and failure paths as
-- before. Once the source selects a sequence, even refusal is final.
def Previous : Source → Prop
  | .file path input =>
    ∀ source, GoldSpine.decode input = some source → LFSequencePlan.Dispatch.select source path = none
  | .modules snap => OpenLawRoute.decide snap = none ∨ (ModuleApplications.target snap).isSome

theorem previous_iff {path source : String} {input : ByteArray}
    (raw : GoldSpine.decode input = some source) :
    Previous (.file path input) ↔
      (¬∃ code sch, Literate.source path source = .ok code ∧
        LFRelative.Sequence.parse code = some sch) ∧ LFSequencePlan.target source path = none := by
  simp only [Previous,raw,Option.some.injEq,forall_eq']
  exact LFSequencePlan.Dispatch.select_none.trans LFSequencePlan.select_none

-- A file previously handled as a single judgment keeps the exact
-- compiler selected from its public source, even on a graph failure.
theorem previous_selected {path source : String} {input : ByteArray}
    {x : LFRelativeRoute.Selection path source}
    (raw : GoldSpine.decode input = some source)
    (single : ¬∃ code sch, Literate.source path source = .ok code ∧
      LFRelative.Sequence.parse code = some sch)
    (chosen : LFRelativeRoute.select path source = some x) : Previous (.file path input) := by
  simp only [Previous,raw,Option.some.injEq,forall_eq']
  exact LFSequencePlan.Dispatch.select_none.mpr <| LFSequencePlan.select_old single chosen

-- This is the former single-file selection, retaining the inspected
-- source so its projection and source-only solver share one decision.
def Route.file (path : String) (bytes : ByteArray) : Route :=
  match GoldSpine.decode bytes with
  | none => .invalidFile
  | some source => .inspected (LFRelativeRoute.inspect path source) rfl

theorem chooseFile_eq (path : String) (bytes : ByteArray) :
    chooseFile path bytes =
      match GoldSpine.decode bytes with
      | none => .file path bytes
      | some source =>
        match LFSequencePlan.Dispatch.select source path with
        | none => .file path bytes
        | some none => .unsupportedSequence ((LFSequencePlan.Dispatch.chooseFile source path).diagnostic unsupported)
        | some (some t) => .sequence t := by
  unfold chooseFile Route.file
  cases GoldSpine.decode bytes with
  | none => rfl
  | some source =>
    simp only [LFSequencePlan.Dispatch.select]
    cases LFSequencePlan.Dispatch.chooseFile source path with
    | prior result chosen => subst result; rfl
    | sequence t _ => cases t <;> rfl

#print axioms chooseFile_eq

theorem previous_file {path : String} {input : ByteArray} (old : Previous (.file path input)) :
    choose (.file path input) = .file path input := by
  rw [Previous] at old
  rw [choose,chooseFile_eq]
  cases hit : GoldSpine.decode input with
  | none => rfl
  | some source => simp only [old source hit]

theorem sequence_refused {source path : String} {input : ByteArray}
    (raw : GoldSpine.decode input = some source) (miss : LFSequencePlan.Dispatch.select source path = some none)
    (request : Option ByteArray) :
    let r := choose (.file path input)
    let reason := (LFSequencePlan.Dispatch.chooseFile source path).diagnostic unsupported
    r.stop = some reason ∧ r.prepare hash mode = .error reason ∧
      r.writer hash mode request = .error reason := by
  simp only [choose,chooseFile_eq,raw,miss]
  exact ⟨rfl,rfl,rfl⟩

#print axioms previous_iff
#print axioms previous_selected
#print axioms previous_file
#print axioms sequence_refused

theorem previous {t : ModuleApplications.Target snap}
    (built : ModuleApplications.target snap = some t) : Previous (.modules snap) := by
  rw [Previous,built]
  exact .inr rfl

private theorem missing (no : Previous (.modules snap))
    (off : ModuleApplications.target snap = none) :
    choose (.modules snap) = .missing := by
  rw [Previous,off] at no
  have empty := no.resolve_right (by simp)
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans empty
  rfl

private theorem reader_at {path source : String} {input : ByteArray}
    (raw : GoldSpine.decode input = some source)
    (result : LFRelativeRoute.Inspection path source) (chosen : LFRelativeRoute.inspect path source = result) :
    (Route.inspected result chosen).prepare hash mode =
      (GoldLFAdmission.prepare hash 256 mode (.file path input)).map fun (c,r) => (.existing c,r) := by
  simp only [GoldLFAdmission.prepare,GoldLFAdmission.compile,GoldRelative.plan,raw,
    Option.bind_eq_bind,Option.bind_some,LFRelativeRoute.planFile,LFRelativeRoute.select,chosen]
  cases result <;> rfl

private theorem graph_at {path source : String} {input : ByteArray}
    (raw : GoldSpine.decode input = some source)
    (result : LFRelativeRoute.Inspection path source) (chosen : LFRelativeRoute.inspect path source = result)
    (graph : ByteArray) :
    (Route.inspected result chosen).writer hash mode (some graph) =
      GoldLFAdmission.writer hash 256 mode (.file path input) graph := by
  simp only [GoldLFAdmission.writer,GoldLFAdmission.project,GoldRelative.project,raw,
    Option.bind_eq_bind,Option.bind_some,LFRelativeRoute.select,chosen]
  cases result with
  | error => cases GoldSpine.decode graph <;> rfl
  | ok t =>
    cases h : GoldSpine.decode graph with
    | none => simp [Route.writer.eq_def,h]; rfl
    | some dag =>
      simp only [Route.writer.eq_def,h]
      simp only [Option.bind_some,Except.toOption]
      cases t.record dag <;> rfl

theorem reader_unchanged (old : Previous s) :
    (choose s).prepare hash mode =
      (GoldLFAdmission.prepare hash 256 mode s).map fun (c,r) => (.existing c,r) := by
  cases s with
  | file path input =>
    rw [previous_file old,Route.file]
    cases h : GoldSpine.decode input with
    | none => simp [GoldLFAdmission.prepare,GoldLFAdmission.compile,GoldRelative.plan,h]; rfl
    | some source => exact reader_at hash mode h _ rfl
  | modules snap =>
    cases built : ModuleApplications.target snap with
    | none => rw [missing old built,GoldLFAdmission.prepare,GoldLFAdmission.compile,built]; rfl
    | some t => rw [prior built,GoldLFAdmission.prepare,GoldLFAdmission.compile,built]; rfl

theorem graph_unchanged (old : Previous s) (graph : ByteArray) :
    (choose s).writer hash mode (some graph) = GoldLFAdmission.writer hash 256 mode s graph := by
  cases s with
  | file path input =>
    rw [previous_file old,Route.file]
    cases h : GoldSpine.decode input with
    | none => simp [GoldLFAdmission.writer,GoldLFAdmission.project,GoldRelative.project,h]; rfl
    | some source => exact graph_at hash mode h _ rfl graph
  | modules snap =>
    rw [GoldLFAdmission.writer,GoldLFAdmission.project,GoldModulesWriter.project]
    cases built : ModuleApplications.target snap with
    | none =>
      rw [missing old built]
      cases GoldSpine.decode graph <;> rfl
    | some t =>
      rw [prior built,Route.writer]
      cases GoldSpine.decode graph with
      | none => rfl
      | some dag =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases t.record dag <;> rfl

theorem search_unchanged (old : Previous s) :
    (choose s).writer hash mode none = GoldLFSearch.writer hash mode s := by
  cases s with
  | file path input =>
    rw [previous_file old,Route.file,GoldLFSearch.writer]
    cases GoldSpine.decode input with
    | none => rfl
    | some source =>
      simp only [Route.writer,LFRelativeSearch.solveAt_eq]
      cases LFRelativeSearch.solve path source <;> rfl
  | modules snap =>
    cases built : ModuleApplications.target snap with
    | none => rw [missing old built,GoldLFSearch.writer,ModuleSearch.solve,Option.attach_eq_none_iff.mpr built]; rfl
    | some t => rw [prior built,GoldLFSearch.writer,ModuleSearch.solve_at built]; rfl

theorem notice_unchanged (old : Previous s) : (choose s).notice mode = none := by
  cases s with
  | file path input =>
    rw [previous_file old,Route.file]
    cases GoldSpine.decode input <;> rfl
  | modules snap =>
    cases built : ModuleApplications.target snap with
    | none => rw [missing old built]; rfl
    | some t => rw [prior built]; rfl

#print axioms reader_unchanged
#print axioms graph_unchanged
#print axioms search_unchanged
#print axioms notice_unchanged

theorem direct_refused (v : OpenLawRoute.Selected snap) (no : v.target = none)
    (graph : Option ByteArray) :
    (choose (.modules snap)).prepare hash mode = .error OpenLawRoute.determined ∧
      (choose (.modules snap)).writer hash mode graph = .error OpenLawRoute.determined := by
  rw [direct v no]
  exact ⟨rfl,rfl⟩

theorem picked (p : GoldOpenLaw.Plan snap) (graph : Option ByteArray) :
    (choose (.modules snap)).prepare hash mode = .ok (.openLaws,p.reader hash mode) ∧
      (choose (.modules snap)).writer hash mode graph = p.writer hash mode graph := by
  rw [selected p]
  exact ⟨rfl,rfl⟩

theorem comparison (p : Comparison snap) : choose (.modules snap) = .comparison p := by
  have chosen := p.service.chosen
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans p.active
  rfl

theorem singleton (v : OpenLaw.Related.Selected snap) (no : v.target = none) :
    choose (.modules snap) = if v.publicCaller.isSome then .direct else .conflict := by
  have chosen := v.chosen
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans no
  rfl

theorem incompatible (v : OpenLaw.Related.Selected snap) (no : v.target = none)
    (conflict : v.publicCaller = none) (graph : Option ByteArray) :
    (choose (.modules snap)).prepare hash mode = .error OpenLaw.Related.inconsistent ∧
      (choose (.modules snap)).writer hash mode graph = .error OpenLaw.Related.inconsistent := by
  rw [singleton v no,conflict]; exact ⟨rfl,rfl⟩

#print axioms incompatible

theorem permutation (p : PermutationPlan snap) : choose (.modules snap) = .permutation p := by
  have chosen := p.service.chosen
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans p.active
  rfl

theorem permutation_public (v : OpenLaw.Template.Selected snap) (no : v.target = none) :
    choose (.modules snap) = if v.publicCaller.isSome then .direct else .conflict := by
  have chosen := v.chosen
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans no
  rfl

theorem permutation_refused (v : OpenLaw.Template.Selected snap) (no : v.target = none)
    (graph : Option ByteArray) :
    let r := choose (.modules snap)
    let reason := if v.publicCaller.isSome then OpenLawRoute.determined else OpenLaw.Template.inconsistent
    r.stop = some reason ∧ r.prepare hash mode = .error reason ∧
      r.writer hash mode graph = .error reason := by
  rw [permutation_public v no]
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem assignment_graph_iff (project : String → Option (List Nat))
    (solve : Unit → Except String (List Nat)) {graph : ByteArray} {words : List Nat} :
    assignment project solve (some graph) = .ok words ↔
    ∃ dag, GoldSpine.Original graph dag ∧ project dag = some words := by
  rw [assignment]
  generalize done : (GoldSpine.decode graph).bind project = work
  simp only [← GoldSpine.decode_iff,← Option.bind_eq_some_iff,done]
  cases work <;> simp

#print axioms permutation
#print axioms permutation_refused
#print axioms assignment_graph_iff

-- Every open verdict requires a source-selected statement.
theorem report_iff {reader : GoldVerifierInput.Read} :
    (choose s).prepare hash mode = .ok (.openLaws,reader) ↔
      ∃ snap, s = .modules snap ∧
        ((∃ p : GoldOpenLaw.Plan snap, reader = p.reader hash mode) ∨
          (∃ p : Comparison snap, reader = GoldAdmission.prepareReader hash 256 mode p.target.text) ∨
          ∃ p : PermutationPlan snap, reader = GoldAdmission.prepareReader hash 256 mode p.target.text) := by
  constructor
  · intro ready
    by_cases old : Previous s
    · rw [reader_unchanged hash mode old] at ready
      cases h : GoldLFAdmission.prepare hash 256 mode s <;> simp [h,Except.map] at ready
    cases s with
    | file path bytes =>
      cases raw : GoldSpine.decode bytes with
      | none => exact (old (by simp [Previous,raw])).elim
      | some source =>
        cases hit : LFSequencePlan.Dispatch.select source path with
        | none => exact (old (by simp [Previous,raw,hit])).elim
        | some result =>
          simp only [choose,chooseFile_eq,raw,hit] at ready
          cases result <;> simp [Route.prepare] at ready
    | modules snap =>
      refine ⟨snap,rfl,?_⟩
      cases hit : OpenLawRoute.decide snap with
      | none => exact (old (.inl hit)).elim
      | some d =>
        cases d with
        | previous prior =>
          cases prior with
          | ordinary t =>
            have active := dispatch_ordinary_iff.mp (decide_previous_iff.mp hit)
            exact (old (previous active)).elim
          | laws v =>
            cases out : v.target with
            | none =>
              rw [(direct_refused hash mode v out none).1] at ready
              contradiction
            | some t =>
              let p : GoldOpenLaw.Plan snap := ⟨v,t,out⟩
              rw [(picked hash mode p none).1] at ready
              exact .inl ⟨p,(Prod.mk.inj (Except.ok.inj ready)).2.symm⟩
        | comparison v =>
          cases out : v.target with
          | none =>
            rw [singleton v out] at ready
            split at ready <;> contradiction
          | some t =>
            let p : Comparison snap := ⟨v,t,out⟩
            rw [comparison p,Route.prepare] at ready
            exact .inr (.inl ⟨p,(Prod.mk.inj (Except.ok.inj ready)).2.symm⟩)
        | permutation v =>
          cases out : v.target with
          | none =>
            rw [permutation_public v out] at ready
            split at ready <;> contradiction
          | some t =>
            let p : PermutationPlan snap := ⟨v,t,out⟩
            rw [permutation p,Route.prepare] at ready
            exact .inr (.inr ⟨p,(Prod.mk.inj (Except.ok.inj ready)).2.symm⟩)
  · rintro ⟨snap,rfl,⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩⟩
    · exact (picked hash mode p none).1
    · rw [comparison p]; rfl
    · rw [permutation p]; rfl

open GoldFinish (Observer)
open NativeWorld (hashes)

theorem accepted (p : GoldOpenLaw.Plan snap) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (p.statement mode) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true ∧ ¬ (c = .openLaws ∧ p.Established)) := by
  have bound := p.sound mode obs
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,issued,c,r,ready,pass,bad⟩
  rw [(picked _ mode p none).1] at ready
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ready)
  exact ⟨⟨b,issued,pass⟩,fun ok => bad ⟨rfl,ok⟩⟩

#print axioms direct_refused
#print axioms picked
#print axioms report_iff
#print axioms accepted
end No.GoldSpineDispatch
