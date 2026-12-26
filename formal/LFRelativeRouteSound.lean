import LFRelativeRoute
import LFGroundLinkSound
import ModuleApplications
import LimbSuffix

namespace No.LFRelative.Target
set_option autoImplicit false
variable {path source dag full plan record : String} (t : Target source path)

theorem graph_record (ok : t.record dag = some full) :
    t.link t.text full (some dag) = true := by
  obtain ⟨words,accepted,sent⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,read,endOfFile⟩ := Option.bind_eq_some_iff.mp sent
  cases endOfFile
  simp [guard] at read
  simp [link,read,accepted]

theorem link_iff :
    t.link plan record none = true ↔
      plan = t.text ∧ ∃ words, Boundary.record t.tape record = some words ∧
        Record.check t.tape words = true := by
  simp [link,Option.any_eq_true]

theorem linked (ok : t.link plan record (some dag) = true) : t.link plan record none = true := by
  simp [link,Option.any_eq_true] at ok
  obtain ⟨eq,words,read,hit⟩ := ok
  refine t.link_iff.mpr ⟨eq,words,read,?_⟩
  simp [inputs,guard,Option.bind_eq_some_iff] at hit
  grind

#print axioms graph_record
#print axioms link_iff
#print axioms linked
end No.LFRelative.Target

/- The appended public words identify a relative source independently
   of any private record and of the number of preceding cells. -/
namespace No.LFRelativeRoute
set_option autoImplicit false
open LFRelative
variable {path source plan record dag : String}

theorem legacy_separated (t : Applications.Target source path) :
    SourceFrame.recover t.program.tape.slots = none := by
  obtain ⟨_,last,large⟩ := ModuleTag.target_last t
  exact SourceFrame.foreign last (by omega)

theorem module_separated {snap} (t : ModuleApplications.Target snap) :
    SourceFrame.recover t.tape.slots = none := by
  obtain ⟨front,shape⟩ := t.bound
  apply SourceFrame.foreign (t:=1) _ (by decide)
  simp [shape,List.getLast?_append]

theorem lowered_separated (front : Record.Slots) (text : String) :
    SourceFrame.recover (front ++ LimbSuffix.slots text) = none := by
  apply SourceFrame.foreign (t:=2) _ (by decide)
  simp [LimbSuffix.slots,LimbSuffix.words,List.getLast?_append]

#print axioms legacy_separated
#print axioms module_separated
#print axioms lowered_separated

theorem relative_source (t : LFRelative.Target source path) :
    SourceFrame.recover t.tape.slots = some (source,path.endsWith ".lno") := by
  obtain ⟨_,shape⟩ := t.bound
  rw [shape,SourceFrame.roundtrip]

theorem ground_source (t : Ground.Target source path) :
    Ground.SourceFrame.recover t.tape.slots = some (source,path.endsWith ".lno") := by
  obtain ⟨_,shape⟩ := t.bound
  rw [shape,Ground.SourceFrame.roundtrip]

theorem ground_separated (t : Ground.Target source path) :
    SourceFrame.recover t.tape.slots = none := by
  obtain ⟨_,last,tag⟩ := Ground.SourceFrame.marker (ground_source t)
  exact SourceFrame.foreign last (by omega)

-- Equality of public texts also fixes the parsed signature, goal and
-- candidate rows, even under a different spelling of the source path.
theorem same_source {file other : String} (t : LFRelative.Target source path)
    (u : LFRelative.Target other file) (same : t.text = u.text) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" ∧
      t.code = u.code ∧ t.s = u.s ∧ t.bs = u.bs := by
  have tape : t.tape = u.tape := Option.some.inj (t.decoded.symm.trans (same ▸ u.decoded))
  have recovered := relative_source t
  rw [tape,relative_source] at recovered
  obtain ⟨bytes,syntaxKind⟩ := Prod.mk.inj (Option.some.inj recovered.symm)
  have loaded : Literate.source path source = Literate.source file other := by
    simp only [Literate.source,bytes,syntaxKind]
  have code := t.loaded
  rw [loaded,u.loaded] at code
  have parsed := t.parsed
  rw [← Except.ok.inj code,u.parsed] at parsed
  have picked := t.selected
  rw [← Option.some.inj parsed,u.selected] at picked
  exact ⟨bytes,syntaxKind,(Except.ok.inj code).symm,
    (Option.some.inj parsed).symm,(Option.some.inj picked).symm⟩

-- In particular the submitted proof cannot choose a different table
-- of ground applications, even if the file has been renamed.
theorem same_ground {file other : String} (t : Ground.Target source path)
    (u : Ground.Target other file) (same : t.text = u.text) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" ∧
      t.code = u.code ∧ t.s = u.s ∧ t.rs = u.rs ∧ t.g = u.g ∧
      t.level = u.level ∧ t.ss = u.ss := by
  have tape : t.tape = u.tape := Option.some.inj (t.decoded.symm.trans (same ▸ u.decoded))
  have recovered := ground_source t
  rw [tape,ground_source] at recovered
  obtain ⟨bytes,syntaxKind⟩ := Prod.mk.inj (Option.some.inj recovered.symm)
  have loaded : Literate.source path source = Literate.source file other := by
    simp only [Literate.source,bytes,syntaxKind]
  have code := Except.ok.inj (t.loaded.symm.trans (loaded.trans u.loaded))
  have parsed := t.parsed
  rw [code,u.parsed] at parsed
  have decls := (Option.some.inj parsed).symm
  have rules := t.extracted
  rw [decls,u.extracted] at rules
  obtain ⟨rs,goal⟩ := Prod.mk.inj (Option.some.inj rules.symm)
  have levels := t.ranked
  rw [decls,rs,u.ranked] at levels
  have height := (Option.some.inj levels).symm
  have forest := t.planted
  rw [rs,goal,height,u.planted] at forest
  exact ⟨bytes,syntaxKind,code,decls,rs,goal,height,(Option.some.inj forest).symm⟩

#print axioms same_ground
#print axioms same_source

-- A matching plan can never change the source bytes, change how they
-- are parsed or pass as an older application plan.
theorem identified {other file : String} (t : LFRelative.Target source path)
    (built : planFile file other = some t.text) :
    other = source ∧ file.endsWith ".lno" = path.endsWith ".lno" ∧
      Applications.target other file = none ∧
      ∃ u, LFRelative.target other file = some u ∧ u.tape = t.tape := by
  obtain ⟨s,chosen,same⟩ := Option.map_eq_some_iff.mp built
  have eq : s.tape = t.tape :=
    Option.some.inj (s.decoded.symm.trans (same ▸ t.decoded))
  have recovered := relative_source t
  rw [← eq] at recovered
  cases s with
  | legacy old =>
    rw [Selection.tape,legacy_separated] at recovered
    contradiction
  | relative u =>
    rw [Selection.tape,relative_source] at recovered
    obtain ⟨bytes,syntaxKind⟩ := Prod.mk.inj (Option.some.inj recovered)
    obtain ⟨previous,new⟩ := relative_iff.mp chosen
    exact ⟨bytes,syntaxKind,previous,u,new,eq⟩
  | ground u =>
    rw [Selection.tape,ground_separated] at recovered
    contradiction

-- The constructive target has its own syntax tags, so recovering
-- the same bytes also recovers the same public choice of compiler.
theorem ground_identified {other file : String} (t : Ground.Target source path)
    (built : planFile file other = some t.text) :
    other = source ∧ file.endsWith ".lno" = path.endsWith ".lno" ∧
      ∃ u, select file other = some (.ground u) ∧ u.tape = t.tape := by
  obtain ⟨s,chosen,same⟩ := Option.map_eq_some_iff.mp built
  have eq : s.tape = t.tape :=
    Option.some.inj (s.decoded.symm.trans (same ▸ t.decoded))
  have recovered := ground_source t
  rw [← eq] at recovered
  cases s with
  | legacy old =>
    obtain ⟨_,last,large⟩ := ModuleTag.target_last old
    rw [Selection.tape,Ground.SourceFrame.foreign last (by omega)] at recovered
    contradiction
  | relative u =>
    have impossible := ground_separated t
    rw [← eq,Selection.tape,relative_source] at impossible
    contradiction
  | ground u =>
    rw [Selection.tape,ground_source] at recovered
    obtain ⟨bytes,syntaxKind⟩ := Prod.mk.inj (Option.some.inj recovered)
    exact ⟨bytes,syntaxKind,u,chosen,eq⟩

theorem plan_separated {snap} (built : ModuleApplications.planText snap = some plan) :
    planFile path source ≠ some plan := by
  intro file
  obtain ⟨s,selected,rfl⟩ := Option.map_eq_some_iff.mp file
  cases s with
  | legacy t =>
    have old := legacy_iff.mp selected
    exact ModuleApplications.plan_separated (source:=source) (path:=path) built
      (by simp [Applications.planText,old,Selection.text])
  | relative t =>
    obtain ⟨m,_,same⟩ := Option.map_eq_some_iff.mp built
    have eq : m.tape = t.tape :=
      Option.some.inj (m.decoded.symm.trans (same ▸ t.decoded))
    have impossible := module_separated m
    rw [eq,relative_source] at impossible
    contradiction
  | ground t =>
    obtain ⟨m,_,same⟩ := Option.map_eq_some_iff.mp built
    have eq : m.tape = t.tape :=
      Option.some.inj (m.decoded.symm.trans (same ▸ t.decoded))
    obtain ⟨_,shape⟩ := m.bound
    have impossible : Ground.SourceFrame.recover m.tape.slots = none := by
      apply Ground.SourceFrame.foreign (t:=1) _ (by decide)
      simp [shape,List.getLast?_append]
    rw [eq,ground_source] at impossible
    contradiction

#print axioms ground_source
#print axioms ground_separated
#print axioms ground_identified
#print axioms relative_source
#print axioms identified
#print axioms plan_separated

-- Every full or compact link points to the same checked assignment
-- as the plan-only reader. A graph adds a further constraint.
theorem checked {s : Selection path source} (chosen : select path source = some s) :
    linkFile path source plan record = true ↔
      plan = s.text ∧ ∃ words, Boundary.record s.tape record = some words ∧
        Record.check s.tape words = true := by
  cases s with
  | legacy t =>
    have old := legacy_iff.mp chosen
    rw [(preserved old).2.2]
    simp [Applications.linkFile,Applications.linkText,Applications.Target.checkLink,
      old,Selection.text,Selection.tape,guard,Option.bind_eq_some_iff]
  | relative t | ground t =>
    rw [linkFile,chosen]
    exact t.link_iff

theorem linked (ok : linkFile path source plan record (some dag) = true) :
    linkFile path source plan record = true := by
  cases chosen : select path source with
  | none => simp [linkFile,chosen] at ok
  | some s =>
    cases s with
    | legacy t =>
      have keep := (preserved (legacy_iff.mp chosen)).2.2
      rw [keep] at ok ⊢
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hit⟩ := Applications.graph_readback ok
      exact hit
    | relative t | ground t =>
      rw [linkFile,chosen] at ok ⊢
      exact t.linked ok

theorem produced {full : String} (ok : valuesFile dag path source = some full) :
    ∃ text, planFile path source = some text ∧
      linkFile path source text full (some dag) = true ∧
      linkFile path source text full = true := by
  obtain ⟨s,chosen,recorded⟩ := Option.bind_eq_some_iff.mp ok
  suffices linkFile path source s.text full (some dag) = true from
    ⟨s.text,by simp [planFile,chosen],this,linked this⟩
  cases s with
  | legacy t =>
    have old := legacy_iff.mp chosen
    have read : Applications.valuesText dag source path = some full := by
      rw [Applications.valuesText,old]
      exact recorded
    obtain ⟨u,_,same,parsed,iff⟩ := Applications.graph_record read
    cases Option.some.inj (same.symm.trans old)
    rw [(preserved old).2.2]
    exact (iff full).mpr parsed
  | relative t | ground t =>
    rw [linkFile,chosen]
    exact t.graph_record recorded

#print axioms checked
#print axioms linked
#print axioms produced
end No.LFRelativeRoute
