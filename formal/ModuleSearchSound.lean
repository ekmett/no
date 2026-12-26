import ModuleSearch
import ClassAssignmentSound
import RefinedSourceSolveSound

namespace No.ModuleSearch
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)
variable {snap : Snapshot} {t : Target snap}

-- The same refinement search, including its negative outcome.
theorem refined (built : target snap = some t) {r} (front : t.front = .refined r) :
    solve snap = (RefinedSourceSolve.solve snap).map ofRefined := by
  rw [solve,RefinedSourceSolve.solve,Option.attach_eq_some _ ⟨t,built⟩]
  have absent : ClassAssignment.words t = none := by simp [ClassAssignment.words,front]
  simp only
  rw [Option.attach_eq_none_iff.mpr absent]

theorem preserved (s : RefinedSourceSolve.Solution snap) :
    solve snap = .ok (ofRefined s) := by
  rw [refined s.compiled s.front,s.chosen]
  rfl

theorem assigned (built : target snap = some t) {ws} (hit : ClassAssignment.words t = some ws) :
    solve snap = .ok ⟨t,built,ws,.inl hit⟩ := by
  rw [solve,Option.attach_eq_some _ ⟨t,built⟩]
  simp only
  rw [Option.attach_eq_some _ ⟨ws,hit⟩]

theorem dispatch (built : target snap = some t)
    (ok : (∃ c, t.front = .classes c) ∨ (∃ g, t.front = .grouped g)) :
    ∃ s, solve snap = .ok s ∧ ClassAssignment.words t = some s.words := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ((ClassAssignment.supported t).mpr ok)
  exact ⟨_,assigned built hit,hit⟩

theorem Solution.chosen (s : Solution snap) : solve snap = .ok s := by
  obtain ⟨t,built,ws,origin⟩ := s
  rcases origin with hit | ⟨r,front,ok⟩
  · exact assigned built hit
  · exact preserved ⟨t,built,r,front,ws,ok⟩

theorem Solution.checked (s : Solution snap) : Record.check s.t.tape s.words = true := by
  rcases s.origin with hit | ⟨r,front,ok⟩
  · exact ClassAssignment.checked hit
  · exact RefinedSourceSolve.Solution.checked ⟨s.t,s.compiled,r,front,s.words,ok⟩

theorem Solution.established (s : Solution snap) : GoldModules.Holds snap (GoldModules.classify s.t) :=
  ((GoldModules.established_iff s.compiled).mpr ⟨s.words,s.checked⟩).claim s.compiled

theorem Solution.parsed (s : Solution snap) :
    GoldWriterInput.parse s.t.text.toUTF8 s.text.toUTF8 = .ok (s.t.text,s.words) :=
  GoldValues.accepted (GoldValues.plan_size s.t.decoded) (Utf8.roundtrip _) s.t.decoded s.checked

theorem Solution.record (s : Solution snap) :
    Boundary.record s.t.tape s.text = some s.words :=
  GoldValues.record s.t.decoded s.checked

theorem Solution.linked (s : Solution snap) :
    ModuleApplications.linkText snap s.t.text s.text = true := by
  simp [ModuleApplications.linkText,s.compiled,guard,s.record,s.checked]

-- A supplied graph must still project to precisely these words.
theorem Solution.graph_iff (s : Solution snap) (dag : String) :
    ModuleApplications.linkText snap s.t.text s.text (some dag) = true ↔
      ∃ g, s.t.readGraph dag = some g ∧
        ∃ o, s.t.program.openGraph g = some o ∧ s.words = o.words := by
  rw [ModuleApplications.graph_iff]
  simp [s.compiled,s.record]

-- The first ordinal of the selected plan recovers these particular
-- caller terms, even though the public claim quantifies over callers.
theorem Solution.unary (s : Solution snap) {c} (front : s.t.front = .classes c) :
    ClassAssignment.Exact s.t c.program
      (fun e => GoldModules.ClassEvidence c.assembly c.certificate e c.contextual) s.words := by
  obtain ⟨ws,hit,exactly⟩ := ClassAssignment.unary front
  have eq := Except.ok.inj (s.chosen.symm.trans (assigned s.compiled hit))
  rw [congrArg Solution.words eq]
  exact exactly

theorem Solution.grouped (s : Solution snap) {g} (front : s.t.front = .grouped g) :
    ClassAssignment.Exact s.t g.program
      (ModuleGroupedEvidence.Evidence g.assembly g.certificate) s.words := by
  obtain ⟨ws,hit,exactly⟩ := ClassAssignment.grouped front
  have eq := Except.ok.inj (s.chosen.symm.trans (assigned s.compiled hit))
  rw [congrArg Solution.words eq]
  exact exactly

#print axioms Solution.unary
#print axioms Solution.grouped

-- The only definitive search failure is the original observation test.
theorem unreachable_iff :
    solve snap = .error .unreachable ↔
    RefinedSourceSolve.solve snap = .error .unreachable := by
  constructor
  · unfold solve RefinedSourceSolve.solve
    cases (target snap).attach with
    | none => simp
    | some pair =>
      obtain ⟨t,built⟩ := pair
      simp only
      cases (ClassAssignment.words t).attach with
      | none => cases RefinedSourceSolve.solveAt t built <;> simp [Except.map]
      | some => simp
  · intro failed
    obtain ⟨t,built,r,front,_⟩ := RefinedSourceSolve.unreachable failed
    rw [refined built front,failed]
    rfl

#print axioms unreachable_iff
#print axioms Solution.record
#print axioms Solution.linked
#print axioms Solution.graph_iff
#print axioms refined
#print axioms preserved
#print axioms assigned
#print axioms dispatch
#print axioms Solution.chosen
#print axioms Solution.checked
#print axioms Solution.established
#print axioms Solution.parsed
end No.ModuleSearch
