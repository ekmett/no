import MixedAssignmentSound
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
  rw [solve_at built,solveAt,RefinedSourceSolve.solve,Option.attach_eq_some _ ⟨t,built⟩]
  have absent : ClassAssignment.words t = none := by simp [ClassAssignment.words,front]
  simp only
  rw [Option.attach_eq_none_iff.mpr absent]
  simp only
  split <;> simp_all

theorem preserved (s : RefinedSourceSolve.Solution snap) :
    solve snap = .ok (ofRefined s) := by
  rw [refined s.compiled s.front,s.chosen]
  rfl

theorem assigned (built : target snap = some t) {ws} (hit : ClassAssignment.words t = some ws) :
    solve snap = .ok ⟨t,built,ws,.inl hit⟩ := by
  rw [solve_at built,solveAt]
  rw [Option.attach_eq_some _ ⟨ws,hit⟩]

theorem dispatch (built : target snap = some t)
    (ok : (∃ c, t.front = .classes c) ∨ (∃ g, t.front = .grouped g)) :
    ∃ s, solve snap = .ok s ∧ ClassAssignment.words t = some s.words := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ((ClassAssignment.supported t).mpr ok)
  exact ⟨_,assigned built hit,hit⟩

theorem mixed (built : target snap = some t) {m} (front : t.front = .mixed m) :
    solve snap = match (MixedAssignment.solve m).attach with
      | none => .error .unreachable
      | some ⟨ws,ok⟩ => .ok ⟨t,built,ws,.inr (.inr ⟨m,front,ok⟩)⟩ := by
  rw [solve_at built,solveAt]
  have absent : ClassAssignment.words t = none := by simp [ClassAssignment.words,front]
  rw [Option.attach_eq_none_iff.mpr absent]
  simp only
  split
  · rename_i k hk
    cases ModuleApplications.Front.mixed.inj (front.symm.trans hk)
    cases (MixedAssignment.solve m).attach <;> rfl
  · rename_i no
    exact (no _ front).elim

theorem selected (built : target snap = some t) {m} (front : t.front = .mixed m)
    {ws} (hit : MixedAssignment.solve m = some ws) :
    solve snap = .ok ⟨t,built,ws,.inr (.inr ⟨m,front,hit⟩)⟩ := by
  rw [mixed built front,Option.attach_eq_some _ ⟨ws,hit⟩]

theorem mixed_none (built : target snap = some t) {m} (front : t.front = .mixed m) :
    solve snap = .error .unreachable ↔ ¬∃ ws, Record.check t.tape ws = true := by
  rw [mixed built front,MixedAssignment.record_iff front,← MixedAssignment.none_iff front]
  cases step : (MixedAssignment.solve m).attach with
  | none => exact iff_of_true rfl (Option.attach_eq_none_iff.mp step)
  | some pair => simp [pair.property]

theorem Solution.chosen (s : Solution snap) : solve snap = .ok s := by
  obtain ⟨t,built,ws,origin⟩ := s
  rcases origin with hit | ⟨r,front,ok⟩ | ⟨m,front,ok⟩
  · exact assigned built hit
  · exact preserved ⟨t,built,r,front,ws,ok⟩
  · exact selected built front ok

theorem Solution.checked (s : Solution snap) : Record.check s.t.tape s.words = true := by
  rcases s.origin with hit | ⟨r,front,ok⟩ | ⟨m,front,ok⟩
  · exact ClassAssignment.checked hit
  · exact RefinedSourceSolve.Solution.checked ⟨s.t,s.compiled,r,front,s.words,ok⟩
  · obtain ⟨_,exactly,_⟩ := MixedAssignment.solved front ok
    exact exactly.checked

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
  simp [ModuleApplications.linkText,ModuleApplications.Target.link,s.compiled,guard,s.record,s.checked]

-- A supplied graph must still project to precisely these words.
theorem Solution.graph_iff (s : Solution snap) (dag : String) :
    ModuleApplications.linkText snap s.t.text s.text (some dag) = true ↔
      ∃ g, s.t.readGraph dag = some g ∧
        ∃ o, s.t.program.openGraph g = some o ∧ s.words = o.words := by
  rw [ModuleApplications.graph_iff]
  simp [s.compiled,s.record]

-- The minimum-size selection in the plan recovers these particular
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

theorem Solution.mixed (s : Solution snap) {m} (front : s.t.front = .mixed m) :
    ∃ js, MixedAssignment.Exact s.t m js (js.length == 1) s.words ∧
      ∀ ys, m.inventory.Reaches ys → js.length ≤ ys.length := by
  rcases s.origin with hit | ⟨r,other,_⟩ | ⟨v,other,ok⟩
  · simp [ClassAssignment.words,front] at hit
  · rw [front] at other; contradiction
  · cases ModuleApplications.Front.mixed.inj (front.symm.trans other)
    exact MixedAssignment.solved front ok

-- On every earlier source, retain the original failure status.
theorem prior_unreachable (no : ∀ t, target snap = some t → ∀ m, t.front ≠ .mixed m) :
    solve snap = .error .unreachable ↔
    RefinedSourceSolve.solve snap = .error .unreachable := by
  constructor
  · unfold solve
    cases (target snap).attach with
    | none => simp
    | some pair =>
      obtain ⟨t,built⟩ := pair
      rw [RefinedSourceSolve.solve,Option.attach_eq_some _ ⟨t,built⟩]
      simp only [solveAt]
      cases (ClassAssignment.words t).attach with
      | some => simp
      | none =>
        simp only
        split
        · rename_i m eq
          exact (no _ built _ eq).elim
        · cases RefinedSourceSolve.solveAt t built <;> simp [Except.map]
  · intro failed
    obtain ⟨t,built,r,front,_⟩ := RefinedSourceSolve.unreachable failed
    rw [refined built front,failed]
    rfl

theorem unreachable_iff :
    solve snap = .error .unreachable ↔ RefinedSourceSolve.solve snap = .error .unreachable ∨
      ∃ t : Target snap, target snap = some t ∧ (∃ m, t.front = .mixed m) ∧
        ¬∃ ws, Record.check t.tape ws = true := by
  constructor
  · intro failed
    by_cases yes : ∃ t : Target snap, target snap = some t ∧ ∃ m, t.front = .mixed m
    · obtain ⟨t,built,m,front⟩ := yes
      exact .inr ⟨t,built,⟨_,front⟩,(mixed_none built front).mp failed⟩
    · exact .inl ((prior_unreachable fun t built m f => yes ⟨t,built,m,f⟩).mp failed)
  · rintro (failed | ⟨t,built,⟨m,front⟩,no⟩)
    · obtain ⟨t,built,r,front,_⟩ := RefinedSourceSolve.unreachable failed
      rw [refined built front,failed]
      rfl
    · exact (mixed_none built front).mpr no

#print axioms prior_unreachable
#print axioms unreachable_iff

#print axioms Solution.mixed
#print axioms mixed_none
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
