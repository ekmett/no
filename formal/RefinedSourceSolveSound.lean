import RefinedSourceSolve
import RefinedAssignment
import GoldValuesRecord

/- A source-only answer is an assignment for the compiler's own public
   plan. A negative search result concerns exactly its permitted paths. -/
namespace No.RefinedSourceSolve
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram target)
open RefinedCorrect (Reachable)

variable {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}

theorem unsupported_iff :
    solve snap = .error .unsupported ↔
      ¬ ∃ t : Target snap, target snap = some t ∧ ∃ r, t.front = .refined r := by
  unfold solve solveAt
  cases hit : (target snap).attach with
  | none =>
    simp [Option.attach_eq_none_iff.mp hit]
  | some val =>
    obtain ⟨t,built⟩ := val
    simp only [built,Option.some.injEq,exists_eq_left']
    split
    · rename_i r hr
      cases (RefinedAssignment.solve r).attach <;> simp [hr]
    · rename_i absent
      exact iff_of_true rfl (fun ⟨_,hr⟩ => absent _ hr)

theorem unreachable_iff (built : target snap = some t) (front : t.front = .refined r) :
    solve snap = .error .unreachable ↔ ¬ Reachable r := by
  rw [← RefinedAssignment.none_iff front,solve,Option.attach_eq_some _ ⟨t,built⟩]
  simp only [solveAt]
  split
  · rename_i s h
    cases ModuleApplications.Front.refined.inj (front.symm.trans h)
    cases found : (RefinedAssignment.solve r).attach with
    | none => exact iff_of_true rfl (Option.attach_eq_none_iff.mp found)
    | some d => simp [d.property]
  · rename_i absent
    exact (absent r front).elim

theorem Solution.chosen (s : Solution snap) : solve snap = .ok s := by
  obtain ⟨t,built,r,front,words,solved⟩ := s
  rw [solve,Option.attach_eq_some _ ⟨t,built⟩]
  simp only [solveAt]
  split
  · rename_i other h
    cases ModuleApplications.Front.refined.inj (front.symm.trans h)
    rw [Option.attach_eq_some _ ⟨words,solved⟩]
  · rename_i absent
    exact (absent r front).elim

theorem Solution.exact (s : Solution snap) :
    ∃ js, (ModuleClassSearch.search s.r.inventory).word = some js ∧
      RefinedAssignment.Exact s.t s.r js (js.length == 1) s.words :=
  RefinedAssignment.solved s.front s.solved

-- Compare against all permitted words on the original observations,
-- including competitors longer than the compiled horizon.
theorem Solution.shortest (s : Solution snap) :
    ∃ js, js ≠ [] ∧ RefinedAssignment.Exact s.t s.r js (js.length == 1) s.words ∧
      (∀ p ∈ s.r.request.samples.pairs, PathTape.Path s.r.inventory.edges p.1 js p.2) ∧
      ∀ ys, (∀ p ∈ s.r.request.samples.pairs, PathTape.Path s.r.inventory.edges p.1 ys p.2) →
        ys ≠ [] → js.length ≤ ys.length := by
  obtain ⟨js,hit,ok⟩ := s.exact
  obtain ⟨via,ne,_⟩ := ModuleClassSearch.sound hit
  rw [← s.r.endpoints.2.2]
  refine ⟨js,ne,ok,via,fun ys via ne => ?_⟩
  exact ModuleClassSearch.optimal hit via ne

theorem Solution.checked (s : Solution snap) : Record.check s.t.tape s.words = true := by
  obtain ⟨_,_,ok⟩ := s.exact
  exact ok.checked

theorem Solution.parsed (s : Solution snap) :
    GoldWriterInput.parse s.t.text.toUTF8 s.text.toUTF8 = .ok (s.t.text,s.words) := by
  obtain ⟨_,_,ok⟩ := s.exact
  exact ok.parsed

theorem Solution.established (s : Solution snap) : GoldModules.Holds snap .refined := by
  obtain ⟨_,_,ok⟩ := s.exact
  exact (RefinedCorrect.holds_iff s.front).mpr ⟨_,_,ok.solution⟩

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

#print axioms Solution.record
#print axioms Solution.linked
#print axioms Solution.graph_iff

-- A reported failure after admission rules out permitted paths even
-- beyond the plan horizon. Other LF proof forms remain out of scope.
theorem unreachable (failed : solve snap = .error .unreachable) :
    ∃ t : Target snap, target snap = some t ∧
      ∃ r, t.front = .refined r ∧ ¬ Reachable r ∧
        ∀ words, Record.check t.tape words = false := by
  have admitted := Classical.byContradiction (fun absent => by
    have bad := (unsupported_iff (snap:=snap)).mpr absent
    rw [failed] at bad
    cases bad)
  obtain ⟨t,built,r,front⟩ := admitted
  have no := (unreachable_iff built front).mp failed
  exact ⟨t,built,r,front,no,fun words => Bool.eq_false_iff.mpr fun ok =>
    no ((ModuleClassPath.snapshot_iff front).mp ⟨words,ok⟩)⟩

theorem solved_iff (built : target snap = some t) (front : t.front = .refined r) :
    (∃ s, solve snap = .ok s) ↔ Reachable r := by
  constructor
  · rintro ⟨s,_⟩
    cases Option.some.inj (s.compiled.symm.trans built)
    exact (ModuleClassPath.snapshot_iff front).mp ⟨_,s.checked⟩
  · intro yes
    cases hit : solve snap with
    | ok s => exact ⟨s,rfl⟩
    | error reason =>
      cases reason with
      | unsupported => exact (unsupported_iff.mp hit ⟨t,built,r,front⟩).elim
      | unreachable => exact ((unreachable_iff built front).mp hit yes).elim

#print axioms unreachable
#print axioms solved_iff
#print axioms unsupported_iff
#print axioms unreachable_iff
#print axioms Solution.chosen
#print axioms Solution.exact
#print axioms Solution.shortest
#print axioms Solution.checked
#print axioms Solution.parsed
#print axioms Solution.established
end No.RefinedSourceSolve
