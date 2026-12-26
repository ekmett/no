import LFRelativeSearch
import LFRelativeSolveSound
import LFGroundLinkSound

/- Every search answer is a checked opening of the existing public
   plan. Only a completed negative search rules out an assignment. -/
namespace No.LFRelativeSearch
set_option autoImplicit false
open LFRelative (SolveFailure)
open LFRelativeRoute (select)

variable {path source : String} {t : Target source path}

theorem legacy {a : Applications.Target source path}
    (old : Applications.target source path = some a) :
    lookup path source = .error .legacy ∧ solve path source = .error .legacy := by
  have no : lookup path source = .error .legacy := by
    rw [lookup,LFRelativeRoute.legacy_iff.mpr old]
  refine ⟨no,?_⟩
  unfold solve
  split <;> simp_all

theorem failure_iff {reason : SolveFailure} :
    solve path source = .error (.search reason) ↔
    ∃ t : Target source path, select path source = some t.selection ∧
      t.solve = .error reason := by
  simp only [← lookup_iff]
  unfold solve
  split
  · rename_i why fail
    have notSearch : why ≠ .search reason := by
      unfold lookup at fail
      split at fail <;> cases fail <;> simp
    simp [fail,notSearch]
  · rename_i target selected
    unfold answer
    split <;> simp_all

theorem Solution.chosen (s : Solution path source) : solve path source = .ok s := by
  obtain ⟨t,selected,words,solved⟩ := s
  rw [solve_at selected]
  unfold answer
  split
  · simp_all
  rename_i ws found
  cases Except.ok.inj (found.symm.trans solved)
  rfl

-- Keep the solution evidence belonging to the actual source route.
def Target.Solution : Target source path → Explicit.Raw → Prop
  | .relative t => LFRelative.Solution t
  | .ground t => LFRelative.Ground.Solution t

theorem Target.extract (t : Target source path) {ws : List Nat}
    (checked : Record.check t.tape ws = true) : ∃ e, t.read ws = some e ∧ t.Solution e := by
  cases t with
  | relative t | ground t => exact t.extract checked

theorem Solution.checked (s : Solution path source) : Record.check s.t.tape s.words = true := by
  obtain ⟨t,_,_,hit⟩ := s
  cases t with
  | relative t | ground t => exact t.solved hit

private theorem printed (s : Solution path source) :
    Boundary.record s.t.tape s.text = some s.words ∧
    GoldWriterInput.parse s.t.text.toUTF8 (GoldValues.encode s.words) = .ok (s.t.text,s.words) :=
  GoldValues.printed s.t.decoded s.checked

theorem Solution.parsed (s : Solution path source) :
    GoldWriterInput.parse s.t.text.toUTF8 (GoldValues.encode s.words) = .ok (s.t.text,s.words) :=
  (printed s).2

theorem Solution.record (s : Solution path source) : Boundary.record s.t.tape s.text = some s.words :=
  (printed s).1

theorem Solution.linked (s : Solution path source) :
    LFRelativeRoute.linkFile path source s.t.text s.text = true := by
  rw [LFRelativeRoute.linkFile,s.selected]
  obtain ⟨t,_,_,hit⟩ := s
  cases t with
  | relative t | ground t => exact t.solved_link hit

-- Only the ordinary branch can report a completed negative search.
theorem absent (no : solve path source = .error (.search .absent)) :
    ∃ t : LFRelative.Target source path, select path source = some (.relative t) ∧
      (¬ ∃ ws, Record.check t.tape ws = true) ∧ ∀ dag, t.record dag = none := by
  obtain ⟨u,chosen,miss⟩ := failure_iff.mp no
  cases u with
  | relative t => exact ⟨t,chosen,t.absent miss,t.no_graph miss⟩
  | ground t =>
    obtain ⟨_,ok⟩ := t.solved_some
    change t.solve = .error .absent at miss
    rw [ok] at miss
    cases miss

#print axioms Target.extract
#print axioms legacy
#print axioms failure_iff
#print axioms Solution.chosen
#print axioms Solution.checked
#print axioms Solution.parsed
#print axioms Solution.record
#print axioms Solution.linked
#print axioms absent
end No.LFRelativeSearch
