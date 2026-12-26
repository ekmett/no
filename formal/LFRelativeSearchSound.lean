import LFRelativeSearch
import LFRelativeSolveSound

/- Every search answer is a checked opening of the existing public
   plan. Only a completed negative search rules out an assignment. -/
namespace No.LFRelativeSearch
set_option autoImplicit false
open LFRelative (Target SolveFailure)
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
    ∃ t : Target source path, select path source = some (.relative t) ∧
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
  have known := lookup_iff.mpr selected
  unfold solve
  split
  · simp_all
  rename_i other hit
  cases Except.ok.inj (hit.symm.trans known)
  unfold answer
  split
  · simp_all
  rename_i ws found
  cases Except.ok.inj (found.symm.trans solved)
  rfl

theorem Solution.checked (s : Solution path source) : Record.check s.t.tape s.words = true :=
  s.t.solved s.solved

theorem Solution.parsed (s : Solution path source) :
    GoldWriterInput.parse s.t.text.toUTF8 (GoldValues.encode s.words) = .ok (s.t.text,s.words) :=
  (s.t.printed s.solved).2

theorem Solution.record (s : Solution path source) : Boundary.record s.t.tape s.text = some s.words :=
  (s.t.printed s.solved).1

theorem Solution.linked (s : Solution path source) :
    LFRelativeRoute.linkFile path source s.t.text s.text = true := by
  rw [LFRelativeRoute.linkFile,s.selected]
  exact s.t.solved_link s.solved

theorem absent (no : solve path source = .error (.search .absent)) :
    ∃ t : Target source path, select path source = some (.relative t) ∧
      (¬ ∃ ws, Record.check t.tape ws = true) ∧ ∀ dag, t.record dag = none := by
  obtain ⟨u,chosen,miss⟩ := failure_iff.mp no
  exact ⟨u,chosen,u.absent miss,u.no_graph miss⟩

#print axioms legacy
#print axioms failure_iff
#print axioms Solution.chosen
#print axioms Solution.checked
#print axioms Solution.parsed
#print axioms Solution.record
#print axioms Solution.linked
#print axioms absent
end No.LFRelativeSearch
