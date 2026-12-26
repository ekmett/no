import LFRelativeSearch
import LFRelativeSolveSound
import LFGroundLinkSound

/- Every search answer is a checked opening of the existing public
   plan. Only a completed negative search rules out an assignment. -/
namespace No.LFRelativeSearch
set_option autoImplicit false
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

-- Report only the search belonging to the selected public target.
theorem failure_iff {message : Failure} (legacy : message ≠ .legacy)
    (supported : message ≠ .unsupported) :
    solve path source = .error message ↔
    ∃ t : Target source path, select path source = some t.selection ∧
      ∃ why, t.solve = .error why ∧ t.failure why = message := by
  simp only [← lookup_iff]
  unfold solve
  split
  · rename_i why fail
    have diff : why ≠ message := by
      unfold lookup at fail
      split at fail <;> cases fail <;> exact Ne.symm (by assumption)
    simp [fail,diff]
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

-- These exclusions are restricted to the selected application tape.
-- A taller LF proof may still verify against the same source.
theorem Target.absent (t : Target source path) (miss : t.solve = .error .absent) :
    (¬ ∃ ws, Record.check t.tape ws = true) ∧ ∀ dag, t.record dag = none := by
  cases t with
  | relative t | ground t => exact ⟨t.absent miss,t.no_graph miss⟩

theorem absent (no : solve path source = .error (.search .absent)) :
    ∃ t : LFRelative.Target source path, select path source = some (.relative t) ∧
      (¬ ∃ ws, Record.check t.tape ws = true) ∧ ∀ dag, t.record dag = none := by
  obtain ⟨u,chosen,why,miss,msg⟩ := (failure_iff (by simp) (by simp)).mp no
  cases u <;> cases why <;> simp [Target.failure] at msg
  rename_i t
  exact ⟨t,chosen,t.absent miss,t.no_graph miss⟩

theorem bounded {height : Nat} (no : solve path source = .error (.bounded height)) :
    ∃ t : LFRelative.Ground.Target source path, select path source = some (.ground t) ∧
      ¬ t.closed ∧ LFRelative.Ground.height t.ss = height ∧
      (¬ ∃ ws, Record.check t.tape ws = true) ∧ ∀ dag, t.record dag = none := by
  obtain ⟨u,chosen,why,miss,msg⟩ := (failure_iff (by simp) (by simp)).mp no
  cases u <;> cases why <;> simp [Target.failure] at msg
  rename_i t
  change t.solve = .error .absent at miss
  refine ⟨t,chosen,?_,msg,t.absent miss,t.no_graph miss⟩
  intro closed
  obtain ⟨_,ok⟩ := t.solved_some closed
  rw [ok] at miss
  cases miss

-- Exhaustion identifies the actual search that ran. A closed tree
-- needs no linear search, and a bad encoding cannot cause this verdict.
theorem exhausted_iff :
    solve path source = .error (.search .exhausted) ↔
      (∃ t, select path source = some (.relative t) ∧
        LFRelative.ExactCover.Dispatch.solve t.s.linear (LFRelative.layout t.bs)
          LFRelative.allowance = .exhausted) ∨
      (∃ t, select path source = some (.ground t) ∧ ¬ t.closed ∧
        t.choose LFRelative.allowance = .exhausted) := by
  rw [failure_iff (by simp) (by simp)]
  constructor
  · rintro ⟨t,selected,why,out,msg⟩
    cases t with
    | relative t =>
      cases why <;> simp [Target.failure] at msg
      exact .inl ⟨t,selected,t.exhausted_iff.mp out⟩
    | ground t =>
      cases why <;> simp [Target.failure] at msg
      exact .inr ⟨t,selected,t.exhausted_iff.mp out⟩
  · rintro (⟨t,selected,out⟩ | ⟨t,selected,out⟩)
    · exact ⟨.relative t,selected,.exhausted,t.exhausted_iff.mpr out,rfl⟩
    · exact ⟨.ground t,selected,.exhausted,t.exhausted_iff.mpr out,rfl⟩

#print axioms Target.absent
#print axioms bounded
#print axioms exhausted_iff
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
