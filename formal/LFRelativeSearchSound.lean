import LFRelativeSearch
import LFRelativeSolveSound
import LFProducerBridgeSound
import CoreCallerSound
import IndexedCallerSound
import LFRelativeRouteSound

/- Every search answer is a checked opening of the existing public
   plan. Only a completed negative search rules out an assignment. -/
namespace No.LFRelativeSearch
set_option autoImplicit false
open LFRelativeRoute (select)

variable {path source : String} {t : Target source path}

theorem legacy {a : Applications.Target source path}
    (old : Applications.target source path = some a) (off : available (.legacy a) = none) :
    lookup path source = .error .legacy ∧ solve path source = .error .legacy := by
  have no : lookup path source = .error .legacy := by
    simp [lookup,LFRelativeRoute.legacy_iff.mpr old,off]
  refine ⟨no,?_⟩
  unfold solve
  split <;> simp_all

-- Report only the search belonging to the selected public target.
theorem failure_iff {message : Failure} (legacy : message ≠ .legacy)
    (supported : message ≠ .unsupported) :
    solve path source = .error message ↔
    ∃ t : Target source path, select path source = some t.selection ∧
      t.solve = .error message := by
  simp only [← lookup_iff]
  unfold solve
  split
  · rename_i why fail
    have diff : why ≠ message := by
      unfold lookup at fail
      split at fail
      · cases fail; exact Ne.symm supported
      · next a _ =>
        cases hit : available a <;> rw [hit] at fail <;> cases fail
        exact Ne.symm legacy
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
  | .bridge old p _ => fun term => LFProducer.Solution old p term ∨
    ∃ ws, LFProducer.recover old p ws = none ∧ LFProducer.IndexedCaller.Origin old ws term
  | .indexed old _ _ => fun term => ∃ ws, LFProducer.IndexedCaller.Origin old ws term
  | .ordinary old _ _ => fun term => ∃ ws, LFProducer.CoreCaller.Origin old ws term

private theorem mapped {x : Except LFRelative.SolveFailure (List Nat)}
    {f : LFRelative.SolveFailure → Failure} {ws : List Nat}
    (ok : x.mapError f = .ok ws) : x = .ok ws := by
  cases x <;> cases ok
  rfl

theorem bridge_ok {old : Applications.Target source path} {p : LFRelative.Preflight source path}
    {ready ws} :
    (Target.bridge old p ready).solve = .ok ws ↔ LFProducer.solve old p = some ws := by
  rw [Target.solve]
  cases h : LFProducer.solve old p with
  | none => split <;> simp
  | some ws => simp [LFProducer.solved_eligible h]

-- The proposed evidence must be the one recovered from the original
-- assignment, including every annotation omitted by the printed term.
theorem ordinary_ok {old : Applications.Target source path} {off ok ws}
    (hit : (Target.ordinary old off ok).solve = .ok ws) :
    ∃ e, LFProducer.CoreCaller.propose old = some e ∧
      LFProducer.CoreCaller.project old e = some ws := by
  rw [Target.solve] at hit
  cases h : LFProducer.CoreCaller.solve old <;> rw [h] at hit <;> cases hit
  exact Option.bind_eq_some_iff.mp h

#print axioms ordinary_ok

theorem Solution.checked (s : Solution path source) : Record.check s.t.tape s.words = true := by
  obtain ⟨t,_,_,hit⟩ := s
  cases t with
  | indexed _ _ _ => cases hit
  | relative t | ground t =>
    rw [Target.solve] at hit
    exact t.solved (mapped hit)
  | bridge old p _ => exact (LFProducer.solve_ok (bridge_ok.mp hit)).1
  | ordinary old off ok =>
    obtain ⟨_,_,projected⟩ := ordinary_ok hit
    exact (LFProducer.CoreCaller.project_ok projected).1

-- Legacy validity alone does not promise that a raw LF term can be
-- recovered. The producer checks the round trip before returning words.
theorem Solution.decodedTerm (s : Solution path source) :
    ∃ e, s.t.read s.words = some e ∧ s.t.Solution e := by
  have checked := s.checked
  obtain ⟨t,_,_,hit⟩ := s
  cases t with
  | indexed _ _ _ => cases hit
  | relative t | ground t => exact t.extract checked
  | bridge old p _ =>
    obtain ⟨e,seen⟩ := Option.isSome_iff_exists.mp (LFProducer.solve_ok (bridge_ok.mp hit)).2
    exact ⟨e,by simp [Target.read,seen],.inl (LFProducer.recovered checked seen)⟩
  | ordinary old off ok =>
    obtain ⟨e,_,projected⟩ := ordinary_ok hit
    obtain ⟨term,read,exactTerm⟩ := LFProducer.CoreCaller.project_exact projected
    exact ⟨term,read,_,e,exactTerm,projected⟩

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
  exact (LFRelativeRoute.checked s.selected).mpr ⟨rfl,_,s.record,s.checked⟩

-- A missed proposal on an eligible file leaves caller existence open.
-- The record reader still uses only the assignment it was given.
theorem legacy_result {a : Applications.Target source path}
    {p : LFRelative.Preflight source path}
    (old : Applications.target source path = some a)
    (pre : LFRelative.preflight source path = some p) :
    (solve path source).map Solution.words =
      if LFProducer.eligible a p then (LFProducer.solve a p).elim (.error .proposal) .ok
      else .error .legacy := by
  have chosen : select path source = some (Target.bridge a p pre).selection :=
    LFRelativeRoute.legacy_iff.mpr old
  rw [solve_at chosen]
  unfold answer
  split
  · next why fail => rw [Target.solve] at fail; exact fail.symm
  · next ws hit => rw [Target.solve] at hit; exact hit.symm

#print axioms legacy_result

-- A missed legacy proposal leaves all other evidence open. Only the
-- ordinary or ground assignment solver can report a negative search.
theorem Target.refusal {message : Failure} (miss : t.solve = .error message) :
    (∃ u, t = .relative u ∧ ∃ why, u.solve = .error why ∧ message = .search why) ∨
    (∃ u, t = .ground u ∧
      ((u.solve = .error .absent ∧ message = .bounded (LFRelative.Ground.height u.ss)) ∨
       (u.solve = .error .exhausted ∧ message = .search .exhausted))) ∨
    message = .proposal ∨ message = .legacy := by
  cases t with
  | relative u =>
    rw [Target.solve] at miss
    cases h : u.solve <;> rw [h] at miss <;> cases miss
    exact .inl ⟨u,rfl,_,h,rfl⟩
  | ground u =>
    rw [Target.solve] at miss
    cases h : u.solve with
    | ok _ => rw [h] at miss; cases miss
    | error why =>
      rw [h] at miss
      refine .inr (.inl ⟨u,rfl,?_⟩)
      cases why <;> cases miss
      · exact .inl ⟨h,rfl⟩
      · exact .inr ⟨h,rfl⟩
  | indexed _ _ _ =>
    cases miss
    exact .inr (.inr (.inr rfl))
  | ordinary old _ _ =>
    rw [Target.solve] at miss
    cases h : LFProducer.CoreCaller.solve old <;> rw [h] at miss <;> cases miss
    exact .inr (.inr (.inl rfl))
  | bridge old p _ =>
    rw [Target.solve] at miss
    split at miss
    · cases h : LFProducer.solve old p <;> rw [h] at miss <;> cases miss
      exact .inr (.inr (.inl rfl))
    · cases miss
      exact .inr (.inr (.inr rfl))

theorem absent (no : solve path source = .error (.search .absent)) :
    ∃ t : LFRelative.Target source path, select path source = some (.relative t) ∧
      (¬ ∃ ws, Record.check t.tape ws = true) ∧ ∀ dag, t.record dag = none := by
  obtain ⟨u,chosen,miss⟩ := (failure_iff (by simp) (by simp)).mp no
  rcases Target.refusal miss with ⟨t,rfl,_,out,same⟩|⟨_,_,⟨_,eq⟩|⟨_,eq⟩⟩|eq|eq <;> try cases eq
  cases same
  exact ⟨t,chosen,t.absent out,t.no_graph out⟩

theorem bounded {height : Nat} (no : solve path source = .error (.bounded height)) :
    ∃ t : LFRelative.Ground.Target source path, select path source = some (.ground t) ∧
      ¬ t.closed ∧ LFRelative.Ground.height t.ss = height ∧
      (¬ ∃ ws, Record.check t.tape ws = true) ∧ ∀ dag, t.record dag = none := by
  obtain ⟨u,chosen,miss⟩ := (failure_iff (by simp) (by simp)).mp no
  rcases Target.refusal miss with ⟨_,_,_,_,eq⟩|⟨t,rfl,⟨out,same⟩|⟨_,eq⟩⟩|eq|eq <;> try cases eq
  cases same
  refine ⟨t,chosen,?_,rfl,t.absent out,t.no_graph out⟩
  intro closed
  obtain ⟨_,ok⟩ := t.solved_some closed
  rw [ok] at out
  cases out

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
  · rintro ⟨t,selected,miss⟩
    rcases Target.refusal miss with ⟨u,rfl,_,out,same⟩|⟨u,rfl,⟨_,eq⟩|⟨out,_⟩⟩|eq|eq <;> try cases eq
    · cases same
      exact .inl ⟨u,selected,u.exhausted_iff.mp out⟩
    · exact .inr ⟨u,selected,u.exhausted_iff.mp out⟩
  · rintro (⟨t,selected,out⟩ | ⟨t,selected,out⟩)
    · exact ⟨.relative t,selected,by rw [Target.solve,t.exhausted_iff.mpr out]; rfl⟩
    · exact ⟨.ground t,selected,by rw [Target.solve,t.exhausted_iff.mpr out]; rfl⟩

#print axioms Target.refusal
#print axioms bounded
#print axioms exhausted_iff
#print axioms Solution.decodedTerm
#print axioms bridge_ok
#print axioms legacy
#print axioms failure_iff
#print axioms Solution.chosen
#print axioms Solution.checked
#print axioms Solution.parsed
#print axioms Solution.record
#print axioms Solution.linked
#print axioms absent
end No.LFRelativeSearch
