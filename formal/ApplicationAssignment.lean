import GoldValuesRecord
import Applications
import PlanTreeAssignment

/- The ordinary mixed compiler can only emit an inhabited plan.
   This is a constructive statement about normalized Index evidence
   relative to the declarations. It makes no claim of graph recovery. -/
namespace No.Applications
set_option autoImplicit false
open Record

variable {source path : String} {h : EventText.Header}

theorem Target.first_checked (t : Target source path) {ws}
    (hit : t.first () = some ws) : Record.check t.program.tape ws = true ∧
    ∃ xs, prepare t.program.tape ws = some xs ∧ t.program.Valid (values xs) := by
  have made := t.origin
  cases eq : t.program with
  | core =>
    rw [eq, Starts] at made
    rw [made] at hit
    contradiction
  | mixed p =>
    rw [eq, Starts] at made
    obtain ⟨checked,xs,ready,_⟩ := made.replayed source hit
    exact ⟨checked,xs,ready,(Program.mixed (source:=source) p).sound ready checked⟩

theorem Target.first_ok (t : Target source path) {p : PlanTree.Program t.header}
    (mixed : t.program = .mixed p) :
    ∃ ws xs, t.first () = some ws ∧ Record.check t.program.tape ws = true ∧
      prepare t.program.tape ws = some xs ∧
      Index.verify (p.declarations.map Index.normal) (Index.normal p.target)
        (p.evidence (values xs)) = true ∧
      p.tree.inputs (p.evidence (values xs)) = some ws := by
  have made := t.origin
  rw [mixed, Starts] at made
  obtain ⟨ws,chosen,_⟩ := made.checked source
  obtain ⟨checked,xs,ready,typed,back⟩ := made.replayed source chosen
  rw [mixed]
  exact ⟨ws,xs,chosen,checked,ready,typed,back⟩

theorem Target.first_iff (t : Target source path) :
    (t.first ()).isSome ↔ ∃ p, t.program = .mixed p := by
  constructor
  · intro hit
    have made := t.origin
    cases eq : t.program with
    | core => rw [eq,Starts] at made; simp [made] at hit
    | mixed p => exact ⟨p,rfl⟩
  · rintro ⟨p,mixed⟩
    obtain ⟨ws,_,hit,_⟩ := t.first_ok mixed
    exact Option.isSome_iff_exists.mpr ⟨ws,hit⟩

theorem Target.first_link (t : Target source path) {ws}
    (hit : t.first () = some ws) :
    t.checkLink t.text (GoldValues.render ws) none = some true ∧
    GoldWriterInput.parse t.text.toUTF8 (GoldValues.encode ws) = .ok (t.text,ws) := by
  have checked := (t.first_checked hit).1
  obtain ⟨read,writer⟩ := GoldValues.printed t.decoded checked
  exact ⟨by simp [Target.checkLink,guard,read,checked],writer⟩

theorem Target.first_graph (t : Target source path) {ws}
    (hit : t.first () = some ws) (dag : String) :
    t.checkLink t.text (GoldValues.render ws) (some dag) = some true ↔
    ∃ g, EventText.readGraph t.header dag = some g ∧
      ∃ o, t.program.openGraph g = some o ∧ ws = o.words := by
  have read := (GoldValues.printed t.decoded (t.first_checked hit).1).1
  simp [Target.checkLink,guard,read,Option.bind_eq_some_iff]

#print axioms Target.first_link
#print axioms Target.first_graph

-- No hash, random tape, assignment or supplied caller is a premise.
theorem mixed_inhabited {p : PlanTree.Program h}
    (compiled : compile source h = some (.mixed p)) :
    ∃ ws xs, Record.check (p.plan source) ws = true ∧
      prepare (p.plan source) ws = some xs ∧
      (Program.mixed (source:=source) p).Valid (values xs) ∧
      p.tree.inputs (p.evidence (values xs)) = some ws := by
  obtain ⟨pick,made⟩ := compile_origin compiled
  rw [Starts] at made
  obtain ⟨ws,hit,_⟩ := made.checked source
  obtain ⟨checked,xs,ready,_,back⟩ := made.replayed source hit
  exact ⟨ws,xs,checked,ready,(Program.mixed (source:=source) p).sound ready checked,back⟩

#print axioms Target.first_checked
#print axioms Target.first_ok
#print axioms Target.first_iff
#print axioms mixed_inhabited
end No.Applications
