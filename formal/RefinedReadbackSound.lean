import RefinedReadback
import RefinedAssignment

/- Read back the actual checked record. Any two admissible callers
   giving this record have identical specialized labels and form. -/
namespace No.RefinedReadback
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)
open RefinedAssignment (Exact)

variable {objects names : List String} {js : List Nat}

theorem Names.read (matched : Names objects js names) :
    (js.mapM fun j => objects.toArray[j]?) = some names := by
  induction matched with
  | nil => rfl
  | cons first _ ih => simp only [List.getElem?_toArray] at ih; simp [first,ih]

private theorem available (visible : ∀ j ∈ js, ∃ name, objects[j]? = some name) :
    ∃ names, Names objects js names := by
  induction js with
  | nil => exact ⟨_,.nil⟩
  | cons j js ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp visible
    obtain ⟨_,hit⟩ := first
    obtain ⟨_,tail⟩ := ih later
    exact ⟨_,.cons hit tail⟩

variable {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}
    {front : t.front = .refined r} {words : List Nat} {short : Bool} {s : Script} {text : String}

theorem print_script (exact : Exact t r js short words) (m : Matches r js short s) :
    script t r exact.front words = some s := by
  obtain ⟨_,_,_,prepare,_,evidence,_⟩ := exact.cells
  obtain ⟨name,calls,bare,samples⟩ := s
  obtain ⟨rfl,rfl,rfl,named⟩ := m
  have ready := Record.checkedValues_iff.mpr ⟨_,prepare,t.checked.mp exact.checked,rfl⟩
  unfold Record.values at evidence
  simp only [script,ready,Option.bind_eq_bind,Option.bind_some,evidence,exact.decoded,named.read]
  rfl

theorem matched (exact : Exact t r js short words) :
    ∃ s, Matches r js short s := by
  have visible : ∀ j ∈ js, ∃ name,
      (r.certificate.registration.header.objects.map Prod.fst)[j]? = some name := by
    intro j h
    obtain ⟨_,name,_,slot,_⟩ := exact.authorized j h
    exact ⟨name,slot⟩
  obtain ⟨calls,seen⟩ := available visible
  exact ⟨⟨_,calls,_,_⟩,rfl,rfl,rfl,seen⟩

theorem complete (front : t.front = .refined r) (ok : Record.check t.tape words = true) :
    ∃ text, render t r front words = some text := by
  obtain ⟨_,_,exact⟩ := RefinedAssignment.replay front ok
  obtain ⟨s,m⟩ := matched exact
  exact ⟨s.text,Option.map_eq_some_iff.mpr ⟨s,print_script exact m,rfl⟩⟩

theorem render_iff : render t r front words = some text ↔
    ∃ js short s, Exact t r js short words ∧ Matches r js short s ∧ s.text = text := by
  constructor
  · intro ok
    obtain ⟨_,_,exact⟩ := RefinedAssignment.replay front (checked ok)
    obtain ⟨display,m⟩ := matched exact
    have printed : render t r front words = some display.text :=
      Option.map_eq_some_iff.mpr ⟨_,print_script exact m,rfl⟩
    exact ⟨_,_,display,exact,m,Option.some.inj (printed.symm.trans ok)⟩
  · rintro ⟨_,_,_,exact,m,rfl⟩
    exact Option.map_eq_some_iff.mpr ⟨_,print_script exact m,rfl⟩

#print axioms Names.read
#print axioms print_script
#print axioms matched
#print axioms complete
#print axioms render_iff
end No.RefinedReadback
