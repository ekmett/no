import ModuleApplications

/- Deterministic assignment for the actual class plan selected from
   this source. The explicit graph path keeps its own inverse. -/
namespace No.ClassAssignment
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target)
variable {snap : Snapshot}

def words (t : Target snap) : Option (List Nat) :=
  match t.front with
  | .classes c => some (ChoiceTape.first c.program.tree.slots)
  | .grouped g => some (ChoiceTape.first g.program.tree.slots)
  | _ => none

theorem supported (t : Target snap) :
    (words t).isSome ↔ (∃ c, t.front = .classes c) ∨ (∃ g, t.front = .grouped g) := by
  unfold words
  cases t.front <;> simp

#print axioms words
#print axioms supported
end No.ClassAssignment
