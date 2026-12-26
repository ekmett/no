import ModuleApplications
import ModuleClassSearch

/- Obtain the record from the plan's own inverse on the selected LF
   term. Use the bare method or helper for a single call. -/
namespace No.RefinedAssignment
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (RefinedProgram)
set_option autoImplicit false

variable {snap : Snapshot} {src : EventText.ModuleSource.Source}

def inputs (r : RefinedProgram snap src) (js : List Nat) (short : Bool) :=
  r.program.tree.inputs (ModuleClassPath.typed r.inventory js short)

def solve (r : RefinedProgram snap src) : Option (List Nat) := do
  let js ← (ModuleClassSearch.search r.inventory).word
  inputs r js (js.length == 1)

#print axioms inputs
#print axioms solve
end No.RefinedAssignment
