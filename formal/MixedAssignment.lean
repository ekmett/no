import MixedProblem
import ModuleApplications

/- Choose a shortest positive path on the admitted table. The existing
   program inverse writes the complete record of that exact caller. -/
namespace No.MixedAssignment
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (MixedProgram)

def solve {snap : Snapshot} {src : EventText.ModuleSource.Source}
    (m : MixedProgram snap src) : Option (List Nat) := do
  let result ← m.inventory.search
  let js ← result.word
  m.program.tree.inputs (MixedPath.typed m.inventory js (js.length == 1))

#print axioms solve
end No.MixedAssignment
