import ModuleClassClosed
import RefineClosed

namespace No.ModuleApplications

-- Only module tokens select the class route. Comments and literate
-- prose have already passed through the shared source reader.
def usesClasses (src : EventText.ModuleSource.Source) : Bool :=
  let marked := fun (u : EventText.ModuleSource.Unit) =>
    u.tokens.any fun token => token == "%class" || token == "%instance"
  marked src.entry || src.files.any marked

-- The refinement reader cannot fall back to a weaker goal if the
-- request is malformed. Only original source tokens select the route.
def usesRefinement (src : EventText.ModuleSource.Source) : Bool :=
  src.entry.tokens.head? == some "%use"

end No.ModuleApplications

namespace No.EventText.ClosedDispatch
set_option autoImplicit false
open ModuleApplications (usesClasses usesRefinement)

-- The loader has either extracted single-file code or assembled the
-- imported units. No file system operation is part of this choice.
abbrev Input := String ⊕ ModuleSource.Source

inductive Route where
  | file (code : String)
  | definitions (src : ModuleSource.Source)
  | classes (src : ModuleSource.Source)
  | refinement (src : ModuleSource.Source)
  | reject

def select : Input → Route
  | .inl code =>
    if (LFSyntax.tokens code).head? == some "%use" then
      match ModuleSource.parse none code with
      | .ok entry => .refinement ⟨[],entry⟩
      | .error _ => .reject
    else .file code
  | .inr src =>
    if usesRefinement src then .refinement src
    else if usesClasses src then .classes src
    else .definitions src

def check (input : Input) : String → Bool :=
  match select input with
  | .file code => fun dag => (Closed.check code dag).isSome
  | .definitions src => ModuleClosed.check src
  | .classes src => ModuleClassClosed.check src
  | .refinement src => RefineClosed.check src
  | .reject => fun _ => false

#print axioms check
end No.EventText.ClosedDispatch
