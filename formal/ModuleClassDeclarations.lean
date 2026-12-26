import ClassCheck

/- A source-only class context. Every definition is indexed from its
   registered expression, with no caller or projected declarations. -/
namespace No.ModuleClassDeclarations
set_option autoImplicit false
open EventText EventText.Classes Index

structure Certificate (p : Probe) where
  registration : Registration
  registered : lower p = some registration
  declarations : List Ty
  target : Ty
  profile : IndexEvents.profile registration.header [] = some (declarations,target)
  unpack : validUnpack registration.header registration.block registration.unpack
  layout : Layout registration
  methods : registration.methods ≠ []
  bodies : ∀ e ∈ registration.entries, ∃ b : SourceEntry registration declarations e,
    registration.header.extra b.graph = []

-- The graph used for an individual entry supplies only that entry's
-- term. It cannot extend the declaration context with projections.
private def entry (r : Registration) {ds : List Ty} (read : Reader ds) (e : Nat × Explicit.Raw) :
    Option {b : SourceEntry r ds e // r.header.extra b.graph = []} := do
  let b ← sourceEntry r read e
  if ok : r.header.extra b.graph = [] then return ⟨b,ok⟩
  failure

def prepare (p : Probe) : Option (Certificate p) := do
  match registered : lower p with
  | none => failure
  | some r =>
    if ok : validUnpack r.header r.block r.unpack ∧ r.methods ≠ [] then
      match profile : IndexEvents.profile r.header [] with
      | none => failure
      | some (ds,t) =>
        let layout ← checkLayout r
        let bodies ← each r.entries (entry r (reader ds))
        return ⟨r,registered,ds,t,profile,ok.1,layout.down,ok.2,
          fun e mem => by obtain ⟨b⟩ := bodies.down e mem; exact ⟨b.val,b.property⟩⟩
    failure

variable {p : Probe}

theorem Certificate.ordered (c : Certificate p) :
    ∃ fields helpers dicts, Lowered p c.registration fields helpers dicts :=
  lowered c.registered

#print axioms prepare
#print axioms Certificate.ordered
end No.ModuleClassDeclarations
