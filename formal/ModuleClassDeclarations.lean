import ClassCertificate

/- A source-only class context. Every definition is indexed from its
   registered expression, with no caller or projected declarations. -/
namespace No.ModuleClassDeclarations
set_option autoImplicit false
open EventText EventText.Classes Index IndexPositive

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

-- Use an actual getter's temporary graph to specialize the shared
-- declaration theorem. Its profile is exactly the source table above.
theorem Certificate.valid (c : Certificate p) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation c.registration.header v R))
      (families (interpretation c.registration.header v R)) ρ (c.declarations.map normal) δ μ := by
  obtain ⟨getter,mem⟩ := List.exists_mem_of_ne_nil _ c.methods
  obtain ⟨b,ordinary⟩ := c.bodies getter (List.mem_append_left _ (List.mem_append_left _ mem))
  have model : IndexEvents.model c.registration.header b.graph =
      some ⟨b.graph,c.declarations,c.target⟩ := by
    simp [IndexEvents.model,ordinary,c.profile]
  apply c.layout.valid model c.unpack _ v R ρ δ μ
  intro e hit
  obtain ⟨body,_⟩ := c.bodies e hit
  exact ⟨body.graph,body.graph.root,⟨body.checked⟩⟩

theorem Certificate.closed (c : Certificate p) {term : Proof}
    (ok : Index.verify (c.declarations.map normal) (normal c.target) term) :
    Usage.run (term.flow (Index.signature (c.declarations.map normal))) [] = some [] ∧
    (∀ v R ρ δ μ, Meaning c.registration.header v R ρ (normal c.target) δ μ) ∧
    blocked c.registration.header (normal c.target) = false := by
  obtain ⟨sound,usage⟩ := Index.verifiedIn ok
  have truth (v R ρ δ μ) : Meaning c.registration.header v R ρ (normal c.target) δ μ :=
    sound _ _ ρ δ μ (c.valid v R ρ δ μ)
  exact ⟨usage,truth,Bool.eq_false_iff.mpr fun bad => no_blocked bad
    (truth (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives)⟩

#print axioms prepare
#print axioms Certificate.ordered
#print axioms Certificate.valid
#print axioms Certificate.closed
end No.ModuleClassDeclarations
