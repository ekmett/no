import ModuleClassDeclarations
import ClassCertificate

/- Relate the source-only declaration check to the class model.
   The planner depends only on the checked declaration table. -/
namespace No.ModuleClassDeclarations
set_option autoImplicit false
open EventText EventText.Classes Index IndexPositive

variable {p : Probe}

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

#print axioms Certificate.valid
#print axioms Certificate.closed
end No.ModuleClassDeclarations
