import ModuleDeclarations
import CaseModel
import Applications

/- Interpret the planner's declaration table directly. Its source profile
   fixes the constructor and case slots, including the optional suffix.
   A definition may use only the preceding part of this same table. -/
namespace No.ModuleDeclarations
set_option autoImplicit false
open EventText Index IndexPositive

private theorem generated_slot {h : Header} (p : PlanTree.Program h) {j : Nat} {t : Ty}
    (slot : (p.declarations.map normal)[j]? = some t) (owned : Generated h j)
    (v R ρ δ μ) : Meaning h v R ρ t δ μ := by
  obtain ⟨d,mem,hit⟩ := owned
  have model := realizes h.history (initial v R)
  rcases hit with rfl | ⟨i,name,f,row,rfl⟩
  · obtain ⟨_,_,read,_,ty⟩ := p.case_slot mem
    obtain rfl := Option.some.inj (slot.symm.trans ty)
    exact (normal_ok _ _ _ _ _ μ).mpr (model.eliminator mem read ρ δ μ)
  · have src := p.source
    simp [IndexEvents.profile,Option.bind_eq_some_iff,-List.mapM_append] at src
    obtain ⟨table,_⟩ := src
    have declared := (h.history.slots d mem).ctorAt row
    have before := List.getElem?_append_left (List.getElem?_eq_some_iff.mp declared).choose
      (l₂ := if p.expanded then h.projections else [])
    obtain ⟨a,read,ty⟩ := mapped_slot table (before.trans declared)
    have eq : t = normal a := Option.some.inj (slot.symm.trans (by simp [ty]))
    subst t
    exact (normal_ok _ _ _ _ _ μ).mpr (model.constructor mem row read ρ δ μ)

private theorem projection_slot {h : Header} (p : PlanTree.Program h) {j : Nat} {t : Ty}
    (slot : (p.declarations.map normal)[j]? = some t) (after : h.objects.length ≤ j)
    (v R ρ δ μ) : Meaning h v R ρ t δ μ := by
  rw [← Nat.add_sub_of_le after] at slot
  obtain ⟨_,d,mem,_,_,_,_,_,proj,_,read,_,rfl⟩ := p.projection_slot slot
  exact (normal_ok _ _ _ _ _ μ).mpr
    ((realizes h.history (initial v R)).projected mem proj read ρ δ μ)

variable {a : ModuleAssembly.Assembly} {q : PlanTree.Program a.header}

-- Strong induction covers the whole context. Earlier entries of a
-- definition are interpreted before applying its checked body.
theorem Derived.valid (c : Derived a q) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation a.header v R)) (families (interpretation a.header v R))
      ρ (q.declarations.map normal) δ μ := by
  intro t mem
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
  clear mem
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    by_cases source : j < a.header.objects.length
    · by_cases data : j < a.header.objects.length - a.defs.length
      · exact generated_slot q slot (generated_before c.leading data) v R ρ δ μ
      obtain ⟨d,_,rfl,⟨body⟩⟩ := c.lookup (Nat.le_of_not_lt data) source
      have eq : t = normal body.target := Option.some.inj (slot.symm.trans (by simp [body.declared]))
      subst t
      apply (Index.verifiedIn body.verified).1
      intro earlier before
      obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp before
      rw [List.getElem?_take] at hit
      split at hit <;> try contradiction
      exact ih k (by assumption) earlier hit
    · exact projection_slot q slot (Nat.le_of_not_lt source) v R ρ δ μ

-- Apply this closed context to the evidence selected by the plan.
-- No graph, supplied body assignment or interpretation premise remains.
theorem Derived.closed (c : Derived a q) {source : String} {vals : Values}
    (ok : (Applications.Program.mixed (source := source) q).Valid vals) :
    Index.verify (q.declarations.map normal) (normal q.target) (q.evidence vals) ∧
    Usage.run ((q.evidence vals).flow (Index.signature (q.declarations.map normal))) [] = some [] ∧
    (∀ v R ρ δ μ, Meaning a.header v R ρ (normal q.target) δ μ) ∧
    blocked a.header (normal q.target) = false := by
  obtain ⟨verified,sound,usage⟩ := ok
  have truth (v R ρ δ μ) : Meaning a.header v R ρ (normal q.target) δ μ :=
    sound _ _ ρ δ μ (c.valid v R ρ δ μ)
  exact ⟨verified,usage,truth,Bool.eq_false_iff.mpr fun bad => no_blocked bad
    (truth (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives)⟩

#print axioms Derived.valid
#print axioms Derived.closed
end No.ModuleDeclarations
