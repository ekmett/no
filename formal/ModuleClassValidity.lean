import ModuleClassDeclarations
import ModuleClassBundleSound

/- Relate the source-only declaration check to the class model.
   The planner depends only on the checked declaration table. -/
namespace No.ModuleClassDeclarations
set_option autoImplicit false
open EventText EventText.Classes Index IndexPositive
variable {h : Header} {es : List (Nat × Explicit.Raw)}

-- Any indexed entry supplies an ordinary graph for the model theorem.
-- No declaration can use a projection from another entry's graph.
private theorem Table.model (t : Table h es) {e} (mem : e ∈ es) :
    ∃ g, IndexEvents.model h g = some ⟨g,t.declarations,t.target⟩ := by
  obtain ⟨b,ordinary⟩ := t.bodies e mem
  exact ⟨b.graph,by simp [IndexEvents.model,ordinary,t.profile]⟩

private theorem Table.definitions (t : Table h es) (g : Graph) :
    ∀ e ∈ es, ∃ graph i, Nonempty (Definition ⟨g,t.declarations,t.target⟩ e graph i) := by
  intro e hit
  obtain ⟨body,_⟩ := t.bodies e hit
  exact ⟨body.graph,body.graph.root,⟨body.checked⟩⟩

private theorem Table.closed (t : Table h es)
    (valid : ∀ v R ρ δ μ, Index.Valid (atoms (interpretation h v R))
      (families (interpretation h v R)) ρ (t.declarations.map normal) δ μ)
    {term : Proof} (ok : Index.verify (t.declarations.map normal) (normal t.target) term) :
    Usage.run (term.flow (Index.signature (t.declarations.map normal))) [] = some [] ∧
    (∀ v R ρ δ μ, Meaning h v R ρ (normal t.target) δ μ) ∧
    blocked h (normal t.target) = false := by
  obtain ⟨sound,usage⟩ := Index.verifiedIn ok
  have truth (v R ρ δ μ) : Meaning h v R ρ (normal t.target) δ μ :=
    sound _ _ ρ δ μ (valid v R ρ δ μ)
  exact ⟨usage,truth,Bool.eq_false_iff.mpr fun bad => no_blocked bad
    (truth (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives)⟩

variable {p : Probe}

def Certificate.toTable (c : Certificate p) : Table c.registration.header c.registration.entries :=
  ⟨c.declarations,c.target,c.profile,c.bodies⟩

theorem Certificate.valid (c : Certificate p) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation c.registration.header v R))
      (families (interpretation c.registration.header v R)) ρ (c.declarations.map normal) δ μ := by
  obtain ⟨getter,mem⟩ := List.exists_mem_of_ne_nil _ c.methods
  obtain ⟨g,model⟩ := c.toTable.model (List.mem_append_left _ (List.mem_append_left _ mem))
  exact c.layout.valid model c.unpack (c.toTable.definitions g) v R ρ δ μ

theorem Certificate.closed (c : Certificate p) {term : Proof}
    (ok : Index.verify (c.declarations.map normal) (normal c.target) term) :
    Usage.run (term.flow (Index.signature (c.declarations.map normal))) [] = some [] ∧
    (∀ v R ρ δ μ, Meaning c.registration.header v R ρ (normal c.target) δ μ) ∧
    blocked c.registration.header (normal c.target) = false :=
  c.toTable.closed c.valid ok

#print axioms Certificate.valid
#print axioms Certificate.closed

namespace Grouped
variable {a : ModuleClassAssembly.Grouped.Assembly}

theorem Certificate.valid (c : Certificate a) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation a.bundle.header v R))
      (families (interpretation a.bundle.header v R)) ρ (c.declarations.map normal) δ μ := by
  obtain ⟨getter,mem⟩ := List.exists_mem_of_ne_nil _ c.methods
  obtain ⟨g,model⟩ := c.toTable.model (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem (f:=fun m => (m.slot,m.body)) mem)))
  exact EventText.Classes.Grouped.Bundle.valid model c.coverage c.unpack
    (c.toTable.definitions g) v R ρ δ μ

theorem Certificate.closed (c : Certificate a) {term : Proof}
    (ok : Index.verify (c.declarations.map normal) (normal c.target) term) :
    Usage.run (term.flow (Index.signature (c.declarations.map normal))) [] = some [] ∧
    (∀ v R ρ δ μ, Meaning a.bundle.header v R ρ (normal c.target) δ μ) ∧
    blocked a.bundle.header (normal c.target) = false :=
  c.toTable.closed c.valid ok

#print axioms Certificate.valid
#print axioms Certificate.closed

open Classes.Grouped (Action Evidence)
open ModuleClassAssembly.Grouped (Assembly Registered)
open ModuleClassClosed.Grouped (Direct)

-- The visible position is not merely a checked atom. It is the
-- registered body of the requested class on this exact carrier,
-- owned by the entry or one of its direct imports.
def Certificate.Supplied (c : Certificate a) (src : ModuleSource.Source)
    (family carrier slot : Nat) :=
  ∃ (i : Nat) (d : Evidence) (p : ModuleClassAssembly.Grouped.Provider),
    a.bundle.instances[i]? = some d ∧
    d.family = family ∧ d.carrier = carrier ∧ d.slot = slot ∧
    a.providers[i]? = some p ∧ Registered src a.header p d ∧ Direct src.entry.imports p ∧
    Nonempty (RegisteredEntry a.bundle.header c.declarations (slot,d.body))

theorem Certificate.provider (c : Certificate a) {src family carrier slot}
    (built : ModuleClassAssembly.Grouped.assemble src = some a)
    (lookup : c.catalog.evidence family carrier = some slot)
    (provided : Provided a slot) :
    c.Supplied src family carrier slot := by
  obtain ⟨i,d,p,placed,rfl,owner,direct⟩ := provided
  obtain ⟨z,same,reg⟩ := (ModuleClassAssembly.Grouped.providers built).2 i p owner
  cases Option.some.inj (placed.symm.trans same)
  rw [(ModuleClassAssembly.Grouped.assembled built).1] at direct
  rw [(ClassDispatch.Catalog.made c.built).2.2] at lookup
  obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp lookup
  have member : ((family,carrier),d.slot) ∈ a.bundle.providers := by simp [split]
  obtain ⟨v,mem,eq⟩ := List.mem_map.mp member
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp mem
  have unique : (a.bundle.instances.map Evidence.slot).Nodup := by
    simpa only [Classes.Grouped.Bundle.providers,List.map_map,Function.comp_def] using
      (List.nodup_append.mp (ClassDispatch.Catalog.slots c.built)).2.1
  have sameSlot : v.slot = d.slot := (Prod.mk.inj eq).2
  have index : i = j := List.getElem?_inj
    (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp placed).choose)
    unique (by simp [placed,pos,sameSlot])
  subst j
  cases Option.some.inj (placed.symm.trans pos)
  obtain ⟨body,_⟩ := c.bodies (d.slot,d.body)
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem mem)))))
  obtain ⟨cls,k⟩ := Prod.mk.inj (Prod.mk.inj eq).1
  exact ⟨i,d,p,placed,cls,k,rfl,owner,reg,direct,⟨body⟩⟩

theorem Certificate.demand (c : Certificate a) {src k n ds} {f : Action} {s : Supply a}
    (built : ModuleClassAssembly.Grouped.assemble src = some a)
    (selected : ClassDispatch.expected c.catalog n [k] f.contract.demands = some ds)
    (valid : s.allowed n ds) {i cls : Nat} (hit : f.keys[i]? = some cls) :
    ∃ slot, ds[i]? = some (n+slot) ∧ c.Supplied src cls k slot := by
  obtain ⟨atom,slot,carrier,lookup,placed⟩ :=
    (ClassDispatch.expected_iff.mp selected).2 i cls 0 (by simp [Action.contract,hit])
  cases carrier
  have direct := (s.allowed_iff.mp valid _ (List.mem_of_getElem? placed)).2
  exact ⟨slot,placed,c.provider built lookup (by simpa using direct)⟩

#print axioms Certificate.provider
#print axioms Certificate.demand
end Grouped
end No.ModuleClassDeclarations
