import ModuleClosed
import DefinitionChain

/- The final term and the declarations belong to one decoded graph.
   The caller must justify each of its own references, even when that
   graph address already occurs inside a checked definition. -/
namespace No.EventText.ModuleClosed
open ModuleAssembly (Assembly)
open DefinitionChain (HeaderCertificate)
open Eliminators (Ref refs)
open Explicit (Raw)
open IndexPositive

variable {a : Assembly} {g : Graph} {body : Raw} {i : Nat}

private theorem Scoped.lookup (scope : Scoped a g body) (hit : Ref.global i ∈ refs 0 body) :
    ∃ n ∈ a.visible, name a.header g i = some n := by
  obtain ⟨_,n,eq,atKey,mem⟩ := scope _ hit
  cases eq
  exact ⟨n,mem,atKey⟩

theorem Scoped.atom (scope : Scoped a g body) (hit : Ref.global (3*i) ∈ refs 0 body) :
    ∃ n ∈ a.visible, a.header.atoms[i]? = some n := by
  simpa [name] using scope.lookup hit

theorem Scoped.family (scope : Scoped a g body) (hit : Ref.global (3*i+1) ∈ refs 0 body) :
    ∃ n ∈ a.visible, (a.header.families.map Prod.fst)[i]? = some n := by
  simpa [name,show (3*i+1)%3 = 1 by omega,show (3*i+1)/3 = i by omega] using scope.lookup hit

theorem Scoped.object (scope : Scoped a g body) (hit : Ref.global (objectKey i) ∈ refs 0 body) :
    ∃ n ∈ a.visible, ((a.header.objects ++ a.header.extra g).map Prod.fst)[i]? = some n := by
  simpa [name,objectKey,show (3*i+2)%3 = 2 by omega,show (3*i+2)/3 = i by omega] using scope.lookup hit

variable {dag : String} {t : Index.Ty}

theorem verified (ok : verify a dag = some t) :
    ∃ (c : HeaderCertificate dag) (body : Raw),
      c.header = a.header ∧ c.defs = a.defs ∧ c.state.goal = t ∧
      c.state.graph.expand 256 c.state.graph.root = some body ∧
      Scoped a c.state.graph body ∧
      Usage.run c.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning a.header v R ρ t δ μ) ∧ blocked a.header t = false := by
  obtain ⟨accepted,g,sites,body,read,expanded,scope⟩ := verify_iff.mp ok
  obtain ⟨c,header,defs,goal,usage,meaning,notBlocked⟩ := DefinitionChain.checkedHeader accepted
  have original := c.graphRead
  rw [header,defs,read] at original
  cases Option.some.inj original
  exact ⟨c,body,header,defs,goal,expanded,scope,usage,meaning,notBlocked⟩

theorem checked {src : ModuleSource.Source} (ok : check src dag = true) :
    ∃ (a : Assembly) (c : HeaderCertificate dag) (body : Raw),
      ModuleAssembly.assemble src = some a ∧
      c.header = a.header ∧ c.defs = a.defs ∧
      c.state.graph.expand 256 c.state.graph.root = some body ∧
      Scoped a c.state.graph body ∧
      Usage.run c.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning a.header v R ρ c.state.goal δ μ) ∧
      blocked a.header c.state.goal = false := by
  obtain ⟨a,assembled,_,pass⟩ := check_iff.mp ok
  obtain ⟨c,body,h,defs,rfl,yes⟩ := verified pass
  exact ⟨a,c,body,assembled,h,defs,yes⟩

-- This applies both to the terminal and to the expansion of any body
-- in the caller's graph. Even an erased occurrence requires its site.
theorem referenced (c : HeaderCertificate dag) {d : SourceBody} {fuel root depth : Nat}
    (mem : d ∈ c.defs) (expanded : c.state.graph.expand fuel root = some body)
    (hit : Ref.global (objectKey d.slot) ∈ refs depth body) :
    ∃ site ∈ c.sites, Nonempty (DefinitionChain.Body c.header c.state d site) :=
  c.reached mem ((defined_global_iff c.graphRead).mpr (Graph.origin expanded hit))

-- Unreferenced declarations still require a checked source body. Every
-- site is accounted for, and every definition used by the caller has one.
theorem checkedSource {stem : String} {entry : ModuleSource.Unit} {files : List ModuleSource.Unit}
    (ok : (ModuleSource.assemble stem entry files).any (fun src => check src dag) = true) :
    ∃ (src : ModuleSource.Source) (a : Assembly) (c : HeaderCertificate dag) (body : Raw),
      ModuleSource.assemble stem entry files = some src ∧
      ModuleSource.Ordered stem entry files src ∧ src.files.Perm files ∧
      ModuleAssembly.assemble src = some a ∧
      c.header = a.header ∧ c.defs = a.defs ∧
      (∀ d ∈ c.defs, ModuleAssembly.Declared src d ∧
        ((∃ site ∈ c.sites, Nonempty (DefinitionChain.Body c.header c.state d site)) ∨
          (d.slot ∉ c.state.graph.objects ∧ Nonempty (DefinitionChain.Unused c.header c.state d)))) ∧
      (∀ site ∈ c.sites, ∃ d ∈ c.defs, Nonempty (DefinitionChain.Body c.header c.state d site)) ∧
      c.state.graph.expand 256 c.state.graph.root = some body ∧
      (∀ d ∈ c.defs, Ref.global (objectKey d.slot) ∈ refs 0 body →
        ∃ site ∈ c.sites, Nonempty (DefinitionChain.Body c.header c.state d site)) ∧
      (∀ ref ∈ refs 0 body, ∃ key n, ref = Ref.global key ∧
        name c.header c.state.graph key = some n ∧ ModuleAssembly.Visible src n) ∧
      Usage.run c.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning c.header v R ρ c.state.goal δ μ) ∧
      blocked c.header c.state.goal = false := by
  obtain ⟨src,read,pass⟩ := (Option.any_eq_true _ _).mp ok
  have order := ModuleSource.ordered read
  obtain ⟨a,c,body,assembled,h,defs,expanded,scope,usage,meaning,clear⟩ := checked pass
  refine ⟨src,a,c,body,read,order,order.perm,assembled,h,defs,?_,fun _ => c.registeredBody,
    expanded,fun _ mem => referenced c mem expanded,?_,usage,?_⟩
  · intro d mem
    exact ⟨ModuleAssembly.assembled_body assembled d (defs ▸ mem),c.declared mem⟩
  · intro ref hit
    obtain ⟨key,n,global,resolved,visible⟩ := scope ref hit
    rw [h]
    exact ⟨key,n,global,resolved,ModuleAssembly.assembled assembled n visible⟩
  · rw [h]
    exact ⟨meaning,clear⟩

#print axioms referenced
#print axioms checkedSource
#print axioms checked
#print axioms Scoped.atom
#print axioms Scoped.family
#print axioms Scoped.object
#print axioms verified
end No.EventText.ModuleClosed
