import DefinitionCheck
import ModuleAssembly

/- Resolve only the references in the final term. A global occurrence
   contributes its own name. Its type and any body have independently
   checked declaration scopes, which do not become the caller's scope. -/
namespace No.EventText.ModuleClosed
open ModuleAssembly (Assembly)
open Eliminators (refs Ref)
open Explicit (Raw)

-- These are the three key spaces of Form.dataRaw and Graph.expand.
-- Keep their lookup tables outside the traversal of the caller.
@[macro_inline] def name (h : Header) (g : Graph) : Nat → Option String :=
  let atoms := h.atoms.toArray
  let families := (h.families.map Prod.fst).toArray
  let objects := ((h.objects ++ h.extra g).map Prod.fst).toArray
  fun key =>
    let slot := key / 3
    match key % 3 with
    | 0 => atoms[slot]?
    | 1 => families[slot]?
    | _ => objects[slot]?

def Scoped (a : Assembly) (g : Graph) (body : Raw) : Prop :=
  ∀ ref ∈ refs 0 body, ∃ key n,
    ref = Ref.global key ∧ name a.header g key = some n ∧ n ∈ a.visible

def visible (a : Assembly) (g : Graph) (body : Raw) : Bool :=
  let allowed := Std.HashSet.ofList a.visible
  let resolve := name a.header g
  (refs 0 body).all fun
    | .global i => (resolve i).any allowed.contains
    | .bound _ => false

theorem visible_iff {a : Assembly} {g : Graph} {body : Raw} :
    visible a g body = true ↔ Scoped a g body := by
  simp only [visible,List.all_eq_true,Scoped]
  apply forall_congr'
  intro r
  cases r <;> simp [Option.any_eq_true,Std.HashSet.contains_ofList]

def verify (a : Assembly) (dag : String) : Option Index.Ty := do
  let (g,sites) ← definedGraph a.header a.defs dag
  let body ← g.expand 256 g.root
  guard (visible a g body)
  DefinitionChain.checkGraph a.header a.defs g sites

theorem verify_iff {a : Assembly} {dag : String} {t : Index.Ty} :
    verify a dag = some t ↔
      DefinitionChain.checkHeader a.header a.defs dag = some t ∧
      ∃ g sites body, definedGraph a.header a.defs dag = some (g,sites) ∧
        g.expand 256 g.root = some body ∧ Scoped a g body := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,guard]
  constructor
  · rintro ⟨⟨g,sites⟩,graph,body,expanded,_,yes,ok⟩
    have scope : visible a g body = true := by simpa using yes
    exact ⟨DefinitionChain.checkHeader_of_graph graph ok,g,sites,body,graph,
      expanded,visible_iff.mp scope⟩
  · rintro ⟨ok,g,sites,body,graph,expanded,scope⟩
    refine ⟨(g,sites),graph,body,expanded,(),?_,?_⟩
    · simp [visible_iff.mpr scope]
    · simpa [DefinitionChain.checkHeader,graph] using ok

-- The caller supplies the entire source snapshot. No graph field
-- participates in import resolution or header construction.
def check (src : ModuleSource.Source) (dag : String) : Bool :=
  ((ModuleAssembly.assemble src).bind fun a => verify a dag).isSome

theorem check_iff {src : ModuleSource.Source} {dag : String} :
    check src dag = true ↔
      ∃ a, ModuleAssembly.assemble src = some a ∧ ∃ t, verify a dag = some t := by
  simp [check,Option.isSome_iff_exists,Option.bind_eq_some_iff]
  grind

#print axioms check_iff
#print axioms visible_iff
#print axioms verify_iff
end No.EventText.ModuleClosed
