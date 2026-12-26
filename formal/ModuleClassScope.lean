import ModuleClassClosed
import ModuleClassBundle

/- Imported helpers and instances can interleave. The actual object
   slot determines which declaration an occurrence must justify. -/
namespace No.EventText.ModuleClassClosed.Grouped
set_option autoImplicit false
open ModuleClassAssembly.Grouped (Assembly Provider)
open Classes.Grouped (Bundle View view)
open Eliminators (Ref)
open Explicit (Raw)
open ClassDispatch (Catalog)

def Direct (imports : List String) (p : Provider) : Prop :=
  p.unit = none ∨ ∃ m ∈ imports, p.unit = some m

-- Use the full source table to classify a dictionary. An absent graph
-- site or an indirect import must not turn it into an ordinary name.
@[macro_inline] def position (b : Bundle) : Nat → Option Nat :=
  let ordinals := Catalog.slotIndex (b.instances.zipIdx.map fun e => (e.1.slot,e.2))
  fun key => if key % 3 = 2 then ordinals[key/3]? else none

def Allowed (a : Assembly) (sites : List BodySite) (key : Nat) (n : String) : Prop :=
  match position a.bundle key with
  | none => n ∈ a.visible
  | some i =>
    key / 3 ∈ sites.map BodySite.slot ∧
      ∃ p, a.providers[i]? = some p ∧ Direct a.imports p ∧
        n = Classes.instanceName p.row.owner p.row.inst.carrier

-- The parent can be ordinary data or a complete, visible action.
-- Only a registered, reached action can be a forced child.
def table (a : Assembly) (sites : List BodySite) : Forcing.Table :=
  let b := a.bundle
  let live := Std.HashSet.ofList (sites.map BodySite.slot)
  let calls := Catalog.slotIndex (b.functions.map fun f => (f.slot,f.keys.length))
  ⟨b.header.objects.toArray,b.header.atoms.toArray,.ofList a.visible,
    fun j => decide (j < b.first),
    fun j => if live.contains j then calls[j]? else none⟩

def Scoped (a : Assembly) (g : Graph) (sites : List BodySite) (body : Raw) : Prop :=
  ∀ ref ∈ Forcing.required (table a sites) 0 false body, ∃ key n,
    ref = Ref.global key ∧ ModuleClosed.name a.bundle.header g key = some n ∧ Allowed a sites key n

def visible (a : Assembly) (g : Graph) (sites : List BodySite) (body : Raw) : Bool :=
  let resolve := ModuleClosed.name a.bundle.header g
  let t := table a sites
  let imports := Std.HashSet.ofList a.imports
  let providers := a.providers.toArray
  let locate := position a.bundle
  let live := Std.HashSet.ofList (sites.map BodySite.slot)
  (Forcing.required t 0 false body).all fun
    | .bound _ => false
    | .global key => (resolve key).any fun n =>
      match locate key with
      | none => t.names.contains n
      | some i =>
        live.contains (key/3) && providers[i]?.any fun p =>
          p.unit.all imports.contains && n == Classes.instanceName p.row.owner p.row.inst.carrier

variable {a : Assembly} {g : Graph} {sites : List BodySite} {body : Raw}
    {dag : String} {t : Index.Ty}

private theorem direct_iff {imports : List String} {p : Provider} :
    p.unit.all (Std.HashSet.ofList imports).contains = true ↔ Direct imports p := by
  unfold Direct
  cases p.unit <;> simp [Std.HashSet.contains_ofList]

theorem visible_iff : visible a g sites body = true ↔ Scoped a g sites body := by
  simp only [visible,List.all_eq_true,Scoped]
  have names : (table a sites).names = Std.HashSet.ofList a.visible := rfl
  apply forall_congr'
  intro ref
  cases ref with
  | bound => simp
  | global key =>
    cases hit : position a.bundle key <;>
      simp [Allowed,hit,names,Option.any_eq_true,Std.HashSet.contains_ofList,direct_iff]

def inspect (a : Assembly) (dag : String) : Option (Graph × Index.Ty) := do
  let (g,sites) ← Classes.Grouped.readGraph a.bundle dag
  let body ← g.expand 256 g.root
  guard (visible a g sites body)
  return (g,(← view a.bundle g sites).state.goal)

def verify (a : Assembly) (dag : String) : Option Index.Ty :=
  (inspect a dag).map Prod.snd

theorem inspected (ok : inspect a dag = some (g,t)) :
    ∃ sites body, Classes.Grouped.readGraph a.bundle dag = some (g,sites) ∧
      g.expand 256 g.root = some body ∧ Scoped a g sites body ∧
      ∃ v : View a.bundle g sites, view a.bundle g sites = some v ∧ v.state.goal = t := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,sites⟩,read,body,expanded,_,yes,v,found,done⟩ := ok
  cases done
  exact ⟨sites,body,read,expanded,visible_iff.mp (by simpa [guard] using yes),v,found,rfl⟩

theorem checked (ok : verify a dag = some t) :
    ∃ g sites body, Classes.Grouped.readGraph a.bundle dag = some (g,sites) ∧
      g.expand 256 g.root = some body ∧ Scoped a g sites body ∧
      ∃ v : View a.bundle g sites, view a.bundle g sites = some v ∧ v.state.goal = t := by
  obtain ⟨⟨g,_⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨g,inspected hit⟩

theorem verified (ok : verify a dag = some t) :
    ∃ g sites body, Classes.Grouped.readGraph a.bundle dag = some (g,sites) ∧
      g.expand 256 g.root = some body ∧ Scoped a g sites body ∧
      Nonempty (View a.bundle g sites) := by
  obtain ⟨g,sites,body,read,expanded,scope,v,_⟩ := checked ok
  exact ⟨g,sites,body,read,expanded,scope,⟨v⟩⟩

#print axioms visible_iff
#print axioms inspected
#print axioms checked
#print axioms verified
end No.EventText.ModuleClassClosed.Grouped
