import ModuleClassAssembly
import ModuleClosed
import ModuleClassForced

/- The assembled source fixes the dictionary slots and their providers.
   Restrict the terminal alone. The class checker retains all instances
   when checking the registration and its bodies. -/
namespace No.EventText.ModuleClassClosed
open ModuleClassAssembly (Assembly Provider)
open Classes (Registration instanceName)
open Eliminators (Ref)
open Explicit (Raw)

def first (r : Registration) := r.unpack + 1 + r.methods.length + r.helpers.length

def Direct (imports : List String) (p : Provider) : Prop :=
  p.owner = none ∨ ∃ m ∈ imports, p.owner = some m

def Allowed (a : Assembly) (r : Registration) (sites : List BodySite) (key : Nat) (n : String) :=
  if key % 3 = 2 ∧ first r ≤ key / 3 then
    key / 3 ∈ sites.map BodySite.slot ∧
      ∃ p, a.providers[key / 3 - first r]? = some p ∧ Direct a.imports p ∧
        n = instanceName a.probe.name p.inst.carrier
  else n ∈ a.visible

def table (a : Assembly) (r : Registration) : Forcing.Table :=
  ⟨r.header.objects.toArray,r.header.atoms.toArray,.ofList a.visible,
    fun j => decide (j < r.unpack),
    fun j => if r.unpack < j ∧ j < first r then some 1 else none⟩

def Scoped (a : Assembly) (r : Registration) (g : Graph) (sites : List BodySite) (body : Raw) :=
  ∀ ref ∈ Forcing.required (table a r) 0 false body, ∃ key n,
    ref = Ref.global key ∧ ModuleClosed.name r.header g key = some n ∧ Allowed a r sites key n

def visible (a : Assembly) (r : Registration) (g : Graph) (sites : List BodySite) (body : Raw) :=
  let resolve := ModuleClosed.name r.header g
  let t := table a r
  let imports := Std.HashSet.ofList a.imports
  let providers := a.providers.toArray
  let start := first r
  let live := Std.HashSet.ofList (sites.map BodySite.slot)
  (Forcing.required t 0 false body).all fun
    | .bound _ => false
    | .global key => (resolve key).any fun n =>
      let slot := key / 3
      if key % 3 = 2 ∧ start ≤ slot then
        live.contains slot && providers[slot-start]?.any fun p =>
          p.owner.all imports.contains && n == instanceName a.probe.name p.inst.carrier
      else t.names.contains n

private theorem direct_iff {imports : List String} {p : Provider} :
    p.owner.all (Std.HashSet.ofList imports).contains = true ↔ Direct imports p := by
  unfold Direct
  cases p.owner <;> simp [Std.HashSet.contains_ofList]

theorem visible_iff {a r g sites body} :
    visible a r g sites body = true ↔ Scoped a r g sites body := by
  simp only [visible,List.all_eq_true,Scoped]
  have names : (table a r).names = Std.HashSet.ofList a.visible := rfl
  apply forall_congr'
  intro ref
  cases ref with
  | bound => simp
  | global key =>
    by_cases dict : key % 3 = 2 ∧ first r ≤ key / 3 <;>
      simp [Allowed,dict,names,Option.any_eq_true,Std.HashSet.contains_ofList,direct_iff]

def verify (a : Assembly) (dag : String) : Option Index.Ty := do
  let r ← Classes.lower a.probe
  let (g,sites) ← Classes.readGraph r dag
  let body ← g.expand 256 g.root
  guard (visible a r g sites body)
  return (← Classes.view r g sites).state.goal

theorem verify_iff {a dag t} :
    verify a dag = some t ↔
      Classes.checkProbe a.probe dag = some t ∧
      ∃ r g sites body, Classes.lower a.probe = some r ∧
        Classes.readGraph r dag = some (g,sites) ∧
        g.expand 256 g.root = some body ∧ Scoped a r g sites body := by
  simp only [verify,Classes.checkProbe,Option.bind_eq_bind,Option.bind_eq_some_iff,guard]
  constructor
  · rintro ⟨r,built,⟨g,sites⟩,read,body,expanded,_,yes,ok⟩
    exact ⟨⟨r,built,(g,sites),read,ok⟩,r,g,sites,body,built,read,expanded,
      visible_iff.mp (by simpa using yes)⟩
  · rintro ⟨⟨r,built,⟨g,sites⟩,read,ok⟩,r',g',sites',body,same,decoded,expanded,scope⟩
    cases Option.some.inj (built.symm.trans same)
    cases Option.some.inj (read.symm.trans decoded)
    exact ⟨r,built,(g,sites),read,body,expanded,(),by simp [visible_iff.mpr scope],ok⟩

def check (src : ModuleSource.Source) (dag : String) : Bool :=
  ((ModuleClassAssembly.assemble src).bind fun a => verify a dag).isSome

theorem check_iff {src dag} :
    check src dag = true ↔
      ∃ a, ModuleClassAssembly.assemble src = some a ∧ ∃ t, verify a dag = some t := by
  simp [check,Option.isSome_iff_exists,Option.bind_eq_some_iff]
  grind

#print axioms check_iff
#print axioms visible_iff
#print axioms verify_iff
end No.EventText.ModuleClassClosed
