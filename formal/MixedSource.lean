import RefineSource
import ModuleClassDeclarations

/- A single lexical claim and a pair of visible, finite enumeration
   types. Positions are relative to the declaring type. The samples
   carry their actual object keys in the shared source signature. -/
namespace No.MixedSource
set_option autoImplicit false
open EventText
open ModuleAssembly (Scope bind qualifier resolve)
open RefineSource (Draft Expr equation)
open ModuleClassAssembly.Grouped (Assembly State install assemble finish)
open Foundation (Samples)
open Explicit (Raw)

variable {src : ModuleSource.Source}

-- A previously assembled unary source can enter this reader only
-- with two different endpoint types and all its declarations checked.
inductive Prior (d : Draft src) : Prop where
  | ordered : RefineSource.frame d = none → Prior d
  | distinct {f : RefineSource.Frame d} {a b : Nat} :
      RefineSource.frame d = some f → f.request = none →
      f.assembly.probe.header.target = .arr false .one (.atom a) (.atom b) → a ≠ b →
      (ModuleClassDeclarations.prepare f.assembly.probe).isSome → Prior d

structure Enum (h : Header) (scope : Scope) (pre written : String) (visible : List String) where
  atom : Nat
  data : DataBlock
  declared : data ∈ h.data
  head : data.head = .atom atom
  simple : data.params = []
  nullary : ∀ ctor ∈ data.ctors, ctor.2 = .atom atom
  named : h.atoms[atom]? = some data.name
  resolved : resolve scope pre written = some data.name
  available : data.name ∈ visible

structure Goal (src : ModuleSource.Source) where
  draft : Draft src
  prior : Prior draft
  assembly : Assembly
  assembled : assemble (draft.claim.lower src) = some assembly
  state : State
  loaded : src.files.foldlM install {} = some state
  scope : Scope
  bound : bind state.exports src.entry = some scope
  authority : RefineSource.LibraryNames src draft.claim.members draft.claim.name scope assembly.visible
  input : Enum assembly.bundle.header scope (qualifier src.entry) draft.claim.domain assembly.visible
  output : Enum assembly.bundle.header scope (qualifier src.entry) draft.claim.codomain assembly.visible
  goalName : assembly.bundle.header.name = draft.claim.name
  goal : assembly.bundle.header.target = .arr false .one (.atom input.atom) (.atom output.atom)

structure Endpoint (g : Goal src) (d : DataBlock) (k : Nat) (written label : String)
    (i : Nat) : Prop where
  resolved : resolve g.scope (qualifier src.entry) written = some label
  visible : label ∈ g.assembly.visible
  slot : d.ctors[i]? = some (label,.atom k)

inductive Observed (g : Goal src) : Expr → Samples Nat → Prop where
  | leaf {t x y a b : String} {i j : Nat} :
      g.draft.claim.binder ∉ [t,x,y] →
      resolve g.scope (qualifier src.entry) t = some g.output.data.name →
      Endpoint g g.input.data g.input.atom x a i →
      Endpoint g g.output.data g.output.atom y b j →
      Observed g (equation g.draft.claim.binder t x y)
        (.leaf (objectKey (g.input.data.first+i)) (objectKey (g.output.data.first+j)))
  | both {l r s t} : Observed g l s → Observed g r t → Observed g (.both l r) (.both s t)

structure Request (src : ModuleSource.Source) extends Goal src where
  keys : Samples Nat
  observations : Observed toGoal draft.claim.predicate keys
  depth : keys.depth ≤ 256

def Request.domain (q : Request src) : Raw := .atom q.input.data.family.id
def Request.codomain (q : Request src) : Raw := .atom q.output.data.family.id
def Request.points (q : Request src) := q.keys.map Raw.atom

private def enumeration (h : Header) {scope visible}
    (idx : RefineSource.Access src scope visible) (written : String) :
    Option (Enum h scope (qualifier src.entry) written visible) := do
  let ⟨name,found⟩ ← (idx.find written).attach
  let i ← h.atoms.idxOf? name
  let ⟨d,member⟩ ← (h.data.find? (·.name == name)).attach
  if ok : d.head = .atom i ∧ d.params = [] ∧ (∀ c ∈ d.ctors, c.2 = .atom i) ∧
      h.atoms[i]? = some d.name ∧ name = d.name ∧ idx.admits name = true then
    let ⟨head,simple,nullary,named,eq,seen⟩ := ok
    return ⟨i,d,List.mem_of_find?_eq_some member,head,simple,nullary,named,
      (idx.resolved written).symm.trans (found.trans (congrArg some eq)),eq ▸ (idx.allowed _).mp seen⟩
  failure

private def samples (g : Goal src)
    (idx : RefineSource.Access src g.scope g.assembly.visible) :=
  let fromTable := RefineSource.positions g.input.data
  let toTable := RefineSource.positions g.output.data
  RefineSource.observations (P := Observed g) g.draft.claim.binder (fun t x y fresh => do
    if carrier : idx.find t = some g.output.data.name then
      let ⟨i,hx⟩ ← idx.endpoint fromTable g.input.atom x
      let ⟨j,hy⟩ ← idx.endpoint toTable g.output.atom y
      return ⟨(objectKey (g.input.data.first+i),objectKey (g.output.data.first+j)),by
        obtain ⟨_,a,b,c⟩ := hx
        obtain ⟨_,u,v,w⟩ := hy
        exact .leaf fresh ((idx.resolved t).symm.trans carrier) ⟨a,b,c⟩ ⟨u,v,w⟩⟩
    failure) Observed.both

def read (d : Draft src) (prior : Prior d) : Option (Request src) := do
  let ⟨st,loaded⟩ ← (src.files.foldlM install ({} : State)).attach
  let ⟨s,bound⟩ ← (bind st.exports src.entry).attach
  let ⟨a,done⟩ ← (finish st (d.claim.lower src).entry).attach
  have assembled : assemble (d.claim.lower src) = some a := by
    simp only [assemble,RefineSource.Claim.lower,loaded,Option.bind_eq_bind,Option.bind_some]
    exact done
  if auth : RefineSource.LibraryNames src d.claim.members d.claim.name s a.visible then
    let h := a.bundle.header
    let idx := RefineSource.access src s a.visible
    let x ← enumeration h idx d.claim.domain
    let y ← enumeration h idx d.claim.codomain
    if goal : h.name = d.claim.name ∧ h.target = .arr false .one (.atom x.atom) (.atom y.atom) then
      let g : Goal src := ⟨d,prior,a,assembled,st,loaded,s,bound,auth,x,y,goal.1,goal.2⟩
      let ⟨keys,ok⟩ ← samples g idx 256 d.claim.predicate
      return ⟨g,keys,ok.1,ok.2⟩
  failure

-- The earlier source reader retains priority. In particular no failure
-- in graph checking or evaluation can change the selected signature.
def select (src : ModuleSource.Source) :
    Option (RefineSource.Request src ⊕ Request src) := do
  let d ← RefineSource.draft src
  match built : RefineSource.frame d with
  | none => return .inr (← read d (.ordered built))
  | some fr =>
    match parsed : fr.request with
    | some q => return .inl q
    | none =>
      match form : fr.assembly.probe.header.target with
      | .arr false .one (.atom x) (.atom y) => do
        if ok : x ≠ y ∧ (ModuleClassDeclarations.prepare fr.assembly.probe).isSome then
          return .inr (← read d (.distinct built parsed form ok.1 ok.2))
        failure
      | _ => failure

theorem prior_iff {q} : select src = some (.inl q) ↔ RefineSource.read src = some q := by
  unfold select RefineSource.read
  cases RefineSource.draft src with
  | none => simp
  | some d =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i miss
      simp [miss,Option.bind_eq_some_iff]
    · rename_i fr built
      conv => rhs; rw [built,Option.bind_some]
      split
      · rename_i parsed
        simp [parsed]
      · rename_i parsed
        conv => rhs; rw [parsed]
        split <;> simp
        split <;> simp [Option.bind_eq_some_iff]

#print axioms prior_iff
#print axioms read
end No.MixedSource
