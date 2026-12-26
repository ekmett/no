import ModuleClassAssembly
import Foundation

/- Parse the refinement on the entry's layout tokens. Only the caller's
   goal changes for class checking. All sibling declarations, imports,
   opens and the entry's class and instance blocks stay in place. -/
namespace No.RefineSource
open EventText
open ModuleAssembly (Scope bind resolve qualifier)
open ModuleClassAssembly (Assembly State install finish assemble)
open Explicit (Raw)
set_option autoImplicit false

-- These four forms suffice for this fragment of the LF goal. Groups
-- affect precedence, and do not appear in the expression itself.
inductive Expr where
  | name (s : String)
  | app (f x : Expr)
  | linear (a b : Expr)
  | lam (x : String) (body : Expr)

private def identifier (s : String) :=
  match s.splitOn "::" with
  | [x] => LFSyntax.identifier x
  | [m,x] => LFSyntax.identifier m && LFSyntax.constantName x
  | _ => false

-- Read a prefix lambda or a left-associated application followed by
-- an optional linear arrow. A lambda binds to the end of its group.
def expression : Nat → List String → Option (Expr × List String)
  | 0,_ => none
  | n+1,ts => do
    if let x :: "=>" :: rest := ts then
      guard (LFSyntax.identifier x)
      let (body,tail) ← expression n rest
      return (.lam x body,tail)
    let operand : List String → Option (Expr × List String) := fun
      | "(" :: rest => do
        let (term,")" :: tail) ← expression n rest | failure
        return (term,tail)
      | x :: rest => do
        guard (identifier x)
        return (.name x,rest)
      | [] => none
    let (head,rest) ← operand ts
    let mut term := head
    let mut tail := rest
    for _ in [:256] do
      match tail with
      | ")" :: _ | ";" :: _ | [] => return (term,tail)
      | "-o" :: more =>
        let (result,left) ← expression n more
        return (.linear term result,left)
      | _ =>
        let (arg,more) ← operand tail
        term := .app term arg
        tail := more
    failure

def refinement (a b f t x y : String) : Expr :=
  .app (.app (.name "refine") (.linear (.name a) (.name b)))
    (.lam f (.app (.app (.app (.name "eq") (.name t))
      (.app (.name f) (.name x))) (.name y)))

structure Claim where
  members : List String
  name : String
  domain : String
  codomain : String
  binder : String
  carrier : String
  start : String
  finish : String
  body : List String
  parsed : expression 257 body =
    some (refinement domain codomain binder carrier start finish,[";"])

def Claim.tokens (p : Claim) :=
  ["%use","foundation",";"] ++ p.members ++ ["%synth",p.name,":"] ++ p.body

def Claim.lower (p : Claim) (src : ModuleSource.Source) : ModuleSource.Source :=
  { src with entry := { src.entry with tokens := p.members ++
    ["%synth",p.name,":",p.domain,"-o",p.codomain,";"] } }

private def parse (tokens : List String) : Option Claim := do
  let "%use" :: "foundation" :: ";" :: rest := tokens | failure
  let (members,"%synth" :: name :: ":" :: body) := rest.span (· != "%synth") | failure
  let ⟨(term,[";"]),ok⟩ ← (expression 257 body).attach | failure
  match term with
  | .app (.app (.name "refine") (.linear (.name a) (.name b)))
      (.lam f (.app (.app (.app (.name "eq") (.name t))
        (.app (.name g) (.name x))) (.name y))) =>
    if same : g = f then
      return ⟨members,name,a,b,f,t,x,y,body,by subst g; exact ok⟩
    failure
  | _ => failure

-- The predicate's only local reference must be the function in the
-- application. None of the three arguments of eq may denote that binder.
abbrev Claim.fresh (p : Claim) : Prop :=
  LFSyntax.identifier p.binder = true ∧
  p.binder ∉ ["_",p.carrier,p.start,p.finish] ++ Foundation.reserved

abbrev Authority (src : ModuleSource.Source) (p : Claim) (s : Scope) (a : Assembly) : Prop :=
  "%use" ∉ p.members ∧ (∀ u ∈ src.files, "%use" ∉ u.tokens) ∧
    ∀ n ∈ Foundation.reserved, n ∉ p.name :: a.visible ∧ n ∉ s.2.map Prod.snd

structure Request (src : ModuleSource.Source) where
  claim : Claim
  written : src.entry.tokens = claim.tokens
  fresh : claim.fresh
  caller : ModuleSource.Source
  lowered : caller = claim.lower src
  assembly : Assembly
  assembled : assemble caller = some assembly
  state : State
  loaded : src.files.foldlM install {} = some state
  scope : Scope
  bound : bind state.exports src.entry = some scope
  authority : Authority src claim scope assembly
  atom : Nat
  data : DataBlock
  declared : data ∈ assembly.probe.header.data
  head : data.head = .atom atom
  simple : data.params = []
  nullary : ∀ ctor ∈ data.ctors, ctor.2 = .atom atom
  named : assembly.probe.header.atoms[atom]? = some data.name
  goalName : assembly.probe.header.name = claim.name
  goal : assembly.probe.header.target = .arr false .one (.atom atom) (.atom atom)
  start : String
  finish : String
  types : ∀ t ∈ [claim.domain,claim.codomain,claim.carrier],
    resolve scope (qualifier src.entry) t = some data.name
  startName : resolve scope (qualifier src.entry) claim.start = some start
  finishName : resolve scope (qualifier src.entry) claim.finish = some finish
  visible : ∀ n ∈ [data.name,start,finish], n ∈ assembly.visible
  input : Nat
  output : Nat
  left : data.ctors[input]? = some (start,.atom atom)
  right : data.ctors[output]? = some (finish,.atom atom)

variable {src : ModuleSource.Source}
def Request.color (q : Request src) : Raw := (Form.atom q.atom).dataRaw
def Request.x (q : Request src) : Raw := .atom (objectKey (q.data.first + q.input))
def Request.y (q : Request src) : Raw := .atom (objectKey (q.data.first + q.output))

theorem Request.imports (q : Request src) : q.caller.entry.imports = src.entry.imports := by
  rw [q.lowered]; rfl

theorem Request.files (q : Request src) : q.caller.files = src.files := by
  rw [q.lowered]; rfl

def read (src : ModuleSource.Source) : Option (Request src) := do
  let p ← parse src.entry.tokens
  if written : src.entry.tokens = p.tokens then
    if fresh : p.fresh then
      let caller := p.lower src
      let ⟨st,loaded⟩ ← (src.files.foldlM install ({} : State)).attach
      let ⟨s,bound⟩ ← (bind st.exports src.entry).attach
      let ⟨a,done⟩ ← (finish st caller.entry).attach
      have assembled : assemble caller = some a := by
        simp only [assemble,caller,Claim.lower,loaded,Option.bind_eq_bind,Option.bind_some]
        exact done
      if auth : Authority src p s a then
        let h := a.probe.header
        let lookup := resolve s (qualifier src.entry)
        let name ← lookup p.domain
        let i ← h.atoms.idxOf? name
        let ⟨d,member⟩ ← (h.data.find? (·.name == name)).attach
        let ⟨x,hx⟩ ← (lookup p.start).attach
        let ⟨y,hy⟩ ← (lookup p.finish).attach
        let j ← d.ctors.findIdx? (·.1 == x)
        let k ← d.ctors.findIdx? (·.1 == y)
        if valid : d.head = .atom i ∧ d.params = [] ∧ (∀ c ∈ d.ctors, c.2 = .atom i) ∧
            h.atoms[i]? = some d.name ∧ h.name = p.name ∧
            h.target = .arr false .one (.atom i) (.atom i) then
          if names : (∀ t ∈ [p.domain,p.codomain,p.carrier], lookup t = some d.name) ∧
              (∀ n ∈ [d.name,x,y], n ∈ a.visible) ∧
              d.ctors[j]? = some (x,.atom i) ∧ d.ctors[k]? = some (y,.atom i) then
            return by
              obtain ⟨head,simple,nullary,named,label,goal⟩ := valid
              obtain ⟨types,visible,left,right⟩ := names
              exact ⟨p,written,fresh,caller,rfl,a,assembled,st,loaded,s,bound,auth,i,d,
                List.mem_of_find?_eq_some member,head,simple,nullary,named,label,goal,
                x,y,types,hx,hy,visible,j,k,left,right⟩
  failure

-- The surface names in the equation resolve in the original entry
-- scope. The same two constructors occupy the caller's object slots.
theorem Request.origin (q : Request src) :
    let h := q.assembly.probe.header
    let allowed := ModuleAssembly.Allowed q.state.exports src.entry
    (∀ n ∈ [q.claim.domain,q.claim.codomain,q.claim.carrier], allowed n q.data.name) ∧
    allowed q.claim.start q.start ∧ allowed q.claim.finish q.finish ∧
    (∀ n ∈ [q.data.name,q.start,q.finish], ModuleClassAssembly.Visible q.caller n) ∧
    h.objects[q.data.first+q.input]? = some (q.start,.atom q.atom) ∧
    h.objects[q.data.first+q.output]? = some (q.finish,.atom q.atom) ∧
    q.color = .atom q.data.family.id ∧ h.target.dataRaw = Foundation.action q.color := by
  have slots := q.assembly.probe.header.history.slots q.data q.declared
  exact ⟨fun n hit => ModuleAssembly.resolved q.bound (q.types n hit),
    ModuleAssembly.resolved q.bound q.startName,
    ModuleAssembly.resolved q.bound q.finishName,
    fun n hit => ModuleClassAssembly.assembled q.assembled n (q.visible n hit),
    slots.ctorAt q.left,slots.ctorAt q.right,
    by rw [Request.color,← q.head]; exact q.data.checkedCase.1,
    by rw [q.goal]; rfl⟩

-- Grouping the arrow, lambda, applied head and result preserves the
-- same two constructor positions. A different head is not the binder.
#guard Id.run do
  let code := "%use foundation\n%data lamp : type where\n  on : lamp\n  off : lamp\n" ++
    "%class switch a where\n  flip : a -o a\n%instance switch lamp where\n  flip x = x\n" ++
    "%synth test : "
  let endpoints := fun body => do
    let entry ← (ModuleSource.parse none (code ++ body)).toOption
    let q ← read ⟨[],entry⟩
    return (q.start,q.finish)
  let simple := "refine (lamp -o lamp) (f => eq lamp (f on) off)"
  let grouped := "(refine ((lamp) -o lamp)) ((g => ((eq lamp) ((g) on) (off))))"
  return endpoints simple == some ("on","off") && endpoints grouped == endpoints simple &&
    (endpoints "refine (lamp -o lamp) (f => eq lamp (flip on) off)").isNone &&
    (endpoints "refine (lamp -o lamp) (on => eq lamp (on on) off)").isNone

#print axioms read
#print axioms Request.origin
end No.RefineSource
