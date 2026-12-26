import ClassBundle
import RawPreflight

/- Add unary classes to one data registry in declaration order. Helper
   inference uses the lexical telescope of the source. Its resolved
   calls then receive the corresponding evidence, in declaration order. -/
namespace No.EventText.Classes.Grouped
set_option autoImplicit false
open Explicit (Raw)
open EventText.CoreReduct (visit)

structure Scope where
  names : Std.HashMap String Nat := ∅
  labels : Array (String × Form) := #[]
  slots : Array (Nat × List Nat) := #[]

def Scope.add (s : Scope) (head : String × Form) (slot : Nat) (keys : List Nat) : Option Scope := do
  guard (!s.names.contains head.1)
  return ⟨s.names.insert head.1 s.labels.size,s.labels.push head,s.slots.push (slot,keys)⟩

-- The type binder is outside all the dictionaries, and the first
-- written dictionary is the outermost of their object binders.
def constrained (keys : List Nat) (result : Form) :=
  Form.all true (keys.zipIdx.foldr (fun e rest =>
    .arr true .many (.tyArg (.head (e.1/3)) (.bound e.2)) rest)
    (result.lift keys.length 0))

def provide (keys : List Nat) (depth slot : Nat) (needs : List Nat) : Option Raw := do
  let args ← needs.mapM fun key => do
    let i ← keys.idxOf? key
    return Raw.var (depth + keys.length - (i+1))
  return Eliminators.apps (.atom (objectKey slot)) (.var (depth + keys.length) :: args)

-- A reference in the source inference term is a dense index in scope,
-- independent of the generated dictionary and case slots.
def expand (scope : Scope) (keys : List Nat) (depth : Nat) :
    Raw → Nat → Option (Raw × Nat)
  | .var i,n+1 => do
    guard (i < depth)
    return (.var i,n)
  | .app (.app (.atom k) (.var a)) (.var d),left => do
    let i := k/3
    guard (k = objectKey i ∧ a = depth+1 ∧ d = depth)
    let (slot,needs) ← scope.slots[i]?
    let cost := 3 + 2*needs.length
    guard (cost ≤ left)
    return (← provide keys depth slot needs,left-cost)
  | .app f x,n+1 => do
    let (fn,m) ← expand scope keys depth f n
    let (arg,l) ← expand scope keys depth x m
    return (.app fn arg,l)
  | _,_ => none

def helper (fuel : Nat) (scope : Scope) (keys : List Nat) (h : Helper) : Option Entry := do
  let symbolic ← helperBody scope.names 0 h
  let depth := h.rhs.args.length
  let n := 1 + keys.length + depth
  guard (n < 256 ∧ n < fuel)
  let (e,_) ← expand scope keys depth symbolic (fuel-n)
  let _ ← Helper.determine 0 scope.labels h symbolic
  return ((h.name,constrained keys h.result),closeLams n e)

structure ClassSlot where
  decl : ClassDecl
  block : Block

structure State where
  registry : Registry
  families : Families
  byName : Std.HashMap String ClassSlot := ∅
  scope : Scope := {}
  blocks : List Block := []
  evidence : List Evidence := []
  actions : List Action := []
  -- Share the source reader’s remaining type nodes across all generated
  -- constructor, case and unpacker types. Bodies have a separate common limit.
  budget : Nat
  fuel : Nat := 32768

private def charge (e : Entry) (fuel : Nat) : Option Nat :=
  visit e.2 fuel

def install (s : State) (d : ClassDecl) : Option State := do
  guard (d.helpers.isEmpty && !s.byName.contains d.name)
  let first := s.registry.objects.length
  let unpack := first + 2
  guard (unpack + 1 + d.methods.length ≤ 4096)
  let fields ← bundle Form.both (d.methods.map Prod.snd)
  let block ← makeBlockAt d.name first s.families.length fields
  let reg ← s.registry.install block
  let getters := accessorsAt block.head d.methods unpack
  let ty := unpackTy block.head fields
  let mut n ← remaining 256 block.caseType s.budget
  n ← remaining 256 (ctorTy block.head fields) n
  n ← remaining 256 ty n
  let mut fuel := s.fuel
  let mut scope := s.scope
  for e in getters, m in d.methods.zipIdx (unpack+1) do
    scope ← scope.add m.1 m.2 [block.family.id]
    fuel ← charge e fuel
  let methods := (getters.zipIdx (unpack+1)).map fun e => (e.2,e.1.2)
  let info : Block := ⟨d.name,block,unpack,methods⟩
  let registry := extend reg (("@class::unpack::" ++ d.name,ty)::getters.map Prod.fst)
  return {s with
    registry,scope,blocks := info::s.blocks,budget := n,fuel,
    byName := s.byName.insert d.name ⟨d,info⟩, families := (d.name,[.ty])::s.families}

-- Ordinary objects receive their canonical slots in data order. A
-- provider may refer only to the prefix already read at its own site.
-- Compare the complete lowered term, including each case handler.
def checkedDictionary (head : Form) (first : Nat) (h : Header) (decl : ClassDecl)
    (p : Provider) : Option (Nat × Entry) := do
  let atHeader := fun header => dictionaryAt head first
    ⟨header,decl.name,decl.param,decl.methods,[],[]⟩ p.inst
  let e ← atHeader (p.context.header "" (.atom 0))
  guard (atHeader h = some e)
  return e

theorem checkedDictionary_ok {head first h decl p result}
    (ok : checkedDictionary head first h decl p = some result) :
    dictionaryAt head first ⟨h,decl.name,decl.param,decl.methods,[],[]⟩ p.inst = some result ∧
    dictionaryAt head first ⟨p.context.header "" (.atom 0),decl.name,decl.param,decl.methods,[],[]⟩
      p.inst = some result := by
  simp [checkedDictionary,guard,Option.bind_eq_some_iff] at ok
  exact ok.symm

#print axioms checkedDictionary_ok

def bindInstance (h : Header) (s : State) (provider : Provider) : Option State := do
  let slot := s.registry.objects.length
  guard (slot < 4096)
  let b ← s.byName[provider.owner]?
  let d := b.block.block
  let (k,e) ← checkedDictionary d.head d.first h b.decl provider
  let fuel ← charge e s.fuel
  return {s with
    registry := s.registry.declare e.1.1 e.1.2, fuel,
    evidence := ⟨b.block.key,k,slot,e.2⟩ :: s.evidence}

def bindHelper (s : State) (g : Given) : Option State := do
  let slot := s.registry.objects.length
  guard (slot < 4096 ∧ g.owners.length < 256)
  let keys ← g.owners.mapM fun owner => return (← s.byName[owner]?).block.key
  guard (keys ≠ [] ∧ keys.Nodup)
  let e ← helper s.fuel s.scope keys g.helper
  let fuel ← charge e s.fuel
  let scope ← s.scope.add (g.helper.name,g.helper.result) slot keys
  return {s with
    registry := s.registry.declare e.1.1 e.1.2, fuel,scope,
    actions := ⟨slot,e.2,keys⟩ :: s.actions}

def finish (h : Header) (s : State) : Bundle :=
  let r := s.registry
  let header : Header := ⟨h.atoms,s.families.reverse,r.objects.reverse,
    h.name,h.target,r.blocks.reverse,r.history⟩
  ⟨header,h.objects.length,s.blocks.reverse,s.actions.reverse,s.evidence.reverse⟩

-- One declaration stream for plain files and resolved imports. Allocate
-- a slot only at the declaration, never at an occurrence in the caller.
inductive Decl where
  | operation (d : ClassDecl)
  | instanceRow (p : Provider)
  | helperRow (g : Given)

def step (h : Header) (s : State) : Decl → Option State
  | .operation d => install s d
  | .instanceRow p => bindInstance h s p
  | .helperRow g => bindHelper s g

def register (h : Header) (budget : Nat) (decls : List Decl) : Option Bundle := do
  let start ← prefixRegistry h
  let last ← decls.foldlM (step h) ⟨start,h.families.reverse,∅,{},[],[],[],budget,32768⟩
  let b := finish h last
  let _ ← ClassDispatch.Catalog.make b.first b.calls b.providers
  return b

#print axioms register
end No.EventText.Classes.Grouped
