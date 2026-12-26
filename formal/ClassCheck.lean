import DefinitionCheck
import ClassGraph
import ClassShape

/- A closed class application has two hidden arguments. Check their
   identity on the actual caller after decoding it, including underneath
   binders. Only the registered method may consume the private instance.
   The source and graph readers check the generated definitions separately. -/
namespace No.EventText.Classes
open Index IndexEvents IndexPositive
open Explicit (Raw)

-- Method slots are globals. Their indices in an annotated proof include
-- the intervening object binders, even when a local shadows a method.
def Selected (r : Registration) (depth method carrier evidence : Nat) : Prop :=
  (∃ m ∈ r.methods, method = depth + m.1) ∧
  (r.instances.lookup carrier).map (fun e => depth + e.1) = some evidence

instance (r : Registration) (i m c d : Nat) : Decidable (Selected r i m c d) := by
  unfold Selected
  infer_instance

-- Globals before the dictionary are ordinary data declarations. A
-- method and its two hidden arguments must occur as one application.
-- This fragment needs no general type instantiation in the caller.
inductive Coherent (r : Registration) : Nat → Proof → Prop where
  | atom : i < n + r.block.first → Coherent r n (.localVar i)
  | method : Selected r n m c d →
      Coherent r n (.app .many a (.atTy b (.base (.atom c)) (.localVar m)) (.localVar d))
  | lam : Coherent r (n+1) t → Coherent r n (.lam q t)
  | app : Coherent r n f → Coherent r n x → Coherent r n (.app q a f x)
  | pair : Coherent r n x → Coherent r n y → Coherent r n (.pair x y)
  | fst : Coherent r n x → Coherent r n (.fst b x)
  | snd : Coherent r n x → Coherent r n (.snd a x)

private def coherent (r : Registration) (n : Nat) :
    (e : Proof) → Option (PLift (Coherent r n e))
  | .localVar i => if h : i < n + r.block.first then some ⟨.atom h⟩ else none
  | .app .many _ (.atTy _ (.base (.atom c)) (.localVar m)) (.localVar d) =>
    if h : Selected r n m c d then some ⟨.method h⟩ else none
  | .lam _ t => return ⟨.lam (← coherent r (n+1) t).down⟩
  | .app _ _ f x => return ⟨.app (← coherent r n f).down (← coherent r n x).down⟩
  | .pair x y => return ⟨.pair (← coherent r n x).down (← coherent r n y).down⟩
  | .fst _ x => return ⟨.fst (← coherent r n x).down⟩
  | .snd _ x => return ⟨.snd (← coherent r n x).down⟩
  | _ => none

-- The generated definitions have an LF expression fixed by the source.
-- Recover the term on that very edge, then check its type and resource
-- flow in the strict declaration prefix.
structure Body (s : Statement) (entry : Nat × Raw) (site : BodySite) where
  target : Ty
  term : Fragment s.graph [] site.body
  slot : entry.1 = site.slot
  edge : 0 < site.body ∧ site.body < site.node
  bound : s.graph.code site.node = some (.global entry.1)
  raw : s.graph.expand 256 site.body = some entry.2
  declared : s.declarations[entry.1]? = some target
  annotated : annotate s.graph 256 [] [] (s.declarations.take entry.1) site.body (some target) = some term
  verified : Index.verify (s.globals.take entry.1) (normal target) term.term

private def body (s : Statement) (entry : Nat × Raw) (site : BodySite) :
    Option (Body s entry site) := do
  if found : entry.1 = site.slot ∧ 0 < site.body ∧ site.body < site.node then
    if edge : s.graph.code site.node = some (.global entry.1) ∧
        s.graph.expand 256 site.body = some entry.2 then
      match h : s.declarations[entry.1]? with
      | none => failure
      | some target =>
        match ht : annotate s.graph 256 [] [] (s.declarations.take entry.1) site.body (some target) with
        | none => failure
        | some term =>
          if valid : Index.verify (s.globals.take entry.1) (normal target) term.term then
            return ⟨target,term,found.1,found.2,edge.1,edge.2,h,ht,valid⟩
  failure

def Registration.entries (r : Registration) := r.methods ++ r.instances.map Prod.snd

-- The prefix consists of data declarations, including the generated
-- dictionary constructor. The unpacker is its own derived rule. Every
-- remaining slot needs a definition on the original graph.
structure Checked (r : Registration) (s : Statement) (sites : List BodySite) where
  caller : Program s
  read : program s = some caller
  verified : Index.verify s.globals s.goal caller.term
  canonical : Coherent r 0 caller.term
  methods : r.methods ≠ []
  keys : (r.instances.map Prod.fst).Nodup
  leading : dataBefore r.header r.unpack
  order : r.entries.map Prod.fst = List.range' (r.unpack+1) r.entries.length
  extent : r.unpack + 1 + r.entries.length = r.header.objects.length
  count : r.entries.length = sites.length
  bodies : ∀ e ∈ r.entries.zip (DefinitionChain.ordered sites), Nonempty (Body s e.1 e.2)

private def checkViews (r : Registration) (s : Statement) (sites : List BodySite) :
    Option (Checked r s sites) := do
  if shape : r.methods ≠ [] ∧ (r.instances.map Prod.fst).Nodup ∧ dataBefore r.header r.unpack then
    if order : r.entries.map Prod.fst = List.range' (r.unpack+1) r.entries.length ∧
        r.unpack + 1 + r.entries.length = r.header.objects.length ∧
        r.entries.length = sites.length then
      let entries := r.entries.zip (DefinitionChain.ordered sites)
      if bodies : entries.all (fun e => (body s e.1 e.2).isSome) then
        match parsed : program s with
        | none => failure
        | some caller =>
          let selected ← coherent r 0 caller.term
          if valid : Index.verify s.globals s.goal caller.term then
            return ⟨caller,parsed,valid,selected.down,shape.1,shape.2.1,shape.2.2,order.1,
              order.2.1,order.2.2,
              fun e mem => by
                obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp bodies e mem)
                exact ⟨w⟩⟩
  failure

-- Filtering on reachable declaration names is safe only for method
-- accessors. The class and every instance keep the whole field bundle.
def selected (dag : String) : Option (List String) := do
  let rows ← tableBody "NO-LF-1" dag 262144
  return rows.filterMap fun row =>
    match row.splitOn " " with
    | ["def",name,_,_] => some name
    | _ => none

-- This proof-relevant result keeps the registration and the Program
-- decoded from the same graph. It introduces no new evidence format.
structure View (r : Registration) (g : Graph) (sites : List BodySite) where
  state : Statement
  graph : state.graph = g
  profile : IndexEvents.model r.header g = some state
  unpack : validUnpack r.header r.block r.unpack
  checked : Checked r state sites

def view (r : Registration) (g : Graph) (sites : List BodySite) :
    Option (View r g sites) := do
  if ok : validUnpack r.header r.block r.unpack then
    match built : IndexEvents.model r.header g with
    | none => failure
    | some s =>
      have same : s.graph = g := by
        simp [IndexEvents.model,Option.bind_eq_some_iff] at built
        obtain ⟨_,_,_,rfl⟩ := built
        rfl
      return ⟨s,same,built,ok,← checkViews r s sites⟩
  failure

def check (src dag : String) : Option Ty := do
  let probe ← read src
  let r ← lower probe (← selected dag)
  let (g,sites) ← readGraph r dag
  return (← view r g sites).state.goal

end No.EventText.Classes

namespace No.EventText.Closed

-- Keep the original source reader intact. The additional reader
-- requires a class with an explicit instance and an actual accessor.
def check (src dag : String) :=
  DefinitionChain.check src dag <|> Classes.check src dag

def file (path text dag : String) : Option Index.Ty := do
  check (← (Literate.source path text).toOption) dag

theorem file_iff {path text dag : String} {t : Index.Ty} : file path text dag = some t ↔
    ∃ src, Literate.source path text = .ok src ∧
      (DefinitionChain.check src dag = some t ∨
        (DefinitionChain.check src dag = none ∧ Classes.check src dag = some t)) := by
  unfold file
  cases Literate.source path text with
  | error => simp [Except.toOption]
  | ok src =>
    cases h : DefinitionChain.check src dag <;> simp [Except.toOption,check,h]

#print axioms file_iff
end No.EventText.Closed
