import DefinitionCheck
import ClassGraph
import ClassShape

/- A closed class application has two hidden arguments. Check their
   identity on the actual caller after decoding it, including underneath
   binders. Only registered methods and helpers take private evidence.
   The source and graph readers check the generated definitions separately. -/
namespace No.EventText.Classes
open Index IndexEvents IndexPositive
open Explicit (Raw)

-- Method slots are globals. Their indices in an annotated proof include
-- the intervening object binders, even when a local shadows a method.
def Selects (r : Registration) (targets : List (Nat × Raw)) (depth method carrier evidence : Nat) : Prop :=
  (∃ m ∈ targets, method = depth + m.1) ∧
  (r.instances.lookup carrier).map (fun e => depth + e.1) = some evidence

instance (r targets i m c d) : Decidable (Selects r targets i m c d) := by
  unfold Selects
  infer_instance

abbrev Selected (r : Registration) := Selects r r.methods
abbrev Called (r : Registration) := Selects r r.helpers

-- Globals before the dictionary are ordinary data declarations. A
-- method and its two hidden arguments must occur as one application.
-- This fragment needs no general type instantiation in the caller.
inductive Coherent (r : Registration) : Nat → Proof → Prop where
  | atom : i < n + r.block.first → Coherent r n (.localVar i)
  | method : Selected r n m c d →
      Coherent r n (.app .many a (.atTy b (.base (.atom c)) (.localVar m)) (.localVar d))
  | helper : Called r n m c d →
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
    if h : Selected r n m c d then some ⟨.method h⟩
    else if h : Called r n m c d then some ⟨.helper h⟩ else none
  | .lam _ t => return ⟨.lam (← coherent r (n+1) t).down⟩
  | .app _ _ f x => return ⟨.app (← coherent r n f).down (← coherent r n x).down⟩
  | .pair x y => return ⟨.pair (← coherent r n x).down (← coherent r n y).down⟩
  | .fst _ x => return ⟨.fst (← coherent r n x).down⟩
  | .snd _ x => return ⟨.snd (← coherent r n x).down⟩
  | _ => none

-- Independently check every local call against its exact raw binders.
-- Visible operands are below the dictionary. Only a previous method
-- or helper receives the erased carrier and that dictionary, in order.
inductive Local (first stop : Nat) : Nat → Raw → Prop where
  | arg : i < n → Local first stop n (.var i)
  | call : first ≤ j → j < stop →
      Local first stop n (.app (.app (.atom (objectKey j)) (.var (n+1))) (.var n))
  | app : Local first stop n f → Local first stop n x → Local first stop n (.app f x)
  | lam : Local first stop (n+1) x → Local first stop n (.lam x)

private def localCalls (first stop n : Nat) :
    (e : Raw) → Option (PLift (Local first stop n e))
  | .var i => if h : i < n then some ⟨.arg h⟩ else none
  | .app (.app (.atom key) (.var a)) (.var d) =>
    let j := key/3
    if h : key = objectKey j ∧ a = n+1 ∧ d = n ∧ first ≤ j ∧ j < stop then
      some ⟨by rw [h.1,h.2.1,h.2.2.1]; exact .call h.2.2.2.1 h.2.2.2.2⟩
    else none
  | .app f x => return ⟨.app (← localCalls first stop n f).down (← localCalls first stop n x).down⟩
  | .lam x => return ⟨.lam (← localCalls first stop (n+1) x).down⟩
  | _ => none

def Forwarded (r : Registration) (e : Nat × Raw) : Prop :=
  ∃ t, e.2 = .lam (.lam t) ∧ Local (r.unpack+1) e.1 0 t

private def forward (r : Registration) (e : Nat × Raw) : Option (PLift (Forwarded r e)) := do
  match h : e.2 with
  | .lam (.lam t) => return ⟨t,h,(← localCalls (r.unpack+1) e.1 0 t).down⟩
  | _ => failure

export No.EventText (sourceGraph)

-- Getters and helpers begin with a type binder. Move the weakening
-- outside the loop over bodies, still cutting the table at each slot.
-- All other shapes enter the original reader with its full fuel.
private def annotateAt (ds raised : List Ty) (i : Nat) (g : Graph) (k : Nat) (a : Ty) :
    Option (Fragment g [] k) := do
  if let .allTy b := a then
    match h : g.code k with
    | some (.lam j) =>
      let t ← annotate g 255 [.typeVar] [] (raised.take i) j (some b)
      return ⟨a,.introTy t.term,.introTy h t.source⟩
    | _ => pure ()
  annotate g 256 [] [] (ds.take i) k (some a)

private theorem annotateAt_eq (ds : List Ty) (i : Nat) (g : Graph) (k : Nat) (a : Ty) :
    annotateAt ds (ds.map weakenTy) i g k a =
      annotate g 256 [] [] (ds.take i) k (some a) := by
  unfold annotateAt
  split
  · split
    · rename_i h
      conv => rhs; rw [annotate]
      split <;> rename_i hit <;> rw [h] at hit <;> cases hit
      simp only [List.map_take]
    · rfl
  · rfl

-- Only a successful whole-table scope check discharges the prefix
-- test. The signature has one unrestricted proof grade per declaration,
-- so its suffix of the right length also represents this prefix.
private def validAt (ds raised : List Ty) (closed : Bool) (grades : Grades)
    (size i : Nat) (a : Ty) (e : Proof) : Bool :=
  (closed || (ds.take i).all (Ty.fits 0)) && a.fits 0 && e.fits 0 &&
    (match a,e with
     | .allTy b,.introTy t => Index.check (raised.take i) b t
     | _,_ => Index.check (ds.take i) a e) &&
    decide (Usage.run (e.flow (grades.drop (size-i))) [] = some [])

private theorem validAt_eq (ds : List Ty) (i : Nat) (a : Ty) (e : Proof) :
    validAt ds (ds.map weakenTy) (ds.all (Ty.fits 0)) (Index.signature ds)
      ds.length i a e = Index.verify (ds.take i) a e := by
  have grades : (Index.signature ds).drop (ds.length-i) = Index.signature (ds.take i) := by
    simp [Index.signature,List.map_const',List.drop_replicate]
    congr 1
    omega
  have fits : (ds.all (Ty.fits 0) || (ds.take i).all (Ty.fits 0)) =
      (ds.take i).all (Ty.fits 0) := by
    cases h : ds.all (Ty.fits 0)
    · rfl
    exact (List.all_eq_true.mpr fun _ m => List.all_eq_true.mp h _ (List.mem_of_mem_take m)).symm
  simp only [validAt,grades,fits,Index.verify]
  split
  · rw [Index.check,List.map_take]
  · rfl

#print axioms annotateAt_eq
#print axioms validAt_eq

-- Use exactly the same verification for source and graph occurrences.
-- The expansion check makes the temporary indexing untrusted.
structure EntryDefinition (declarations : List Ty) (entry : Nat × Raw) (g : Graph) (atNode : Nat) where
  target : Ty
  term : Fragment g [] atNode
  raw : g.expand 256 atNode = some entry.2
  declared : declarations[entry.1]? = some target
  annotated : annotate g 256 [] [] (declarations.take entry.1) atNode (some target) = some term
  verified : Index.verify ((declarations.map normal).take entry.1) (normal target) term.term

-- Capture the shared tables once for both reached and omitted bodies.
structure Reader (ds : List Ty) where
  definition : (entry : Nat × Raw) → (g : Graph) → (k : Nat) → Option (EntryDefinition ds entry g k)

def reader (ds : List Ty) : Reader ds :=
  let annotateBody := annotateAt ds (ds.map weakenTy)
  let globals := ds.map normal
  let verifyBody := validAt globals (globals.map weakenTy) (globals.all (Ty.fits 0))
    (Index.signature globals) globals.length
  ⟨fun entry g k => do
    if raw : g.expand 256 k = some entry.2 then
      match h : ds[entry.1]? with
      | none => failure
      | some target =>
        match ht : annotateBody entry.1 g k target with
        | none => failure
        | some term =>
          if valid : verifyBody entry.1 (normal target) term.term then
            return ⟨target,term,raw,h,(annotateAt_eq ..).symm.trans ht,
              (validAt_eq ..).symm.trans valid⟩
    failure⟩

-- Every witness of the original equations is returned unchanged.
theorem reader_complete {ds e g k} (b : EntryDefinition ds e g k) :
    (reader ds).definition e g k = some b := by
  have ha := (annotateAt_eq ds e.1 g k b.target).trans b.annotated
  have hv := (validAt_eq (ds.map normal) e.1 (normal b.target) b.term.term).trans b.verified
  simp only [reader,dif_pos b.raw]
  split <;> rename_i hit <;> rw [b.declared] at hit <;> cases hit
  split <;> rename_i hit <;> rw [ha] at hit <;> cases hit
  simp only [dif_pos hv]
  rfl

#print axioms reader_complete

abbrev Definition (s : Statement) := EntryDefinition s.declarations

structure Body (s : Statement) (entry : Nat × Raw) (site : BodySite)
    extends toDefinition : Definition s entry s.graph site.body where
  slot : entry.1 = site.slot
  edge : 0 < site.body ∧ site.body < site.node
  bound : s.graph.code site.node = some (.global entry.1)

private def body (s : Statement) (read : Reader s.declarations) (entry : Nat × Raw) (site : BodySite) :
    Option (Body s entry site) := do
  if found : entry.1 = site.slot ∧ 0 < site.body ∧ site.body < site.node then
    if edge : s.graph.code site.node = some (.global entry.1) then
      return ⟨← read.definition entry s.graph site.body,found.1,found.2,edge⟩
  failure

structure SourceEntry (r : Registration) (declarations : List Ty) (entry : Nat × Raw) where
  graph : Graph
  indexed : sourceGraph r.header entry.2 = some graph
  checked : EntryDefinition declarations entry graph graph.root

abbrev Unused (r : Registration) (s : Statement) := SourceEntry r s.declarations

def sourceEntry (r : Registration) {ds : List Ty} (read : Reader ds) (entry : Nat × Raw) :
    Option (SourceEntry r ds entry) := do
  match indexed : sourceGraph r.header entry.2 with
  | none => failure
  | some g => return ⟨g,indexed,← read.definition entry g g.root⟩

def Registration.entries (r : Registration) := r.methods ++ r.helpers ++ r.instances.map Prod.snd

-- Presence is determined by actual declaration sites. Keep every
-- source slot in the typing context, including gaps in the graph.
def Registration.reached (r : Registration) (sites : List BodySite) : Registration :=
  let live := Std.HashSet.ofList (sites.map BodySite.slot)
  { r with
    methods := r.methods.filter (fun e => live.contains e.1)
    helpers := r.helpers.filter (fun e => live.contains e.1)
    instances := r.instances.filter (fun e => live.contains e.2.1) }

def Registration.omitted (r : Registration) (sites : List BodySite) : List (Nat × Raw) :=
  let live := Std.HashSet.ofList (sites.map BodySite.slot)
  r.entries.filter (fun e => !live.contains e.1)

-- The data prefix, registration order and helper calls are properties
-- of the declarations alone. Both readers require them in full.
structure Layout (r : Registration) : Prop where
  keys : (r.instances.map Prod.fst).Nodup
  leading : dataBefore r.header r.unpack
  order : r.entries.map Prod.fst = List.range' (r.unpack+1) r.entries.length
  extent : r.unpack + 1 + r.entries.length = r.header.objects.length
  helpers : ∀ e ∈ r.helpers, Forwarded r e

-- All reached definitions require original sites. Only unreached
-- declarations may use the separate source check.
structure Checked (r : Registration) (s : Statement) (sites : List BodySite)
    extends Layout r where
  caller : Program s
  read : program s = some caller
  verified : Index.verify s.globals s.goal caller.term
  canonical : Coherent (r.reached sites) 0 caller.term
  methods : (r.reached sites).methods ≠ []
  count : (r.reached sites).entries.length = sites.length
  bodies : ∀ e ∈ (r.reached sites).entries.zip (DefinitionChain.ordered sites), Nonempty (Body s e.1 e.2)
  others : ∀ e ∈ r.omitted sites, Nonempty (Unused r s e)

def each {α : Type} {β : α → Type} (xs : List α) (f : (x : α) → Option (β x)) :
    Option (PLift (∀ x ∈ xs, Nonempty (β x))) :=
  if h : xs.all (fun x => (f x).isSome) then
    some ⟨fun x hx => by
      obtain ⟨y,_⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h x hx)
      exact ⟨y⟩⟩
  else none

def checkLayout (r : Registration) : Option (PLift (Layout r)) := do
  if shape : (r.instances.map Prod.fst).Nodup ∧ dataBefore r.header r.unpack then
    if order : r.entries.map Prod.fst = List.range' (r.unpack+1) r.entries.length ∧
        r.unpack + 1 + r.entries.length = r.header.objects.length then
      let helpers ← each r.helpers (forward r)
      return ⟨shape.1,shape.2,order.1,order.2,
        fun e mem => by obtain ⟨ok⟩ := helpers.down e mem; exact ok.down⟩
  failure

private def checkViews (r : Registration) (s : Statement) (sites : List BodySite) :
    Option (Checked r s sites) := do
  let live := r.reached sites
  if shape : live.methods ≠ [] ∧ live.entries.length = sites.length then
    let layout ← checkLayout r
    let entries := live.entries.zip (DefinitionChain.ordered sites)
    let read := reader s.declarations
    let bodies ← each entries (fun e => body s read e.1 e.2)
    let others ← each (r.omitted sites) (sourceEntry r read)
    match parsed : program s with
    | none => failure
    | some caller =>
      let selected ← coherent live 0 caller.term
      if valid : Index.verify s.globals s.goal caller.term then
        return ⟨layout.down,caller,parsed,valid,selected.down,shape.1,shape.2,bodies.down,others.down⟩
  failure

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

-- Both readers supply the same class probe. Registration and verification
-- still use the actual graph, including its declaration sites.
def checkProbe (probe : Probe) (dag : String) : Option Ty := do
  let r ← lower probe
  let (g,sites) ← readGraph r dag
  return (← view r g sites).state.goal

def check (src dag : String) : Option Ty := do
  checkProbe (← read src) dag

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
