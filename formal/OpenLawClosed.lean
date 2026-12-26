import OpenLawSource
import OpenLawGraph
import OpenLawExpansion
import ClassEvaluation
import IndexEvents

/- Authenticate the complete source and graph, then type the supplied
   caller before using that same body to check the open equations. -/
namespace No.OpenLaw
set_option autoImplicit false
open EventText hiding Signature
open Explicit (Raw)
open Eliminators (Signature Prefix Forward)
open EventText.CoreReduct (visit)

def Layout.signature (l : Layout) : Signature :=
  let bodies := Std.HashMap.ofList (l.aliases.map fun a => (a.key,a.body))
  let env : Prefix := ⟨id,fun i => bodies[i]?,fun _ => none,none⟩
  ⟨Foundation.extend keys env,Foundation.symbols l.header keys,[],0⟩

def install (σ : Signature) (target caller : Raw) : Signature :=
  {σ with
    env := {σ.env with body := fun i => if i = callerKey then some caller else σ.env.body i}
    globals := fun i => if i = callerKey then some target else σ.globals i}

structure Budget where
  nodes : Nat
  steps : Nat

-- Charge each complete type looked up at a free operand. Erased reads
-- are scoped and typed even though they contribute no runtime demands.
private def charge (σ : Signature) (t : Raw) (left : Nat) : Option Nat := do
  let left ← visit t left
  (Eliminators.refs 0 t).foldlM (fun n ref => do
    match ref with
    | .global k => visit (← σ.globals k) n
    | .bound i => visit (← σ.locals[i]?).2 n) left

def Proved (σ : Signature) (a : Claim) :=
  ∃ domains, Proven σ keys (a.equation domains)

-- The telescope and all three operands are checked before evaluation.
-- Keeping this phase separate allows checked declarations to precede
-- the choice of their definition.
structure Prepared (σ : Signature) (a : Claim) where
  domains : Eliminators.Telescope
  remaining : Nat
  expanded : ∀ goal, Forward σ.env (Eliminators.products a.bs goal)
    (Eliminators.products domains goal)
  length : domains.length = a.bs.length
  carrier : ∃ u, ((a.equation domains).locals σ).check .universe a.carrier = some u
  lhs : ∃ u, Subject.Replay.Has ((a.equation domains).locals σ) a.lhs a.carrier u
  rhs : ∃ u, Subject.Replay.Has ((a.equation domains).locals σ) a.rhs a.carrier u
  proof : ∃ u, Subject.Replay.Has ((a.equation domains).locals σ) a.witness a.carrier u

def prepare (σ : Signature) (a : Claim) (nodes : Nat) : Option (Prepared σ a) := do
  let ⟨(bs,left),domains,len,_⟩ ← expandDomains σ.env a.bs nodes
  let law := a.equation bs
  let s := law.locals σ
  let left ← charge s law.lhs left
  let left ← charge s law.rhs left
  let left ← charge s law.witness left
  let ⟨_,carrier⟩ ← (s.check .universe law.carrier).attach
  let ⟨_,lhs⟩ ← (Subject.Replay.check s law.carrier law.lhs).attach
  let ⟨_,rhs⟩ ← (Subject.Replay.check s law.carrier law.rhs).attach
  let ⟨_,proof⟩ ← (Subject.Replay.check s law.carrier law.witness).attach
  return ⟨bs,left,domains,len,⟨_,carrier⟩,⟨_,Subject.Replay.checked lhs⟩,
    ⟨_,Subject.Replay.checked rhs⟩,⟨_,Subject.Replay.checked proof⟩⟩

-- Try the written witness first on each side. Only a provably
-- neutral alternative endpoint can start the final comparison.
-- A side which went through the witness pays for its continuation
-- out of that side's remaining depth as well as the shared budget.
def commonCost (p : Prefix) (n budget : Nat) (lhs rhs witness : Raw) : Option Nat := do
  let (l,x) ← ClassEvaluation.toward p n (min 256 budget) lhs witness
  let (r,y) ← ClassEvaluation.toward p n (min 256 (budget-x)) rhs witness
  if l = witness ∧ r = witness then return x+y
  let z := if l = witness then r else l
  guard (r = witness ∨ r = z)
  let prior := if l = witness then x else if r = witness then y else 0
  let cost ← ClassEvaluation.reach p (min (256-prior) (budget-x-y)) witness z
  return x+y+cost

theorem common_exact {p n budget lhs rhs witness x y}
    (left : ClassEvaluation.reach p (min 256 budget) lhs witness = some x)
    (right : ClassEvaluation.reach p (min 256 (budget-x)) rhs witness = some y) :
    commonCost p n budget lhs rhs witness = some (x+y) := by
  simp [commonCost,ClassEvaluation.toward_exact left,ClassEvaluation.toward_exact right]

theorem common_sound {p n budget lhs rhs witness cost}
    (hit : commonCost p n budget lhs rhs witness = some cost) :
    Common p lhs rhs witness ∧ cost ≤ budget := by
  unfold commonCost at hit
  obtain ⟨⟨l,x⟩,first,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨r,y⟩,second,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨hl,bx⟩ := ClassEvaluation.toward_sound first
  obtain ⟨hr,byy⟩ := ClassEvaluation.toward_sound second
  dsimp only at done
  split at done
  · rename_i same
    obtain ⟨rfl,rfl⟩ := same
    cases done
    exact ⟨.direct hl hr,by omega⟩
  simp [guard,Option.bind_eq_some_iff] at done
  obtain ⟨allowed,k,extra,rfl⟩ := done
  obtain ⟨path,_,bound⟩ := ClassEvaluation.reached extra
  refine ⟨?_,by omega⟩
  split at path
  · rename_i eq
    subst l
    exact ⟨r,.trans hl path,hr,path⟩
  · rename_i ne
    simp [ne] at allowed
    by_cases right : r = witness
    · subst r; exact ⟨l,hl,.trans hr path,path⟩
    · have same := allowed right
      subst r
      exact ⟨l,hl,hr,path⟩

-- An exact match at a reducible witness still costs one test per
-- endpoint. Otherwise all three paths draw on one budget.
#guard Id.run do
  let p := Foundation.initial.env
  let x := Raw.var 0
  let redex := Raw.app (.lam (.var 0)) x
  let other := Raw.app (.lam (.var 1)) (.var 1)
  return commonCost p 1 2 redex redex redex == some 2 &&
    commonCost p 1 4 redex x redex == some 4 &&
    commonCost p 1 4 x redex redex == some 4 &&
    commonCost p 2 4 x x other == some 4 &&
    (commonCost p 1 3 redex x redex).isNone &&
    (commonCost p 2 6 (.var 1) x redex).isNone

#print axioms common_exact
#print axioms common_sound

private def verify (σ : Signature) (a : Claim) (budget : Budget) :
    Option {_b : Budget // Proved σ a} := do
  let h ← prepare σ a budget.nodes
  let ⟨cost,checked⟩ ← (commonCost σ.env a.bs.length budget.steps a.lhs a.rhs a.witness).attach
  if ok : σ.globals keys.refl = some (Foundation.reflTy keys) ∧ ∀ b ∈ h.domains, b.1 = .zero then
    return ⟨⟨h.remaining,budget.steps-cost⟩,h.domains,ok.1,ok.2,h.expanded,h.length,
      h.carrier,h.lhs,h.rhs,h.proof,(common_sound checked).1⟩
  failure

def run (σ : Signature) (laws : List Claim) (start : Budget) :=
  laws.foldlM (fun b law => (verify σ law b).map Subtype.val) start

theorem all_proved {σ laws start stop} (ok : run σ laws start = some stop) :
    ∀ a ∈ laws, Proved σ a := by
  induction laws generalizing start with
  | nil => simp
  | cons x xs ih =>
    change (Option.map Subtype.val (verify σ x start) >>= run σ xs) = some stop at ok
    obtain ⟨_,pass,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,h⟩,_,rfl⟩ := Option.map_eq_some_iff.mp pass
    exact List.forall_mem_cons.mpr ⟨h,ih next⟩

-- An unused alias still has its declared name, kind, body and key.
-- Check membership once against the same tables used to unfold it.
def Installed (h : Header) (σ : Signature) (a : Alias) :=
  σ.env.body a.key = some a.body ∧ σ.globals a.key = some (motiveKind a.arity) ∧
    ((a.key % 3 = 0 ∧ a.arity = 0 ∧ h.atoms[a.key/3]? = some a.name) ∨
     (a.key % 3 = 1 ∧ h.families[a.key/3]? = some (a.name,List.replicate a.arity .nat)))

def registered (h : Header) (σ : Signature) (xs : List Alias) :
    Option (PLift (∀ a ∈ xs, Installed h σ a)) :=
  let atoms := h.atoms.toArray
  let families := h.families.toArray
  if ok : ∀ a ∈ xs, σ.env.body a.key = some a.body ∧ σ.globals a.key = some (motiveKind a.arity) ∧
    ((a.key % 3 = 0 ∧ a.arity = 0 ∧ atoms[a.key/3]? = some a.name) ∨
     (a.key % 3 = 1 ∧ families[a.key/3]? = some (a.name,List.replicate a.arity .nat))) then
    some ⟨by simpa [atoms,families,Installed] using ok⟩
  else none

structure Reading (q : Request) (dag : String) where
  registered : ∀ a ∈ q.layout.aliases, Installed q.layout.header q.layout.signature a
  raw : Subject.Graph
  graph : Graph
  exactGraph : Subject.readAliases q.layout.header (q.layout.aliases.map Alias.binding) dag =
    some (raw,graph)
  expanded : Form
  exposed : Forward q.layout.signature.env q.layout.header.target.dataRaw expanded.dataRaw
  state : IndexEvents.Statement
  model : IndexEvents.model {q.layout.header with target := expanded} graph = some state
  program : IndexEvents.Program state
  annotated : IndexEvents.program state = some program
  checked : Index.verify state.globals state.goal program.term
  closed : state.globals = []
  rawChecked : ∃ u, Subject.Replay.under {} q.layout.signature expanded.dataRaw raw.term = some u ∧
    Usage.run u [] = some []
  prior : q.layout.signature.globals callerKey = none ∧ q.layout.signature.env.body callerKey = none
  proved : ∀ a ∈ q.claims, Proved (install q.layout.signature expanded.dataRaw raw.term) a

def read (q : Request) (dag : String) : Option (Reading q dag) := do
  let h := q.layout.header
  let σ := q.layout.signature
  let ⟨installed⟩ ← registered h σ q.layout.aliases
  let ⟨(raw,g),exactGraph⟩ ← (Subject.readAliases h (q.layout.aliases.map Alias.binding) dag).attach
  let ⟨(f,left),expanded,_⟩ ← expand σ.env h.target.dataRaw 32768
  let ⟨s,model⟩ ← (IndexEvents.model {h with target := f} g).attach
  let ⟨p,annotated⟩ ← (IndexEvents.program s).attach
  if ok : Index.verify s.globals s.goal p.term ∧ s.globals = [] ∧
      σ.globals callerKey = none ∧ σ.env.body callerKey = none then
    let ⟨u,typed⟩ ← (Subject.Replay.under {} σ f.dataRaw raw.term).attach
    if paid : Usage.run u [] = some [] then
      let after := install σ f.dataRaw raw.term
      let ⟨_,proved⟩ ← (run after q.claims ⟨left,16384⟩).attach
      return ⟨installed,raw,g,exactGraph,f,expanded,s,model,p,annotated,ok.1,ok.2.1,
        ⟨_,typed,paid⟩,ok.2.2,all_proved proved⟩
  failure

def check (src : ModuleSource.Source) (dag : String) :=
  match parse src with
  | none => false
  | some q => (read q dag).isSome

#print axioms prepare
#print axioms all_proved
#print axioms read
end No.OpenLaw
