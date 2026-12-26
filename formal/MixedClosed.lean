import MixedSource
import GroupedActions
import RefinementSignature

/- The indexed caller must be the payload of this exact LF package.
   Validate the mixed argument and the actual erased introduction under
   the same original registration that evaluates the observations. -/
namespace No.MixedClosed
set_option autoImplicit false
open EventText
open MixedSource (Request)
open ModuleClassDeclarations.Grouped (Certificate)
open ModuleClassClosed.Grouped (Scoped visible visible_iff)
open ClassEvaluation.Grouped (keys environment)
open Explicit (Raw)
open Eliminators (Prefix)
variable {src : ModuleSource.Source}

def signature (b : Classes.Grouped.Bundle) (p : Prefix) : Eliminators.Signature :=
  ⟨Foundation.extend (keys b) p,Foundation.symbols b.header (keys b),[],0⟩

abbrev Package (q : Request src) (dag : String) :=
  Classes.Grouped.Package q.assembly.bundle (keys q.assembly.bundle)
    q.domain q.codomain q.points dag

-- Check only the actual lambda stack, including the two continuation
-- binders when the package uses its Church introduction.
def payload (q : Request src) (i : q.points.Intro) (σ : Eliminators.Signature) :=
  let k := keys q.assembly.bundle
  let locals := if i.church then
      (Kernel.Grade.one,q.points.continuationAt k q.domain q.codomain) ::
        (.zero,Raw.universe) :: σ.locals else σ.locals
  {σ with locals}

-- A checked chain supplies only atom arguments to the hidden telescope
-- and one nondependent linear operand at each step. Charge the caller
-- and the declared type at each reference before replaying that spine.
private def charge (σ : Eliminators.Signature) (f : Raw) : Option Nat := do
  let remaining ← CoreReduct.visit f 32768
  (Eliminators.refs 0 f).foldlM (fun left ref => do
    match ref with
    | .global key => CoreReduct.visit (← σ.globals key) left
    | .bound _ => failure) remaining

def Payload (q : Request src) (i : q.points.Intro) (σ : Eliminators.Signature) (f : Raw) :=
  ∃ v, (payload q i σ).check (.pi .one q.domain q.codomain) f = some v ∧ Usage.run v [] = some []

private def replay (q : Request src) (i : q.points.Intro) (σ : Eliminators.Signature) (f : Raw) :
    Option (PLift (Payload q i σ f)) := do
  let _ ← charge σ f
  let ⟨v,typed⟩ ← ((payload q i σ).check (.pi .one q.domain q.codomain) f).attach
  if ok : Usage.run v [] = some [] then return ⟨v,typed,ok⟩
  failure

structure Reading (q : Request src) (c : Certificate q.assembly) (dag : String) where
  package : Package q dag
  parsed : Classes.Grouped.readPackage q.assembly.bundle (keys q.assembly.bundle)
    q.domain q.codomain q.points dag = some package
  scope : Scoped q.assembly package.graph package.sites package.body
  view : Classes.Grouped.View q.assembly.bundle package.graph package.sites
  viewed : Classes.Grouped.view q.assembly.bundle package.graph package.sites = some view
  same : package.body = ModuleClassPath.erase 0 view.checked.caller.term
  action : GroupedActions.Witness q.assembly c q.input.atom q.output.atom q.keys view.checked.caller.term
  typed : Payload q package.intro (signature q.assembly.bundle (environment q.assembly.bundle)) package.body

def read (q : Request src) (c : Certificate q.assembly) (dag : String) : Option (Reading q c dag) := do
  let b := q.assembly.bundle
  let ⟨p,parsed⟩ ← (Classes.Grouped.readPackage b (keys b) q.domain q.codomain q.points dag).attach
  if scope : visible q.assembly p.graph p.sites p.body then
    let ⟨v,checked⟩ ← (Classes.Grouped.view b p.graph p.sites).attach
    let f := v.checked.caller.term
    if same : p.body = ModuleClassPath.erase 0 f then
      let env := environment b
      let w ← GroupedActions.evaluateUsing q.assembly c q.input.atom q.output.atom q.keys f env rfl
      let typed ← replay q p.intro (signature b env) p.body
      return ⟨p,parsed,visible_iff.mp scope,v,checked,same,w.down,typed.down⟩
  failure

def check (src : ModuleSource.Source) : String → Bool :=
  match MixedSource.select src with
  | none => fun _ => false
  | some (.inl original) => fun dag => (RefineClosed.checkRequest original dag).isSome
  | some (.inr q) =>
    match ModuleClassDeclarations.Grouped.prepare q.assembly with
    | none => fun _ => false
    | some c => fun dag => (read q c dag).isSome

theorem prior {q} (parsed : RefineSource.read src = some q) :
    check src = RefineClosed.check src := by
  funext dag
  simp [check,MixedSource.prior_iff.mpr parsed,RefineClosed.check,parsed]

#print axioms read
#print axioms prior
end No.MixedClosed
