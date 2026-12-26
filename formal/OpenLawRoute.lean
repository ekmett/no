import OpenLawBranches
import OpenLawTape
import ModuleApplications

/- Select once from the exact snapshot. An existing module target
   takes precedence before looking at any caller, record or proof. -/
namespace No.OpenLawRoute
set_option autoImplicit false
open OpenLaw
open Explicit (Raw)
open EventText.ModuleSnapshot (Snapshot resolve)

def supply {q : Request} (s : Service q) : Supplier s := fun a fuel => do
  let ⟨v,h⟩ ← (catalog s a fuel).attach
  return ⟨v,catalog_left h⟩

structure Selected (snap : Snapshot) where
  prior : ModuleApplications.target snap = none
  single : snap.files = []
  src : EventText.ModuleSource.Source
  resolved : resolve snap = some src
  laws : Constraints src
  checked : constraints src = some laws
  recipe : Recipe laws
  built : plan laws (supply laws.frame) = some recipe
  result : Result snap recipe
  issued : emit resolved recipe = some result

def finish {snap : Snapshot} (prior : ModuleApplications.target snap = none)
    (one : snap.files = []) {src} (resolved : resolve snap = some src) (c : Constraints src)
    (checked : constraints src = some c) : Option (Selected snap) := do
  let ⟨p,built⟩ ← (plan c (supply c.frame)).attach
  let ⟨out,issued⟩ ← (emit resolved p).attach
  return ⟨prior,one,src,resolved,c,checked,p,built,out,issued⟩

def fallback {snap : Snapshot} (prior : ModuleApplications.target snap = none) :
    Option (Selected snap) := do
  if one : snap.files = [] then
    let ⟨src,resolved⟩ ← (resolve snap).attach
    let ⟨c,checked⟩ ← (constraints src).attach
    return ← finish prior one resolved c checked
  failure

def select (snap : Snapshot) : Option (Selected snap) :=
  match prior : ModuleApplications.target snap with
  | some _ => none
  | none => fallback prior

variable {snap : Snapshot}

theorem Selected.chosen (v : Selected snap) : select snap = some v := by
  rcases v with ⟨prior,one,src,resolved,c,checked,p,built,r,issued⟩
  unfold select
  split
  · rename_i _ ok; rw [prior] at ok; contradiction
  simp only [fallback,finish,dif_pos one,Option.attach_eq_some _ ⟨_,resolved⟩,Option.bind_eq_bind,
    Option.bind_some,Option.attach_eq_some _ ⟨_,checked⟩,Option.attach_eq_some _ ⟨_,built⟩,
    Option.attach_eq_some _ ⟨_,issued⟩]
  rfl

inductive Front (snap : Snapshot) where
  | ordinary (t : ModuleApplications.Target snap)
  | laws (v : Selected snap)

def dispatch (snap : Snapshot) : Option (Front snap) :=
  match prior : ModuleApplications.target snap with
  | some t => some (.ordinary t)
  | none => (fallback prior).map .laws

theorem dispatch_ordinary_iff {t : ModuleApplications.Target snap} :
    dispatch snap = some (.ordinary t) ↔ ModuleApplications.target snap = some t := by
  unfold dispatch
  split <;> simp [*,Option.map_eq_some_iff]

theorem dispatch_laws_iff {v : Selected snap} :
    dispatch snap = some (.laws v) ↔ select snap = some v := by
  unfold dispatch select
  split <;> simp [Option.map_eq_some_iff]

#print axioms dispatch_ordinary_iff
#print axioms dispatch_laws_iff

def Selected.publicCaller (v : Selected snap) : Option Raw :=
  match v.result with
  | .direct body _ _ => some (EventText.closeLams v.laws.frame.binders.length body)
  | .choices _ => none

def Selected.target (v : Selected snap) : Option (Target snap v.recipe) :=
  match v.result with
  | .direct .. => none
  | .choices t => some t

-- Compilation already supplies a particular certified caller. This
-- choice is never an input to verification or graph projection.
def Selected.exampleCaller (v : Selected snap) : Option Raw :=
  match v.result with
  | .direct body _ _ => some (EventText.closeLams v.laws.frame.binders.length body)
  | .choices t => t.decode t.first

-- A supplied graph is still checked against the unexpanded source,
-- including every alias and suffix law, before locating its exact term.
def Selected.project (v : Selected snap) (dag : String) : Option (List Nat) := do
  let t ← v.target
  let r ← OpenLaw.read v.laws.request dag
  t.encode r.raw.term

#print axioms select
#print axioms Selected.project
end No.OpenLawRoute
