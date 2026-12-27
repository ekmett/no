import ChoicePair
import ChoiceResolvedGuard
import ChoiceCompare

/- A key can be read directly or from an auxiliary row. The guard
   owner always uses the original ordinal in either representation. -/
namespace No.ChoiceRelation.Resolved.Local
set_option autoImplicit false

-- Count both endpoints of every occurrence. Stop at the first
-- overrun before constructing any per-position label lists.
private def affordable {α : Type} (views : Array (Option Endpoint)) (cs : List α)
    (width : α → Nat) (target : α → Nat) : Bool := Id.run do
  let mut left := 3 * 16384
  for c in cs do
    let some e := views[target c]?.join | return false
    let cost := width c + e.labels.length
    if left < cost then return false
    left := left - cost
  return true

def guardLinks (ns : List Nat) (views : Array (Option Endpoint)) (cs : List GuardCheck) :
    Option (List Partial.Link) := do
  let sizes := ns.toArray
  guard (affordable views cs (fun c => sizes[c.site]?.getD 0) (·.guard.row))
  cs.mapM fun c => do
    guard (c.site < sizes.size)
    let e ← views[c.guard.row]?.join
    return c.demand sizes e.row e.labels

-- Ordered.lower charges for every repeated endpoint before projecting
-- its bits. Here the rule shares both original label lists.
def pairRules (views : Array (Option Endpoint)) (ps : List PairCheck) :
    Option (List Ordered.Rule) :=
  ps.mapM fun c => do
    let x ← views[c.guard.x]?.join
    let y ← views[c.guard.y]?.join
    return ⟨c.site,c.ordinal,x,y,decide (c.guard.test = .lt)⟩

-- Group only consistent requests for a fixed key. A dynamic key on
-- the right still needs the general coupling of the two choices.
def fixedNames (base : Nat) (rows : List Data) :=
  rows.all fun r => r.needs.all fun xs => xs.all fun (x,v) =>
    fixedRequest base xs x v

def nameAxes (rows : List Data) :=
  rows.zipIdx.flatMap fun (r,i) => (axes r).map fun x => (r,i,x)

def nameLinks (base : Nat) (rows : List Data) (views : Array (Option Endpoint)) :
    Option (List Partial.Link) := do
  guard (groupingWork rows ≤ Eliminators.Signature.revealLimit)
  guard (fixedNames base rows)
  let as := nameAxes rows
  guard (affordable views as (·.1.needs.length) (·.2.2))
  as.mapM fun (r,i,x) => do
    let e ← views[x]?.join
    return ⟨i,r.needs.map (·.lookup x),e⟩

structure Equation where
  site : Nat
  ordinal : Nat
  x : Endpoint
  y : Endpoint

def Equation.Holds (e : Equation) (js : List Nat) :=
  js[e.site]? = some e.ordinal → e.x.lookup js = e.y.lookup js

-- Keep all original ordinals, even when filtering removes every
-- request at a particular position. The values never change.
def fixedRows (base : Nat) (rows : List Data) :=
  rows.map fun (r : Data) =>
    {r with needs := r.needs.map fun (xs : Requests) => xs.filter (fun a => decide (a.2 < base))}

-- Deduplicate only inside an individual choice. A name that must
-- agree with itself places no condition on either endpoint.
def dynamicAxes (base : Nat) (rows : List Data) :=
  rows.zipIdx.flatMap fun (r,i) =>
    r.needs.zipIdx.flatMap fun (xs,j) =>
      ((xs.filter fun (x,v) => decide (base ≤ v ∧ x ≠ v-base)).eraseDups).map
        fun (x,v) => (i,j,x,v-base)

def equation (views : Array (Option Endpoint)) :
    Nat × Nat × Nat × Nat → Option Equation
  | (site,ordinal,i,j) => do
    let x ← views[i]?.join
    let y ← views[j]?.join
    return ⟨site,ordinal,x,y⟩

def splitLinks (base : Nat) (rows : List Data) (views : Array (Option Endpoint)) :
    Option (List Partial.Link × List Equation) := do
  -- The quadratic per-choice allowance covers duplicate removal.
  guard (groupingWork rows ≤ Eliminators.Signature.revealLimit)
  let ls ← nameLinks base (fixedRows base rows) views
  let es ← (dynamicAxes base rows).mapM (equation views)
  return (ls,es)

#print axioms guardLinks
#print axioms pairRules
#print axioms nameLinks
#print axioms splitLinks
end No.ChoiceRelation.Resolved.Local
