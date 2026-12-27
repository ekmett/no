import ChoicePartial
import ChoiceRelation

/- A proof alternative can inspect one original binding position.
   Its labels describe one observation of that row. Equal observations
   leave the original choices distinct. -/
namespace No.ChoiceRelation.Observe
set_option autoImplicit false
open Partial (Link Reduction)

structure Demand where
  site : Nat
  ordinal : Nat
  row : Nat
  key : Nat
  labels : List Nat
  deriving DecidableEq

def Holds (ds : List Demand) (js : List Nat) :=
  ∀ d ∈ ds, js[d.site]? = some d.ordinal →
    ∃ k, js[d.row]? = some k ∧ d.labels[k]? = some d.key

def Demand.link (d : Demand) (sizes : Array Nat) : Link :=
  ⟨d.site,(List.range (sizes[d.site]?.getD 0)).map fun j =>
    if j = d.ordinal then some d.key else none,⟨d.row,d.labels⟩⟩

def links (p : Reduction) (ds : List Demand) :=
  let sizes := p.sizes.toArray
  ds.map (·.link sizes)

def extend (p : Reduction) (ds : List Demand) (old : List Nat) :=
  old ++ Partial.aux (links p ds) old

-- Budget every occurrence before allocating the activation lists.
-- A forced proof needs one direct test. Otherwise a row of width w
-- contributes 2w auxiliary positions and is read twice there.
private def room (p : Reduction) (ds : List Demand) : Bool := Id.run do
  let sizes := p.sizes.toArray
  let mut cells := p.sizes.sum
  let mut tests := p.tests.length
  let mut refs := budget p.sizes p.tests
  for d in ds do
    let some k := sizes[d.site]? | return false
    let some w := sizes[d.row]? | return false
    if d.ordinal ≥ k then return false
    let extra := if k = 1 then 0 else 2*w
    cells := cells + extra
    tests := tests + (if k = 1 then 1 else 2)
    refs := refs + k + w + 2*extra
    if cells > 4095 || tests > 16384 || refs > 3*16384 then return false
  return true

def combine (p r : Reduction) : Reduction :=
  ⟨r.sizes,p.tests ++ r.tests,fun js => r.lift (p.lift js)⟩

def lower (p : Reduction) (count : Nat) (ds : List Demand) : Option Reduction := do
  guard (preflight p.sizes p.tests)
  guard (count ≤ p.sizes.length ∧ 0 < ds.length ∧ ds.length ≤ 16384)
  guard (ds.all fun d => decide (d.site < count ∧ d.row < count))
  guard (room p ds)
  let r ← Partial.lower p.sizes (links p ds)
  let q := combine p r
  guard (preflight q.sizes q.tests)
  return q

#print axioms lower
end No.ChoiceRelation.Observe
