import ChoiceViewChecks
import ChoiceCompareCompose

/- A conditional equality between projected keys, even with repeated
   labels or different lists on each side. No pair table is required. -/
namespace No.ChoiceRelation.Resolved.Local
set_option autoImplicit false

open Partial (Link Reduction)
open Ordered (Segment)

def Equation.trigger (e : Equation) (k : Nat) : Link :=
  ⟨e.site,(List.range k).map fun j => if j = e.ordinal then some 0 else none,
    ⟨e.x.row,List.replicate e.x.labels.length 0⟩⟩

def Equation.send (e : Equation) (i : Nat) : Link :=
  ⟨i,List.replicate e.x.labels.length none ++ e.x.labels.map some,e.y⟩

def marked (a : Array Nat) (on_ : Bool) (e : Endpoint) :=
  let j := a[e.row]?.getD 0
  if on_ then e.labels.length + j else j

-- Two partial links. The first records the original x digit and
-- activation. If active, send its actual key to the second link.
def Equation.mask (e : Equation) (k i : Nat) : Segment :=
  let x := e.trigger k
  let y := e.send i
  ⟨[2*e.x.labels.length,2*e.y.labels.length],
    [x.keys i,x.positions i,y.keys (i+1),y.positions (i+1)],fun a =>
      let active := decide (a[e.site]? = some e.ordinal)
      [marked a active e.x,marked a active e.y]⟩

-- The two links read k+5x and 2x+5y slots respectively.
def masks (sizes : Array Nat) :
    List Equation → Nat → Nat → Nat → Option (List Segment)
  | [],_,_,_ => some []
  | e::es,i,space,refs => do
    let k ← sizes[e.site]?
    let x := e.x.labels.length
    let y := e.y.labels.length
    guard (e.ordinal < k ∧ sizes[e.x.row]? = some x ∧ sizes[e.y.row]? = some y)
    let cells := 2*(x+y)
    let cost := k + 7*x + 5*y
    guard (0 < x ∧ 0 < y ∧ cells ≤ space ∧ cost ≤ refs)
    let rest ← masks sizes es (i+2) (space-cells) (refs-cost)
    return e.mask k i :: rest

def constrain (p : Reduction) (es : List Equation) : Option Reduction := do
  guard (preflight p.sizes p.tests)
  guard (4*es.length + p.tests.length ≤ 16384 ∧ 4*es.length + p.sizes.sum ≤ 4095)
  let ss ← masks p.sizes.toArray es p.sizes.length (4095 - p.sizes.sum)
    (3*16384 - budget p.sizes p.tests)
  return Ordered.join p ss

#print axioms constrain
end No.ChoiceRelation.Resolved.Local
