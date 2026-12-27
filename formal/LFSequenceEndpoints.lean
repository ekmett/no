import LFSequencePropagation

/- Public lower endpoints for strict comparisons between bindings.
   No proposed body, graph node or query answer enters this scan. -/
namespace No.LFSequencePlan.Endpoints
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)
open LFRelative.Sequence (Check Query)
open Numerals (endpoint propagate)

def operand (ds : Array Entry) (start count stop : Nat) : Raw → Bool
  | .atom (i+3) => decide (i < stop) && endpoint ds start count i
  | .num n => decide (n < 2^256)
  | _ => false

-- Reuse the strict propagation algorithm, but only with the checked
-- literal and binding arguments of mandatory decisions.
def compareAt (ds : Array Entry) (start count : Nat) (c : Check) : Option Query := do
  guard (c.term = .decide ∧ c.stop ≤ ds.size)
  let .app (.app .lt x) y := c.goal | failure
  guard (operand ds start count c.stop x && operand ds start count c.stop y)
  return ⟨c.goal,"",0⟩

def ends (q : Query) : List Nat :=
  match q.goal with
  | .app (.app .lt (.atom (i+3))) (.atom (j+3)) => if i = j then [] else [i,j]
  | _ => []

abbrev Index := Std.HashMap Nat Nat

def first (taken : Nat → Bool) : Nat → Nat → Option Nat
  | _,0 => none
  | lo,k+1 => if taken lo then first taken (lo+1) k else some lo

-- The input index maps a literal to its earliest source occurrence.
-- Each probe moves one step or stops. A later fact occupies no value.
def gap (facts : Index) (slot : Nat) :=
  first (fun n => facts[n]?.any (· < slot))

def probes (facts : Index) := min 4096 (facts.size+1)

def offers (ds : Array Entry) (start count : Nat) (cs : List Check) (facts : Index) :=
  let qs := cs.filterMap (compareAt ds start count)
  let active := Std.HashSet.ofList (qs.flatMap ends)
  let limits := propagate ds start count qs
  let steps := probes facts
  (List.range' start count).filterMap fun i => do
    guard (active.contains i)
    let w := limits[i]?.getD {}
    let n ← gap facts i w.lower steps
    guard (n < 2^256 && w.upper.all (n < ·))
    return (i,n)

#print axioms offers
end No.LFSequencePlan.Endpoints
