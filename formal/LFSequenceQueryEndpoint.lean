import LFSequenceEndpoints
import LFSequenceSpine

/- One new literal per comparison operand. A proof branch can suggest
   a point without imposing its comparison on unrelated answers. -/
namespace No.LFSequencePlan.Endpoints
set_option autoImplicit false
open LFRelative.Sequence (Query)
open LFRelative (Entry)
open ChoiceRelation.Resolved (Comparison)
open Numerals (Windows endpoint propagate)

def hole (q : Query) : Option (Nat × Nat) :=
  match q.arity,q.goal with
  | 0,.app (.app .ne (.num n)) (.atom (i+3))
  | 0,.app (.app .ne (.atom (i+3))) (.num n) => if n < 2^256 then some (i,n) else none
  | _,_ => none

abbrev Holes := Std.HashSet (Nat × Nat)

def probesFor (facts : Index) (qs : List Query) :=
  min 4096 (facts.size + qs.length + 1)

-- The peer uses its least available numeric value. It may already
-- be supplied by a fact and therefore need no additional proposal.
def requests (start : Nat) (ws : Windows) (holes : Holes) (steps : Nat) :
    Condition → List (Nat × Option Comparison)
  | .unary g => [(start+g.row,some g.test)]
  | .binary g =>
    if g.x = g.y then [] else
    let x := start+g.x
    let y := start+g.y
    let lo := (ws[x]?.getD {}).lower
    match first (fun n => holes.contains (x,n)) lo steps with
    | none => []
    | some v => [(x,none),(y,some (if g.test == .lt then .above v else .unequal v))]

def base (lo : Nat) : Option Comparison → Nat
  | some (.above n) => max lo (n+1)
  | _ => lo

def excluded (hs : Holes) (slot : Nat) (test : Option Comparison) (x : Nat) :=
  hs.contains (slot,x) || (test == some (.unequal x))

def queryOffers (ds : Array Entry) (start count : Nat) (qs : List Query)
    (tests : List Condition) (facts : Index) :=
  let ws := propagate ds start count qs
  let hs := Std.HashSet.ofList (qs.filterMap hole)
  let steps := probesFor facts qs
  (tests.flatMap (requests start ws hs steps)).filterMap fun (i,test) => do
    guard (endpoint ds start count i)
    let w := ws[i]?.getD {}
    let n ← first (fun k => facts[k]?.any (· < i) || excluded hs i test k)
      (base w.lower test) steps
    guard (n < 2^256 && w.upper.all (n < ·) && test.all (·.accept n))
    return (i,n)

#print axioms queryOffers
end No.LFSequencePlan.Endpoints
