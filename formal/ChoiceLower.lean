import ChoiceRelation
import Marginal

/- Row totals are pinned at the public one. A singleton on each
   side costs one equality and no slots. Against an empty side the
   selector itself must be zero. Larger sums always have fresh targets,
   so no computed sum can redefine a selector. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open UnitFlow (cost scratch emit)

def direct : Clause → Option Gate
  | ([x],[y]) => some (.eq x y)
  | ([x],[]) | ([],[x]) => some (.add x x x)
  | _ => none

def banks (cs : List Clause) : Marginal.Banks :=
  cs.filterMap fun c => if (direct c).isSome then none else some [c.1,c.2]

def offset (ns : List Nat) := 1 + ns.sum + cost (rows 1 ns)

-- Include selectors, scratch sums, direct gates and the shared targets.
def price (ns : List Nat) (cs : List Clause) : Nat × Nat :=
  let rs := rows 1 ns
  let shared := banks cs
  let extra := cost (Marginal.rows shared)
  (offset ns + shared.length + extra,
    ns.length + cost rs + (cs.filterMap direct).length + 2*shared.length + extra)

def Room (ns : List Nat) (ts : List Observation) :=
  let sizes := price ns (clauses ns ts)
  sizes.1 ≤ 4096 ∧ sizes.2 ≤ 16384

def inRange : List Nat → List Nat → Bool
  | [],[] => true
  | n::ns,j::js => decide (j < n) && inRange ns js
  | _,_ => false

def Endpoint.index (e : Endpoint) (picks : Array Nat) : Option Nat := do
  e.labels[← picks[e.row]?]?

def agrees (picks : Array Nat) (t : Observation) :=
  match t.left.index picks with
  | none => false
  | some k => t.right.index picks == some k

structure Tape where
  plan : Record.Plan
  decode : Values → List Nat
  encode : List Nat → Option (List Nat)

def front (ns : List Nat) : Record.Slots :=
  (some 1 :: List.replicate ns.sum none) ++ List.replicate (cost (rows 1 ns)) none

def tape (ns : List Nat) (ts : List Observation) (cs : List Clause) (b : Marginal.Block) : Tape :=
  let rs := rows 1 ns
  let gates := emit 0 0 (1+ns.sum) rs ++ cs.filterMap direct ++ b.gates
  ⟨⟨256,front ns ++ b.slots,gates⟩,fun v => decode v 1 ns,fun js => do
    guard (inRange ns js)
    guard (ts.all (agrees js.toArray))
    let ws := bits ns js
    let v := Record.values (1::ws)
    return ws ++ scratch v rs ++ b.inputs v⟩

def build (ns : List Nat) (ts : List Observation) : Option Tape := do
  guard (preflight ns ts)
  let cs := clauses ns ts
  let sizes := price ns cs
  guard (sizes.1 ≤ 4096 ∧ sizes.2 ≤ 16384)
  let b ← Marginal.build (banks cs) (offset ns)
  return tape ns ts cs b

#print axioms price
#print axioms build
end No.ChoiceRelation
