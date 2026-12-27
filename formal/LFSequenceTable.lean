import LFSequenceTemplate
import ChoicePortLayout

/- Each row carries its actual goal with the whole proof template.
   The goal and the selected proof are both required for projection. -/
namespace No.LFSequencePlan.Template
set_option autoImplicit false
open Explicit (Raw)
open ChoiceRelation

abbrev Table := List (List (Raw × Template))

def tableShape (table : Table) : Port.Shape :=
  table.map fun row => row.map fun p => p.2.sizes

-- The ordinary case uses one hash lookup per candidate. Only templates
-- with independent operands require a comparison against other entries.
def clearRow (row : List (Raw × Template)) : Bool :=
  let indexed := row.zipIdx
  row.all (fun p => p.2.valid) &&
    RawDistinct.fresh (row.map fun p => (p.1,p.2.anchor)) {} &&
    indexed.all fun (p,i) =>
      p.2.args.isEmpty || indexed.all fun (q,j) =>
        i == j || p.1 != q.1 || p.2.disjoint q.2

def clear (table : Table) := table.all clearRow

def draw : Table → List Nat → List (List Nat) → Option (List Raw × List Raw)
  | [],[],[] => some ([],[])
  | row::table,j::js,d::ds => do
    let (g,t) ← row[j]?
    let term ← t.render d
    let (gs,ts) ← draw table js ds
    return (g::gs,term::ts)
  | _,_,_ => none

def position (row : List (Raw × Template)) (goal term : Raw) : Option (Nat × List Nat) :=
  row.zipIdx.findSome? fun ((g,t),i) => do
    guard (g = goal)
    return (i,← t.locate term)

def find : Table → List Raw → List Raw → Option (List Nat × List (List Nat))
  | [],[],[] => some ([],[])
  | row::table,g::gs,t::ts => do
    let (j,d) ← position row g t
    let (js,ds) ← find table gs ts
    return (j::js,d::ds)
  | _,_,_ => none

#print axioms clear
#print axioms draw
#print axioms find
end No.LFSequencePlan.Template
