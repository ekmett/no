import PermutationComponent
import PermutationProposal
import PermutationOrdinal

/- Align variables before forming type columns. This pass neither
   proposes an order nor looks at a candidate record. The ordinary
   layout remains available when a component cannot be shared. -/
namespace No.PermutationRelation.Shared
set_option autoImplicit false

abbrev Part (α : Type) := List (Nat × Aligned α)
abbrev Table (α : Type) := List (Nat × Aligned α)

variable {α : Type}

def width : Part α → Nat
  | [] => 0
  | (_,c)::_ => c.slots.length

def columns (part : Part α) := Aligned.joint (width part) (part.map Prod.snd)

-- Each entry is (source row, component, member). Sorting these indices
-- once lets the decoder return orders in source order.
def entries (parts : List (Part α)) : List (Nat × Nat × Aligned α) :=
  (parts.zipIdx.flatMap fun p => p.1.map (fun m => (m.1,p.2,m.2))).mergeSort
    (fun a b => decide (a.1 ≤ b.1))

def table (parts : List (Part α)) : Table α := (entries parts).map Prod.snd

deriving instance DecidableEq for Row

def member [DecidableEq α] (rows : Array (Row α)) (n : Nat) (m : Nat × Aligned α) :=
  decide (rows[m.1]? = some m.2.row) &&
    m.2.row.supply.length == n && m.2.row.demand.length == n &&
    m.2.row.pin.all (fun js => js.length == n) &&
    decide (m.2.slots.Perm (List.range n))

def supported [DecidableEq α] (rows : Array (Row α)) (part : Part α) :=
  let n := width part
  !part.isEmpty && n ≤ 256 && part.all (member rows n)

def atRoot (ix : Array (Nat × Aligned α)) (e : Endpoint) : Option (Nat × List (Option Nat)) := do
  let (k,c) ← ix[e.row]?
  return (k,Permutation.addresses e.labels c.slots)

def aligned (ix : Table α) (ts : List Observation) : Bool :=
  let t := ix.toArray
  ts.all fun edge => atRoot t edge.left == atRoot t edge.right

def recover (js : Array (List Nat)) : Part α → List Nat
  | [] => []
  | (i,c)::_ => c.root (js[i]?.getD [])

def pack (parts : List (Part α)) (js : List (List Nat)) := parts.map (recover js.toArray)

def expand (ix : Table α) (roots : List (List Nat)) :=
  let xs := roots.toArray
  ix.map fun p => p.2.inputs (xs[p.1]?.getD [])

def adapter [DecidableEq α] (rs : List (Row α)) (ts : List Observation)
    (parts : List (Part α)) (ix : Table α) (p : Tape) : Tape :=
  ⟨p.plan,fun v => expand ix (p.decode v),fun js => do
    guard (check rs ts js)
    p.encode (pack parts js)⟩

def compact [DecidableEq α] (rs : List (Row α)) (ts : List Observation) : Option Tape := do
  guard (preflight rs ts)
  let a ← alignment rs ts
  let parts := a.parts
  guard (parts.length ≤ rs.length)
  guard ((parts.map List.length).sum = rs.length)
  guard (parts.all (supported rs.toArray))
  guard ((parts.map width).sum ≤ (widths rs).sum)
  let sorted := entries parts
  guard (sorted.map Prod.fst = List.range rs.length)
  let ix := sorted.map Prod.snd
  guard (aligned ix ts)
  let p ← Ordinal.build (parts.map columns)
  return adapter rs ts parts ix p

def build [DecidableEq α] (rs : List (Row α)) (ts : List Observation) :=
  compact rs ts <|> PermutationRelation.build rs ts

#print axioms compact
#print axioms build
end No.PermutationRelation.Shared
