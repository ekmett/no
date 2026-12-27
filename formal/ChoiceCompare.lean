import ChoiceCompareBits
import ChoiceCompareRanks
import ChoiceCompareCompose

/- Compare selected numeric labels without changing either source
   row. A low-to-high pass reads both ranks one bit at a time. The
   final row also checks that both original labels were numeric. -/
namespace No.ChoiceRelation.Ordered
set_option autoImplicit false

structure Rule where
  site : Nat
  ordinal : Nat
  x : Endpoint
  y : Endpoint
  lt : Bool

def Rule.Holds (r : Rule) (js : List Nat) :=
  js[r.site]? = some r.ordinal →
    ∃ x y, r.x.lookup js = some x ∧ r.y.lookup js = some y ∧
      numeric x ∧ numeric y ∧ (if r.lt then x < y else x ≠ y)

def project (e : Endpoint) (f : Nat → Nat) : Endpoint :=
  ⟨e.row,e.labels.map f⟩

def read (row size : Nat) (f : Nat → Nat) : Endpoint :=
  ⟨row,(List.range size).map f⟩

-- The initial carry is zero, so the first row needs only four codes.
def states (i : Nat) := if i = 0 then 4 else 8

def linksAt (x y : Endpoint) (lt : Bool) (start i : Nat) : List Observation :=
  let curr := read (start+i) (states i)
  ⟨project x (bit i),curr (bit 0)⟩ ::
  ⟨project y (bit i),curr (bit 1)⟩ ::
  match i with
  | 0 => []
  | n+1 => [⟨read (start+n) (states n) (carry lt),curr (bit 2)⟩]

-- A disabled test keeps both eligibility flags and the computed
-- result. A selected test permits just the all-true case.
def flag (i z : Nat) := if z = 8 then 1 else bit i z

def terminal (r : Rule) (k start high : Nat) : List Observation :=
  let last := read (start+(high+1)) 9
  [⟨read r.site k (fun i => (decide (i = r.ordinal)).toNat),
      last (fun z => (decide (z = 8)).toNat)⟩,
   ⟨project r.x (fun x => (numeric x).toNat),last (flag 0)⟩,
   ⟨project r.y (fun y => (numeric y).toNat),last (flag 1)⟩,
   ⟨read (start+high) (states high) (carry r.lt),last (flag 2)⟩]

def tag (lt : Bool) (x y i : Nat) :=
  pack (bit i x) (bit i y) (outcome lt x y i)

def finalCode (active : Bool) (x y result : Nat) :=
  if active then 8 else pack (numeric x).toNat (numeric y).toNat result

def codes (r : Rule) (table : Ranks) (high x y : Nat) (active : Bool) :=
  let l := table.code x
  let h := table.code y
  (List.range (high+1)).map (tag r.lt l h) ++
    [finalCode active x y (outcome r.lt l h (high+1))]

def segment (r : Rule) (table : Ranks) (k start : Nat) : Segment :=
  let high := table.width - 1
  let bits := List.range (high+1)
  let x := project r.x table.code
  let y := project r.y table.code
  ⟨bits.map states ++ [9],
    bits.flatMap (linksAt x y r.lt start) ++ terminal r k start high,
    fun js => codes r table high ((r.x.index js).getD 0) ((r.y.index js).getD 0)
      (decide (js[r.site]? = some r.ordinal))⟩

abbrev Rule.fits (r : Rule) (sizes : Array Nat) (k : Nat) :=
  sizes[r.site]? = some k ∧ r.ordinal < k ∧ sizes[r.x.row]? = some r.x.labels.length ∧
    sizes[r.y.row]? = some r.y.labels.length

-- Debit repeated row references before mapping any labels. For w bits
-- the state rows add 4 + 8*(w-1) + 9 selectors and 3*w+3 equalities.
-- Counting two projections and each adjacent carry plus the final
-- four observations gives 32*w+16 references to auxiliary positions.
def prepare (sizes : Array Nat) :
    List Rule → Nat → Nat → Nat → Nat → Option (List Segment)
  | [],_,_,_,_ => some []
  | r::rs,start,space,checks,refs => do
    let k := sizes[r.site]?.getD 0
    guard (r.fits sizes k)
    let endpoints := r.x.labels.length+r.y.labels.length
    guard (endpoints + k ≤ refs)
    let table := ranks (r.x.labels ++ r.y.labels)
    let w := table.width
    let cells := 8*w+5
    let edges := 3*w+3
    let cost := (w+1)*endpoints + k + 32*w+16
    guard (cells ≤ space ∧ edges ≤ checks ∧ cost ≤ refs)
    let more ← prepare sizes rs (start+(w+1)) (space-cells) (checks-edges) (refs-cost)
    return segment r table k start :: more

-- Specification of the complete tuple over an existing opening.
-- Production lowering shares the prepared tables across all lifts.
def extend (p : Partial.Reduction) (rs : List Rule) (js : List Nat) :=
  finish ((prepare p.sizes.toArray rs p.sizes.length (4095-p.sizes.sum)
    (16384-p.tests.length) (3*16384 - budget p.sizes p.tests)).getD []) js

def lower (p : Partial.Reduction) (rs : List Rule) : Option Partial.Reduction := do
  guard (preflight p.sizes p.tests)
  guard (13*rs.length + p.sizes.sum ≤ 4095)
  let ss ← prepare p.sizes.toArray rs p.sizes.length (4095-p.sizes.sum)
    (16384-p.tests.length) (3*16384 - budget p.sizes p.tests)
  let q := join p ss
  guard (preflight q.sizes q.tests)
  return q

#print axioms lower
end No.ChoiceRelation.Ordered
