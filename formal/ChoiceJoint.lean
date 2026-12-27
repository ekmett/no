import ChoiceBlocks

/- Link a fixed test of the visible prefix to the original row
   ordinals. Neither later rows nor auxiliary choices enter its rank. -/
namespace No.ChoiceRelation.Joint
set_option autoImplicit false

def Accepted (ns : List Nat) (mask : List Bool) (js : List Nat) :=
  mask[ChoiceTape.pack ns (js.take ns.length)]? = some true

-- Stop before the first excessive product. Reuse this check before
-- constructing a mask, as well as when validating its supplied width.
def width : List Nat → Nat → Option Nat
  | [],n => some n
  | k::ks,n => do
    guard (0 < k ∧ n*k ≤ 4095)
    width ks (n*k)

-- If at most one digit varies its original ordinal is the whole rank.
def single : List Nat → Option Nat
  | [] => none
  | n::ns =>
    if n = 1 ∧ !ns.isEmpty then (single ns).map Nat.succ
    else if ns.all (· == 1) then some 0 else none

def test (i : Nat) (mask : List Bool) : Observation :=
  ⟨⟨i,mask.map Bool.toNat⟩,⟨i,List.replicate mask.length 1⟩⟩

-- Each consecutive block fixes the suffix and runs through every
-- ordinal of the first row, in the same order used by ChoiceTape.pack.
def blocks (n : Nat) : Nat → List Bool → List (List Bool)
  | 0,_ => []
  | m+1,bs => bs.take n :: blocks n m (bs.drop n)

def live (block : List Bool) := block.any id

def constrain (i n : Nat) (row : List Bool) (more : List Observation) :=
  if row == List.replicate n true then more else test i row :: more

-- Any nonempty block of a rectangle gives the exact projection.
-- Recurse over the live suffixes only if all such blocks coincide.
-- No accepted position means one always-false observation suffices.
def factor : List Nat → Nat → List Bool → Option (List Observation)
  | [],_,mask => if mask[0]? = some true then some [] else none
  | n::ns,i,mask => do
    if n = 1 then return ← factor ns (i+1) mask
    let parts := blocks n (mask.length / n) mask
    let some row := parts.find? live | return [test i (List.replicate n false)]
    guard (parts.all fun b => !live b || b == row)
    let more ← factor ns (i+1) (parts.map live)
    return constrain i n row more

-- The direct case keeps the original fixed-check table. No later
-- row can affect this decision, including port and auxiliary rows.
def filters (ns : List Nat) (mask : List Bool) :=
  match single ns with
  | some i => some [test i mask]
  | none => factor ns 0 mask

-- Each nontrivial split at least halves the remaining table. Per bit,
-- allow length, take, drop, pivot, two comparison passes, suffix map,
-- allocation and the projected observation within twelve visits.
def factorFee (ns : List Nat) (w : Nat) :=
  if (single ns).isSome then 0 else 2*ns.length + 24*w

-- Project successive digits of the bounded ranks. A forced position
-- consumes neither a column nor a pass over the ranks.
abbrev links := Blocks.links #[]

def segment (aux : Nat) (ns : List Nat) (mask : List Bool) : Ordered.Segment :=
  ⟨[mask.length],test aux mask :: links aux ns 0 (List.range mask.length),
    fun js => [ChoiceTape.pack ns (js.toList.take ns.length)]⟩

-- Keep the original auxiliary rank whenever it fits. Use sharing
-- only if the unframed rank table itself exceeds public capacity.
def expansion (p : Partial.Reduction) (ns : List Nat) (mask : List Bool) :
    Option Ordered.Segment := do
  let varying := ns.filter (· != 1)
  let refs := (2 + varying.length)*mask.length + varying.sum
  if p.sizes.sum + mask.length ≤ 4095 ∧ budget p.sizes p.tests + refs ≤ 3 * 16384 then
    let dense := segment p.sizes.length ns mask
    let q := Ordered.join p [dense]
    let cost := price q.sizes (clauses q.sizes q.tests)
    if cost.1 ≤ 4096 ∧ cost.2 ≤ 16384 then return dense
  Blocks.compact p ns mask

def extend (p : Partial.Reduction) (ns : List Nat) (mask : List Bool) (old : List Nat) :=
  match filters ns mask with
  | some _ => old
  | none => Ordered.finish (expansion p ns mask).toList old

def lower (p : Partial.Reduction) (ns : List Nat) (mask : List Bool) :
    Option Partial.Reduction := do
  guard (preflight p.sizes p.tests)
  guard (p.sizes.take ns.length = ns ∧ width ns 1 = some mask.length)
  let q ← match filters ns mask with
    | some ts => pure {p with tests := ts ++ p.tests}
    | none => do
      let e ← expansion p ns mask
      pure (Ordered.join p [e])
  guard (preflight q.sizes q.tests)
  return q

#print axioms lower
-- A separate support proof may identify one row even when other
-- visible digits vary. Keep its absolute position in the original table.
def AtRow (i : Nat) (mask : List Bool) (js : List Nat) :=
  ∃ k, js[i]? = some k ∧ mask[k]? = some true

def atRow (p : Partial.Reduction) (i : Nat) (mask : List Bool) :
    Option Partial.Reduction := do
  guard (p.sizes[i]? = some mask.length ∧ 0 < mask.length ∧ mask.length ≤ 4095)
  let q := {p with tests := test i mask :: p.tests}
  guard (preflight q.sizes q.tests)
  return q

#print axioms atRow

end No.ChoiceRelation.Joint
