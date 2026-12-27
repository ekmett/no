import ChoiceCompareCompose

/- Classify a row position by the whole Boolean slice at that
   position. Only the auxiliary selector uses representatives.
   Original positions and their existing tests remain independent. -/
namespace No.ChoiceRelation.Joint.Blocks
set_option autoImplicit false
open ChoiceTape (pack unpack)

abbrev Classes := Array (Array Nat)

-- The first digit is least significant. Each slice compares every
-- assignment of the other digits, in the original rank order.
private def group (bits : Array Bool) (step n : Nat) : Array Nat := Id.run do
  let mut seen : Std.TreeMap (List Bool) Nat := {}
  let mut row := #[]
  let rest := List.range (bits.size / n)
  for j in [:n] do
    let slice := rest.map fun r => bits[(r / step * n + j) * step + r % step]?.getD false
    if let some k := seen[slice]? then
      row := row.push k
    else
      seen := seen.insert slice j
      row := row.push j
  return row

-- For a funded mask of width w each varying axis of size n reads
-- w bits. A tree lookup compares O(log n) slices of w/n bits. The
-- product bound w ≤ 4095 permits at most eleven varying axes.
def classes (ns : List Nat) (mask : List Bool) : Classes := Id.run do
  let bits := mask.toArray
  let mut step := 1
  let mut rows := #[]
  for n in ns do
    rows := rows.push (if n = 1 then #[] else group bits step n)
    step := step * n
  return rows

def label (cs : Classes) (i n j : Nat) :=
  match cs[i]? with
  | some row => (row[j]?.getD j) % n
  | none => j

def digits (cs : Classes) : List Nat → Nat → List Nat → List Nat
  | n::ns,i,j::js => label cs i n j :: digits cs ns (i+1) js
  | _,_,_ => []

def code (cs : Classes) (ns : List Nat) (js : List Nat) := pack ns (digits cs ns 0 js)

-- Check canonical membership at every already funded rank. Correctness
-- does not rely on the algorithm that proposes the representatives.
-- These two scans each visit at most w ranks and pack and unpack
-- once over the visible prefix per rank, including forced positions.
def canonical (cs : Classes) (ns : List Nat) (mask : List Bool) : List Bool :=
  mask.zipIdx.map fun (b,j) => b && code cs ns (unpack ns j) == j

def verify (cs : Classes) (ns : List Nat) (mask keep : List Bool) : Bool :=
  let kept := keep.toArray
  mask.zipIdx.all fun (b,j) => kept[code cs ns (unpack ns j)]? == some b

def support (keep : List Bool) : List Nat :=
  let bits := keep.toArray
  (List.range keep.length).filter fun j => bits[j]? == some true

def links (cs : Classes) (aux : Nat) : List Nat → Nat → List Nat → List Observation
  | [],_,_ => []
  | n::ns,i,rs =>
    if n = 1 then links cs aux ns (i+1) rs
    else ⟨⟨i,(List.range n).map (label cs i n)⟩,⟨aux,rs.map (· % n)⟩⟩ ::
      links cs aux ns (i+1) (rs.map (· / n))

def segment (cs : Classes) (aux : Nat) (ns keep : List Nat) : Ordered.Segment :=
  ⟨[keep.length],links cs aux ns 0 keep,
    fun js => [keep.idxOf (code cs ns (js.toList.take ns.length))]⟩

def compact (p : Partial.Reduction) (ns : List Nat) (mask : List Bool) :
    Option Ordered.Segment := do
  let cs := classes ns mask
  let keep := canonical cs ns mask
  guard (verify cs ns mask keep)
  let rs := support keep
  let varying := ns.filter (· != 1)
  guard (!rs.isEmpty && p.sizes.sum + rs.length ≤ 4095 &&
    budget p.sizes p.tests + varying.length*rs.length + varying.sum ≤ 3 * 16384)
  return segment cs p.sizes.length ns rs

#print axioms compact
end No.ChoiceRelation.Joint.Blocks
