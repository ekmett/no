import RawDistinct
import LFRelativeCatalog
import LFSequenceCallback

/- Generate only at an exposed product. Work is shared with the
   enclosing sequence search, including rejected catalog entries.
   Each retained proposal must still pass Spine.pushOperand. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)

def callbacks (ds : Array Entry) (stop : Nat) (q : Kernel.Grade) (a : Raw) (fuel : Nat) :
    Option (List Raw × Nat) := do
  let f+1 := fuel | failure
  let .pi .. := a | return ([],f)
  let (xs,n) ← LFRelative.Catalog.lambdaProposals ds stop q a f
  let mut rev := []
  let mut left := n
  for x in xs do
    let k ← LFRelative.Meter.reserve x left
    left := k.val
    if pureTerm x then rev := x::rev
  guard (left ≤ f)
  return (rev.reverse,left)

-- A proposal cache may distinguish erased from live use. The
-- admission check always receives the original grade.
theorem callbacks_grade (ds : Array Entry) (stop : Nat) {q r : Kernel.Grade}
    (same : q = .zero ↔ r = .zero) (a : Raw) (fuel : Nat) :
    callbacks ds stop q a fuel = callbacks ds stop r a fuel := by
  have h : (q == .zero) = (r == .zero) := Bool.eq_iff_iff.mpr (by simpa using same)
  unfold callbacks LFRelative.Catalog.lambdaProposals
  rw [h]

-- A single extra application can supply a closed argument. Keep each
-- lexical head and operand. Cache only the proposals for this prefix
-- and receiving grade, never the result of checking the nested call.
namespace Nested
private abbrev Work := StateT Nat Option

private def pay (n : Nat) : Work Unit := do
  let fuel ← get
  guard (n ≤ fuel)
  set (fuel-n)

-- Pay before traversing an input type or hashing a key.
private def measure (t : Raw) : Work Nat := do
  let fuel ← get
  let some next := LFRelative.Meter.reserve t fuel | failure
  set next.val
  return (fuel-next.val)/2

private def inputs (ds : Array Entry) (stop : Nat) (erased : Bool) (a : Raw) (size : Nat) :
    Work (List Raw) := do
  pay (stop*(1+size))
  let mut names := []
  for i in [:stop] do
    let some d := ds[i]? | failure
    if d.ty == a then names := Raw.atom (i+3) :: names
  let .pi .. := a | return names.reverse
  let fuel ← get
  let some (terms,left) := callbacks ds stop (if erased then .zero else .one) a fuel | failure
  guard (left < fuel)
  set left
  return names.reverse ++ terms

private def propose (ds : Array Entry) (stop : Nat) (erased : Bool) (goal : Raw) :
    Work (List Raw) := do
  guard (stop ≤ ds.size ∧ stop ≤ 4096)
  let n ← measure goal
  pay (n*(1 + min n 256))
  unless LFRelative.inScope stop goal do return []
  pay (stop*(1+n))
  let mut cache : Std.HashMap (Bool × Raw) (List Raw) := {}
  let mut out := #[]
  for i in [:stop] do
    let some d := ds[i]? | failure
    let .pi q dom cod := d.ty | continue
    -- Equality to a closed goal excludes any use of the current
    -- binder in the codomain, including under further products.
    unless cod == goal do continue
    let size ← measure dom
    pay (3*size)
    let skip := erased || q == .zero
    let key := (skip,dom)
    let args ← match cache[key]? with
      | some xs => pure xs
      | none => do
        let xs ← inputs ds stop skip dom size
        cache := cache.insert key xs
        pure xs
    for x in args do
      let _ ← measure x
      let dim := EventText.CoreReduct.dimensions x
      unless dim.1+2 ≤ 32768 ∧ dim.2+1 ≤ 256 do continue
      guard (out.size < 4096)
      out := out.push (Raw.app (.atom (i+3)) x)
  pay out.size
  return out.toList
end Nested

def nested (ds : Array Entry) (stop : Nat) (q : Kernel.Grade) (a : Raw) (fuel : Nat) :
    Option (List Raw × Nat) := do
  let f+1 := fuel | failure
  let (xs,left) ← (Nested.propose ds stop (q == .zero) a).run f
  guard (left ≤ f)
  return (xs,left)

theorem nested_lt {ds : Array Entry} {stop : Nat} {q : Kernel.Grade} {a : Raw}
    {fuel left : Nat} {xs : List Raw} (hit : nested ds stop q a fuel = some (xs,left)) :
    left < fuel := by
  cases fuel with
  | zero => contradiction
  | succ n =>
    simp [nested,guard,Option.bind_eq_some_iff] at hit
    grind

theorem nested_grade (ds : Array Entry) (stop : Nat) {q r : Kernel.Grade}
    (same : q = .zero ↔ r = .zero) (a : Raw) (fuel : Nat) :
    nested ds stop q a fuel = nested ds stop r a fuel := by
  have h : (q == .zero) = (r == .zero) := Bool.eq_iff_iff.mpr (by simpa using same)
  unfold nested
  rw [h]

#print axioms nested_grade
#print axioms nested_lt
#print axioms nested

#print axioms callbacks_grade
#print axioms callbacks
end No.LFSequencePlan
