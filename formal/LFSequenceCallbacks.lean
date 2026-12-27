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

#print axioms callbacks_grade
#print axioms callbacks
end No.LFSequencePlan
