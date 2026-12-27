import LFSequenceFixed
import ChoiceJoint

/- Compose independently funded fixed checks on the same schedule.
   A rank changes with the row widths. The binding positions and the
   terms at those positions must be identical. -/
namespace No.LFSequencePlan.Fixed
set_option autoImplicit false
open LFRelative.Sequence (Schedule)
open ChoiceTape (count pack unpack)

-- Compare each visible column at the same declaration slot. Pay for
-- both array traversals and reserve the original syntax before equality.
def compareColumns : Columns → Columns → List Nat → List Nat → Nat → Option Nat
  | [],[],[],[],fuel => some fuel
  | a::as,b::bs,m::ms,n::ns,fuel => do
    guard (a.size = m ∧ b.size = n ∧ m ≤ n)
    let cost := 1 + 3*m + n
    guard (cost ≤ fuel)
    let left ← a.foldlM (fun s t => (LFRelative.Meter.reserve t s).map Subtype.val) (fuel-cost)
    guard (a.toList = b.toList.take m)
    compareColumns as bs ms ns left
  | _,_,_,_,_ => none

-- No substitution of equal-valued terms. Pull each larger tuple
-- back by its exact digits, and consult the earlier bit only if
-- those digits were all present there.
def unionBits (small large : List Nat) (before now : List Bool) :=
  let prior := before.toArray
  now.zipIdx.map fun (bit,i) => bit ||
    let digits := unpack large i
    ChoiceRelation.inRange small digits && prior[pack small digits]?.getD false

def merge (a b : Columns) (small large : List Nat) (before now : List Bool) :
    Option (List Bool) := do
  guard (small.length = large.length)
  guard (large.length ≤ 4095 ∧ before.length ≤ 4095 ∧ now.length ≤ 4095)
  -- This structural allowance buys no LF replay. It covers the old
  -- bit array, index construction, a digit scan, unpack and pack per
  -- wide rank, and one factorization before ordinary layout limits.
  let fee := 2*small.length + before.length + (5 + 3*large.length)*now.length +
    ChoiceRelation.Joint.factorFee large now.length
  guard (fee ≤ LFRelative.allowance)
  let _ ← compareColumns a b small large (LFRelative.allowance - fee)
  guard (now.length = count large)
  return unionBits small large before now

-- Every derivation fixes a single schedule and start slot. The
-- constructor preserves both original certificates, including grants.
inductive Funded (s : Schedule) (start : Nat) :
    Columns → List Nat → List Bool → Coverage → Prop where
  | paid (cols ns fuel) : Funded s start cols ns (audit s start fuel cols ns).bits
      (audit s start fuel cols ns).coverage
  | union {a b small large before now oldStatus status bits} :
      Funded s start a small before oldStatus →
      Funded s start b large now status →
      merge a b small large before now = some bits →
      Funded s start b large bits .incomplete

#print axioms merge
end No.LFSequencePlan.Fixed
