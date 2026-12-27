import LFSequenceScalar
import LFRelativeJoin

/- Preserve the two written family spines. A differing field may
   demand a particular result of a prior function on a literal input.
   Equal labels never identify the ordinals of two functions. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)

structure Sample where
  row : Nat
  input : Nat
  expected : Nat
  deriving DecidableEq

-- Walking the spines backwards puts requests in source order.
def observeFrom (start count : Nat) : Raw → Raw → List Sample → Option (List Sample)
  | .atom i,.atom j,xs => if i = j ∧ 3 ≤ i then some xs else none
  | .app f (.atom i),.app g (.atom j),xs => do
    guard (i = j ∧ 3 ≤ i)
    observeFrom start count f g xs
  | .app f (.num m),.app g (.num n),xs => do
    guard (m = n ∧ n < 2^256)
    observeFrom start count f g xs
  | .app f (.app (.atom i) (.num m)),.app g (.num n),xs => do
    guard (start+3 ≤ i ∧ i < start+3+count ∧ m < 2^256 ∧ n < 2^256)
    observeFrom start count f g (⟨i-(start+3),m,n⟩::xs)
  | _,_,_ => none

def observe (start count : Nat) (goal actual : Raw) :=
  observeFrom start count goal actual []

-- Closed scalar functions cannot read any globals. The actual prefix
-- enters only when the selected binding is unfolded at its own slot.
def emptyScalar : Eliminators.Signature :=
  ⟨⟨id,fun _ => none,fun _ => none,none⟩,fun _ => none,[],1⟩

-- For the largest body (five nodes), head scans cost 16+10+2,
-- substitution costs 38 and the arithmetic step costs one. Reserve
-- the rest of the charge for shape, input and result checks.
def observationGrant : Nat :=
  let body := 5
  let subst := (1+body) + (2+5*body) + body
  2*(body+3) + subst + 2*body + 1 + 2

def observedCost : Nat := observationGrant + 13

def observedKey (t : Raw) (input : Nat) : Nat := Id.run do
  unless input < 2^256 && Scalar.accepts (.pi .many .nat .nat) t do return 0
  let some ⟨(.num n,_),_⟩ := LFRelative.Conversion.indexHead emptyScalar rfl
    (.app t (.num input)) observationGrant | return 0
  return if n < 2^256 then n+1 else 0

#print axioms observe
#print axioms observedKey
end No.LFSequencePlan
