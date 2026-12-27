import ChoiceResolved

namespace No.ChoiceRelation.Resolved
set_option autoImplicit false

inductive Comparison where
  | below (limit : Nat)
  | above (limit : Nat)
  | unequal (other : Nat)
  deriving DecidableEq, Hashable

def Comparison.accept : Comparison → Nat → Bool
  | .below k,n => decide (n < k)
  | .above k,n => decide (k < n)
  | .unequal k,n => decide (n ≠ k)

structure Guard where
  row : Nat
  test : Comparison
  deriving DecidableEq, Hashable

-- Only the positive interval reserved for bounded literals is numeric.
-- A missing value, an opaque name or a stopped application cannot pass.
def Guard.allows (g : Guard) (v : Nat) : Bool :=
  decide (0 < v ∧ v < 2^256+1) && g.test.accept (v-1)

structure GuardCheck where
  site : Nat
  ordinal : Nat
  guard : Guard
  deriving DecidableEq, Hashable

def Holds (conditions : List GuardCheck) (js keys : List Nat) :=
  ∀ c ∈ conditions, js[c.site]? = some c.ordinal →
    ∃ v, keys[c.guard.row]? = some v ∧ c.guard.allows v

#print axioms Holds
end No.ChoiceRelation.Resolved
