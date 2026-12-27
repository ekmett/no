import ChoiceGuard

namespace No.ChoiceRelation.Resolved
set_option autoImplicit false

inductive PairTest where
  | lt | ne
  deriving DecidableEq, Hashable

def PairTest.accept : PairTest → Nat → Nat → Bool
  | .lt,a,b => decide (a < b)
  | .ne,a,b => decide (a ≠ b)

structure Pair where
  x : Nat
  y : Nat
  test : PairTest
  deriving DecidableEq, Hashable

structure PairCheck where
  site : Nat
  ordinal : Nat
  guard : Pair
  deriving DecidableEq, Hashable

def PairHolds (ps : List PairCheck) (js keys : List Nat) :=
  ∀ c ∈ ps, js[c.site]? = some c.ordinal →
    ∃ m n, keys[c.guard.x]? = some (m+1) ∧ keys[c.guard.y]? = some (n+1) ∧
      m < 2^256 ∧ n < 2^256 ∧ c.guard.test.accept m n

theorem PairHolds.number {ps : List PairCheck} {js keys : List Nat} {c : PairCheck}
    (ok : PairHolds ps js keys) (mem : c ∈ ps) (active : js[c.site]? = some c.ordinal) :
    ∃ m n, keys[c.guard.x]? = some (m+1) ∧ keys[c.guard.y]? = some (n+1) ∧
      m < 2^256 ∧ n < 2^256 ∧ c.guard.test.accept m n := ok c mem active

#print axioms PairHolds.number
end No.ChoiceRelation.Resolved
