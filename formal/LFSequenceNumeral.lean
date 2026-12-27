import LFSequenceAlias

/- Compare flat family applications without rewriting either term.
   Ordinary equalities and exact natural literals use distinct lists
   even when a numeral coincides with a declaration address. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)

abbrev Requests := List (Nat × Nat)

def numeralMatch (start stop : Nat) : Raw → Raw → Option (Requests × Requests)
  | .atom i,.atom j => do
    guard (i = j ∧ 3 ≤ i ∧ i < stop+3)
    return ([],[])
  | .app f (.atom i),.app g (.atom j) => do
    let (xs,ls) ← numeralMatch start stop f g
    return (← Alias.compare (start+3) (stop-start) i j xs,ls)
  | .app f (.num m),.app g (.num n) => do
    guard (m = n ∧ n < 2^256)
    numeralMatch start stop f g
  | .app f (.atom i),.app g (.num n)
  | .app f (.num n),.app g (.atom i) => do
    guard (start+3 ≤ i ∧ i < stop+3 ∧ n < 2^256)
    let (xs,ls) ← numeralMatch start stop f g
    return (xs,(i-(start+3),n)::ls)
  | _,_ => none

#print axioms numeralMatch
end No.LFSequencePlan
