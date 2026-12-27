import LFRelativeSequence

/- Unary natural functions are stored as original LF syntax. An index
   is an actual numeral, never a table ordinal or a reduced value. -/
namespace No.LFSequencePlan.Scalar
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)

def accepts (goal term : Raw) : Bool :=
  match goal,term with
  | .pi q .nat .nat,.lam (.var 0) => decide (q ≠ .zero)
  | .pi q .nat .nat,.lam (.num n) => decide (q ≠ .one ∧ n < 2^256)
  | .pi q .nat .nat,.lam (.app (.app op (.var 0)) (.num n))
  | .pi q .nat .nat,.lam (.app (.app op (.num n)) (.var 0)) =>
    decide (q ≠ .zero ∧ (op = .add ∨ op = .mul) ∧ n < 2^256)
  | .pi q .nat .nat,.lam (.app (.app op (.var 0)) (.var 0)) =>
    decide (q = .many ∧ (op = .add ∨ op = .mul))
  | _,_ => false

-- The caller supplies and meters the visible literal inventory.
def terms (q : Grade) (ns : List Nat) : List Raw :=
  let start := if q = .zero then [] else [Raw.lam (.var 0)]
  start ++ ns.flatMap fun n =>
    if n < 2^256 then
      let k := if q = .one then [] else [Raw.lam (.num n)]
      if q = .zero then k else
        [Raw.add,Raw.mul].flatMap (fun op =>
          [.lam (.app (.app op (.var 0)) (.num n)),
           .lam (.app (.app op (.num n)) (.var 0))]) ++ k
    else []

-- Repeated inputs introduce no new numeral. Append these choices
-- separately so an earlier fitting row can be kept intact.
def repeats (q : Grade) : List Raw :=
  if q = .many then
    [Raw.add,Raw.mul].map fun op => .lam (.app (.app op (.var 0)) (.var 0))
  else []

#print axioms repeats
#print axioms accepts
#print axioms terms
end No.LFSequencePlan.Scalar
