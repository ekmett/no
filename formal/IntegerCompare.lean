import IntegerPool

/- Ordering of live language words. The inline loop is unsigned.
   Pooled comparisons use signs and reverse the magnitude order
   exactly when both values are negative. -/
namespace No.WordPool.Arithmetic
open AnswerKey

def lessSigned (s : Store) (a b : Word) : Option Bool := do
  if !escaped a && !escaped b then return less a b
  let x ← read s.values a false
  let y ← read s.values b false
  let left := negative x
  if left != negative y then return left
  if left then return smaller (unpack y) (unpack x)
  return smaller (unpack x) (unpack y)

variable {h : Hash} {s : Store} {a b : Word} {x y : Cell}

private theorem positive {x : Cell} (ok : x.Valid) (neg : negative x) :
    number (unpack x) > 0 := by
  have same := (Digits.exact ok.1).2
  change number (unpack x) = x.digits.magnitude at same
  exact same.symm ▸ ok.2 (of_decide_eq_true neg)

private theorem magnitude_order (hx : x.Valid) (hy : y.Valid) :
    (if negative x != negative y then negative x else
      if negative x then smaller (unpack y) (unpack x) else smaller (unpack x) (unpack y)) =
      decide (x.value < y.value) := by
  obtain ⟨tx,vx⟩ := unpack_ok hx
  obtain ⟨ty,vy⟩ := unpack_ok hy
  have left := positive hx
  have right := positive hy
  rw [← vx,← vy]
  apply Bool.eq_iff_iff.mpr
  cases sign : negative x <;> cases other : negative y <;>
    simp [sign,other,integer,smaller_iff tx ty,smaller_iff ty tx] at left right ⊢ <;> omega

theorem lessSigned_eq (live : History h s) (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) :
    lessSigned s a b = some (decide (x.value < y.value)) := by
  rw [lessSigned]
  split
  · next both =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at both
    rw [plain_value ra both.1,plain_value rb both.2]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp [less_iff sa sb])
  · have exact := magnitude_order (live.canonical ra) (live.canonical rb)
    simp only [ra,rb,bind,Option.bind,pure,← exact]
    cases negative x <;> cases negative y <;> rfl

-- Kernel Decision::compare handles both ordered and unequal pairs.
def comparison (s : Store) (lt : Bool) (a b : Word) :=
  if lt then lessSigned s a b else some (a != b)

theorem comparison_eq (live : History h s) (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) (lt) :
    comparison s lt a b =
      some (decide (if lt then x.value < y.value else x.value ≠ y.value)) := by
  cases lt with
  | true => exact lessSigned_eq live sa sb ra rb
  | false =>
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp [live.same sa sb ra rb]

#print axioms lessSigned_eq
#print axioms comparison_eq
end No.WordPool.Arithmetic
