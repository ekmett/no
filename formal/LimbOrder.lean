import Limbs

/- Compare little-endian magnitudes, starting at the high end.
   Records supply a common width. Canonical integers can compare
   the lengths first because they have no leading zero digit. -/
namespace No.LimbOrder
open Limbs

variable {α : Type} (digit : α → Nat)

private def byDigit (x y : α) := compare (digit x) (digit y)

private theorem tie {xs ys : List α} (x y : α) (size : xs.length = ys.length) :
    List.compareLex (byDigit digit) (xs ++ [x]) (ys ++ [y]) =
      (List.compareLex (byDigit digit) xs ys).then (byDigit digit x y) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [List.compareLex,Ordering.then] at *
    cases byDigit digit x y <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at size
    | cons b ys =>
      simp only [List.cons_append,List.compareLex_cons_cons,Ordering.then_assoc]
      rw [ih (by simpa using size)]

def high (xs ys : List α) := List.compareLex (byDigit digit) xs.reverse ys.reverse

private theorem earlier {base x y u v : Nat} (low : x < base) (smaller : u < v) :
    x + base*u < y + base*v := by
  have h := Nat.mul_le_mul_left base smaller
  rw [Nat.mul_succ] at h
  omega

theorem fixed {base} {xs ys : List α} (size : xs.length = ys.length)
    (hx : ∀ x ∈ xs, digit x < base) (hy : ∀ y ∈ ys, digit y < base) :
    high digit xs ys = compare (value base (xs.map digit)) (value base (ys.map digit)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have lengths := Nat.succ.inj size
      obtain ⟨lx,tx⟩ := List.forall_mem_cons.mp hx
      obtain ⟨ly,ty⟩ := List.forall_mem_cons.mp hy
      rw [high,List.reverse_cons,List.reverse_cons,tie _ _ _ (by simpa using lengths),
        ← high,ih lengths tx ty,List.map_cons,List.map_cons,value,value]
      rcases Nat.lt_trichotomy (value base (xs.map digit)) (value base (ys.map digit)) with h|h|h
      · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (earlier lx h)]
        rfl
      · simp [h,byDigit,Nat.compare_eq_ite_lt]
      · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (earlier ly h)]
        rfl

def Trimmed (xs : List Nat) : Prop := xs.reverse.head? ≠ some 0

theorem lower {base i} {xs : List Nat} (pos : 0 < base) (trim : Trimmed xs)
    (lt : i < xs.length) : base^i ≤ value base xs := by
  generalize h : xs.reverse = ys
  obtain rfl : xs = ys.reverse := by simp [← h]
  cases ys with
  | nil => simp at lt
  | cons z zs =>
    have nonzero : z ≠ 0 := by simpa [Trimmed] using trim
    have pow := Nat.pow_le_pow_right pos (show i ≤ zs.length from by simp at lt; omega)
    have up := Nat.le_mul_of_pos_right (base^zs.length) (Nat.pos_of_ne_zero nonzero)
    rw [List.reverse_cons,concat,List.length_reverse]
    simp only [value,Nat.mul_zero,Nat.add_zero]
    omega

def order (xs ys : List Nat) := (compare xs.length ys.length).then (high id xs ys)

theorem canonical {base} {xs ys : List Nat} (pos : 0 < base)
    (hx : Valid base xs) (hy : Valid base ys) (tx : Trimmed xs) (ty : Trimmed ys) :
    order xs ys = compare (value base xs) (value base ys) := by
  rw [order]
  rcases Nat.lt_trichotomy xs.length ys.length with h|h|h
  · rw [Nat.compare_eq_lt.mpr h,
      Nat.compare_eq_lt.mpr (Nat.lt_of_lt_of_le (fits base hx) (lower pos ty h))]
    rfl
  · simpa [h] using fixed id h (base:=base) hx hy
  · rw [Nat.compare_eq_gt.mpr h,
      Nat.compare_eq_gt.mpr (Nat.lt_of_lt_of_le (fits base hy) (lower pos tx h))]
    rfl

theorem order_eq {xs ys : List Nat} : order xs ys = .eq ↔ xs = ys := by
  have eq : high id xs ys = compare xs.reverse ys.reverse := rfl
  simp [order,eq,Ordering.then_eq_eq]
  exact congrArg List.length

#print axioms fixed
#print axioms lower
#print axioms canonical
#print axioms order_eq
end No.LimbOrder
