import Std

/- Counting on finite lists. Positions have multiplicity unless Nodup
   is explicitly required. This file has no field or probability axioms. -/
namespace No.Distance
open Classical
variable {α β : Type}

def total : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

noncomputable def count (xs : List α) (P : α → Prop) :=
  total xs (fun x => if P x then 1 else 0)

theorem cons (x : α) (xs : List α) (P : α → Prop) :
    count (x :: xs) P = (if P x then 1 else 0) + count xs P := rfl

theorem mono {P Q : α → Prop} {xs : List α} (h : ∀ x ∈ xs, P x → Q x) :
    count xs P ≤ count xs Q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    rw [cons, cons]
    split <;> split <;> grind

theorem union {P Q : α → Prop} (xs : List α) :
    count xs (fun x => P x ∨ Q x) ≤ count xs P + count xs Q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [cons, cons, cons]; split <;> split <;> split <;> grind

theorem complement (xs : List α) (P : α → Prop) :
    count xs P + count xs (fun x => ¬P x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons, cons, List.length_cons]; split <;> grind

theorem filter_count (xs : List α) (P : α → Prop) :
    (xs.filter (fun x => decide (P x))).length = count xs P := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons]; by_cases ok : P x <;> simp [ok, ih, Nat.add_comm]

theorem count_zero {xs : List α} {P : α → Prop} (no : ∀ x ∈ xs, ¬P x) :
    count xs P = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons, if_neg (no x (by simp)), ih (fun y hy => no y (by simp [hy]))]

theorem unique {xs : List α} {P : α → Prop} (sep : xs.Nodup)
    (one : ∀ x ∈ xs, ∀ y ∈ xs, P x → P y → x = y) :
    count xs P ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp sep
    rw [cons]
    split
    · rename_i good
      have none : count xs P = 0 := count_zero (by
        intro y hy py
        have eq := one x (by simp) y (by simp [hy]) good py
        exact fresh (eq ▸ hy))
      omega
    · have := ih tail (fun a ha b hb => one a (by simp [ha]) b (by simp [hb]))
      omega

theorem sum_upper {xs : List α} {f : α → Nat} {r : Nat} (h : ∀ x ∈ xs, f x ≤ r) :
    total xs f ≤ xs.length * r := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (by simp [hy])) (h x (by simp))

theorem sum_lower {xs : List α} {P : α → Prop} {f : α → Nat} {r : Nat}
    (h : ∀ x ∈ xs, P x → r ≤ f x) : count xs P * r ≤ total xs f := by
  induction xs with
  | nil => simp [count, total]
  | cons x xs ih =>
    rw [cons, total, Nat.add_mul]
    refine Nat.add_le_add ?_ (ih fun y hy => h y (by simp [hy]))
    split
    · rename_i yes
      simpa using h x (by simp) yes
    · simp

theorem exchange (xs : List α) (ys : List β) (bad : α → β → Prop) :
    total xs (fun x => count ys (bad x)) =
      total ys (fun y => count xs (fun x => bad x y)) := by
  induction xs with
  | nil =>
    simp [count, total]
    induction ys with
    | nil => rfl
    | cons _ _ ih => rw [total, Nat.zero_add]; exact ih
  | cons x xs ih =>
    rw [total, ih]
    clear ih
    induction ys with
    | nil => simp [count, total]
    | cons y ys ih =>
      rw [cons, total, total, cons]
      omega

/-- If every bad row agrees with at most one challenge and each column
    has at most r errors, r+2 distinct challenges force at most r bad rows. -/
theorem matrix {xs : List α} {cs : List β} {r : Nat} (sep : cs.Nodup)
    (many : r+1 < cs.length) (wrong : α → Prop) (bad : α → β → Prop)
    (column : ∀ c ∈ cs, count xs (fun x => bad x c) ≤ r)
    (row : ∀ x ∈ xs, wrong x → ∀ a ∈ cs, ∀ b ∈ cs, ¬bad x a → ¬bad x b → a = b) :
    count xs wrong ≤ r := by
  have lower : count xs wrong * (cs.length-1) ≤ total xs (fun x => count cs (bad x)) :=
    sum_lower (by
      intro x hx wrong_x
      have one := unique (P := fun c => ¬bad x c) sep (row x hx wrong_x)
      have := complement cs (bad x)
      omega)
  rw [exchange] at lower
  have bound := Nat.le_trans lower (sum_upper column)
  apply Nat.le_of_not_gt
  intro lt
  have x := Nat.le_trans (Nat.mul_le_mul_right (cs.length-1) lt) bound
  have len : cs.length = (cs.length-1)+1 := by omega
  rw [Nat.succ_mul] at x
  have eq : cs.length * r = (cs.length-1)*r + r := by
    calc
      _ = (cs.length - 1 + 1)*r := congrArg (· * r) len
      _ = _ := Nat.succ_mul _ _
  rw [eq, Nat.mul_comm r] at x
  omega

#print axioms matrix
end No.Distance
