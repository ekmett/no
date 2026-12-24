import Std

/- Degree bounds on polynomial functions, expressed by Horner expansions.
   The field may be finite. We never infer coefficient equality from
   extensional equality without enough distinct points. -/
namespace No.Polynomial
variable {F : Type} [Lean.Grind.Field F]

inductive Degree : Nat → (F → F) → Prop where
  | constant (k : F) : Degree 0 (fun _ => k)
  | step {n : Nat} {p : F → F} (k : F) (h : Degree n p) :
      Degree (n+1) (fun x => k + x * p x)

variable {m n : Nat} {p q : F → F}

theorem const (n : Nat) (k : F) : Degree n (fun _ : F => k) := by
  induction n generalizing k with
  | zero => exact .constant k
  | succ n ih =>
    have h := Degree.step k (ih 0)
    have eq : (fun x : F => k + x * 0) = (fun _ => k) := by funext x; grind
    rw [eq] at h
    exact h

theorem Degree.inc (h : Degree n p) : Degree (n+1) p := by
  induction h with
  | constant k => exact const 1 k
  | step k _ ih => exact .step k ih

theorem Degree.weaken (h : Degree m p) (le : m ≤ n) : Degree n p := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.inc

theorem Degree.scale (h : Degree n p) (a : F) : Degree n (fun x => a * p x) := by
  induction h with
  | constant k => exact .constant (a*k)
  | @step n r k _ ih =>
    have eq : (fun x => a * (k + x * r x)) = (fun x => a*k + x * (a * r x)) := by
      funext x
      grind
    rw [eq]
    exact .step _ ih

theorem Degree.add (h : Degree n p) (g : Degree n q) : Degree n (fun x => p x + q x) := by
  induction h generalizing q with
  | constant k =>
    cases g with
    | constant l => exact .constant (k+l)
  | @step n r k _ ih =>
    cases g with
    | @step _ s l hs =>
      have eq : (fun x => k + x * r x + (l + x * s x)) =
          (fun x => k+l + x * (r x + s x)) := by
        funext x
        grind
      rw [eq]
      exact .step _ (ih hs)

theorem Degree.sub (h : Degree n p) (g : Degree n q) : Degree n (fun x => p x - q x) := by
  have eq : (fun x => p x - q x) = (fun x => p x + (-1) * q x) := by
    funext x
    grind
  rw [eq]
  exact h.add (g.scale (-1))

theorem Degree.mul (h : Degree m p) (g : Degree n q) :
    Degree (m+n) (fun x => p x * q x) := by
  induction h with
  | constant k => simpa using g.scale k
  | @step m r k _ ih =>
    have eq : (fun x => (k + x * r x) * q x) =
        (fun x => k * q x + (0 + x * (r x * q x))) := by
      funext x
      grind
    rw [eq, Nat.succ_add]
    exact ((g.scale k).weaken (by omega)).add (.step 0 ih)

theorem power (n : Nat) : Degree n (fun x : F => x^n) := by
  induction n with
  | zero =>
    have eq : (fun x : F => x^0) = (fun _ => 1) := by funext x; grind
    rw [eq]
    exact .constant _
  | succ n ih =>
    have eq : (fun x : F => x^(n+1)) = (fun x => 0 + x * x^n) := by
      funext x
      rw [Lean.Grind.Semiring.pow_succ]
      grind
    rw [eq]
    exact .step 0 ih

-- Synthetic division by X-a with the remainder evaluated at a.
theorem Degree.split (h : Degree n p) (a : F) :
    ∃ r, Degree (n-1) r ∧ ∀ x, p x = p a + (x-a) * r x := by
  induction h with
  | constant k =>
    exact ⟨fun _ => 0, .constant _, by intro x; grind⟩
  | @step n s k hs ih =>
    cases n with
    | zero =>
      cases hs with
      | constant c =>
        exact ⟨fun _ => c, .constant _, by intro x; grind⟩
    | succ n =>
      obtain ⟨r, hr, eq⟩ := ih
      refine ⟨fun x => s a + x * r x, .step _ hr, ?_⟩
      intro x
      have := eq x
      grind

theorem Degree.zeros (h : Degree n p) (xs : List F)
    (distinct : xs.Nodup) (more : n < xs.length)
    (root : ∀ x ∈ xs, p x = 0) : ∀ x, p x = 0 := by
  induction xs generalizing n p with
  | nil => simp at more
  | cons a xs ih =>
    have atA := root a (by simp)
    cases n with
    | zero =>
      cases h
      exact fun _ => atA
    | succ n =>
      obtain ⟨r, hr, eq⟩ := h.split a
      obtain ⟨fresh, sep⟩ := List.nodup_cons.mp distinct
      have vanish : ∀ x ∈ xs, r x = 0 := by
        intro x hx
        have ne : x ≠ a := by intro same; subst x; contradiction
        have hx0 := root x (by simp [hx])
        have := eq x
        grind
      have all := ih hr sep (by simpa using more) vanish
      intro x
      rw [eq, all, atA]
      grind

#print axioms Degree.mul
#print axioms Degree.split
#print axioms Degree.zeros
end No.Polynomial
