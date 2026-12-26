import FreshDraw

/- Saturating the point-mass bound on a finite support gives exact
   counts, including for tapes with multiplicity. -/
namespace No.FreshDraw
open Classical Distance
variable {Ω α : Type} {domain : List α} {s : List Ω} {read : Ω → α}

private theorem upper {d : Nat} (law : Fresh s read d)
    (inside : ∀ ω ∈ s, read ω ∈ domain) (P : α → Prop) :
    d * count s (P ∘ read) ≤ s.length * count domain P := by
  have cover (xs : List α) :
      d * count s (fun ω => read ω ∈ xs) ≤ s.length * xs.length := by
    induction xs with
    | nil => rw [count_zero (by simp),Nat.mul_zero]; exact Nat.zero_le _
    | cons a xs ih =>
      simp only [List.mem_cons,List.length_cons,Nat.mul_succ]
      apply Nat.le_trans (Nat.mul_le_mul_left d (union s))
      rw [Nat.mul_add,Nat.add_comm]
      exact Nat.add_le_add ih (law a)
  rw [← filter_count domain P]
  apply Nat.le_trans _ (cover _)
  exact Nat.mul_le_mul_left _ (mono fun ω h yes =>
    List.mem_filter.mpr ⟨inside ω h,decide_eq_true yes⟩)

theorem supported (law : Fresh s read domain.length) (inside : ∀ ω ∈ s, read ω ∈ domain)
    (P : α → Prop) :
    domain.length * count s (P ∘ read) = s.length * count domain P := by
  have a := upper law inside P
  have b := upper law inside (fun x => ¬P x)
  have sides := congrArg (domain.length*·) (complement s (P ∘ read))
  have other := congrArg (s.length*·) (complement domain P)
  dsimp only [Function.comp_def] at *
  rw [Nat.mul_add,Nat.mul_comm domain.length s.length] at sides
  rw [Nat.mul_add] at other
  omega

-- The distinct support formulation is convenient for field domains.
-- The proof above already accounts for any multiplicities.
theorem exact (law : Fresh s read domain.length) (inside : ∀ ω ∈ s, read ω ∈ domain)
    (_distinct : domain.Nodup) (P : α → Prop) :
    domain.length * count s (P ∘ read) = s.length * count domain P :=
  supported law inside P

#print axioms supported
#print axioms exact
end No.FreshDraw
