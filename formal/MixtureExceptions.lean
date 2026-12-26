import DependentMixture

/- An exceptional index contributes at most one unit of event error.
   Its probability is measured on the original index population, even
   when the branch sizes on the two sides differ. -/
namespace No.DependentMixture
open Classical Distance LateMask
variable {I A : Type}
set_option exponentiation.threshold 520

private noncomputable def rate (bad : I → Prop) (q : Nat) (i : I) :=
  q + if bad i then B else 0

private theorem amount (is : List I) (bad : I → Prop) (q : Nat) :
    total is (rate bad q) = q * is.length + B * count is bad := by
  induction is with
  | nil => simp [total,count]
  | cons i is ih =>
    rw [total,rate,ih,List.length_cons,Nat.mul_succ,Distance.cons,Nat.mul_add B]
    by_cases hit : bad i <;> simp only [hit,if_true,if_false,Nat.mul_zero,Nat.mul_one] <;> omega

private theorem arbitrary (q : Nat) (xs ys : List A) : Close 1 (q + B) xs ys := by
  intro P
  have le : count xs P ≤ xs.length := by
    rw [← Distance.filter_count]
    exact List.length_filter_le ..
  apply Nat.le_trans (Nat.mul_le_mul_left B (Nat.mul_le_mul_left ys.length le))
  apply Nat.le_trans _ (Nat.le_add_left ..)
  rw [Nat.one_mul,Nat.mul_comm ys.length,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

theorem except (is : List I) (r s : I → List A) (bad : I → Prop) {q G : Nat}
    (budget : 2^256 * count is bad ≤ G * is.length)
    (positive : ∀ i ∈ is, 0 < (r i).length ∧ 0 < (s i).length)
    (law : ∀ i ∈ is, ¬bad i → Close 1 q (r i) (s i)) :
    Close 1 (q + 2^256 * G) (mix is r) (mix is s) := by
  apply combine_total is r s (rate bad q) _ positive
  · intro i mem
    rw [rate]
    split
    · exact arbitrary _ _ _
    · rename_i safe
      rw [Nat.add_zero]
      exact law i mem safe
  · rw [amount,Nat.add_mul]
    apply Nat.add_le_add_left
    rw [Nat.mul_assoc]
    have cost := Nat.mul_le_mul_left (2^256) budget
    rw [← Nat.mul_assoc] at cost
    exact cost

#print axioms except
end No.DependentMixture
