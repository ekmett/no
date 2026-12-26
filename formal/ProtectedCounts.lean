import ProverBytes
import DependentMixture

/- Replacing a uniform population by equally many copies of each
   outcome leaves every event fraction unchanged. The multiplicity
   may vary between branches when the branch is chosen first. -/
namespace No.ProtectedCounts
open ProverBytes.Draw (copiesOf)
open LateMask (Close B)
open Distance (count)
variable {I X A : Type} {k q m n : Nat}
set_option exponentiation.threshold 520

theorem count_copies (n : Nat) (xs : List A) (event : A → Prop) :
    count (copiesOf n xs) event = n * count xs event := by
  unfold copiesOf
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,Proximity.count_append,ih,Nat.succ_mul,
      Nat.add_comm]

theorem length_copies (n : Nat) (xs : List A) :
    (copiesOf n xs).length = n * xs.length := by
  rw [copiesOf,List.length_flatten,List.map_replicate,List.sum_replicate_nat]

theorem lift_copies {xs ys : List X} (f : X → List A) (perm : ys.Perm (copiesOf m xs)) :
    (ys.flatMap f).Perm (copiesOf m (xs.flatMap f)) := by
  apply (perm.flatMap_right f).trans
  apply List.Perm.of_eq
  unfold copiesOf
  clear perm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,List.flatMap_append,ih,
      List.replicate_succ,List.flatten_cons]

private theorem copies_iff {xs ys : List A} (pos : 0 < m) :
    Close k q (copiesOf m xs) ys ↔ Close k q xs ys := by
  have scale (event : A → Prop) :
      B * (ys.length * count (copiesOf m xs) event) ≤
        B * ((copiesOf m xs).length * count ys event) +
          k*q*(copiesOf m xs).length * ys.length ↔
      B * (ys.length * count xs event) ≤
        B * (xs.length * count ys event) + k*q*xs.length * ys.length := by
    rw [count_copies,length_copies]
    have cancel (a b : Nat) : a ≤ b ↔ m*a ≤ m*b :=
      ⟨Nat.mul_le_mul_left m,fun h => Nat.le_of_mul_le_mul_left h pos⟩
    conv => rhs; rw [cancel,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_left_comm]
  exact ⟨fun h event => (scale event).mp (h event),fun h event => (scale event).mpr (h event)⟩

theorem close_copies {xs ys xs' : List A} (h : Close k q xs ys)
    (pos : 0 < m) (perm : xs'.Perm (copiesOf m xs)) : Close k q xs' ys :=
  (FrameView.permute ((copies_iff pos).mpr h).symm perm.symm).symm

theorem diagonal {xs ys : List A} (h : Close k q (copiesOf n xs) ys) (pos : 0 < n) :
    Close k q xs ys := (copies_iff pos).mp h

open DependentMixture

private theorem same_width (is : List I) (f : I → List A)
    (fixed : ∀ i ∈ is, (f i).length = m) (live : is ≠ []) :
    width is f = m := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    have head := fixed i List.mem_cons_self
    change Nat.lcm (f i).length (width is f) = m
    rw [head]
    by_cases empty : is = []
    · rw [empty]; exact Nat.lcm_one_right _
    rw [ih (fun j hit => fixed _ (List.mem_cons_of_mem _ hit)) empty,Nat.lcm_self]

theorem uniform_mix (is : List I) (f g : I → List A)
    (pos : ∀ i ∈ is, 0 < (f i).length ∧ 0 < (g i).length)
    (fixed : ∀ i ∈ is, (f i).length = m)
    (near : ∀ i ∈ is, Close k q (f i) (g i)) :
    Close k q (is.flatMap f) (mix is g) := by
  have eq : mix is f = is.flatMap f := by
    rw [mix,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hit
    rw [pad,same_width is f fixed (List.ne_nil_of_mem hit),← fixed i hit,
      Nat.div_self (pos i hit).1,List.replicate_one,List.flatten_singleton]
  rw [← eq]
  exact combine is f g pos near

#print axioms close_copies
#print axioms lift_copies
#print axioms uniform_mix
#print axioms diagonal
end No.ProtectedCounts
