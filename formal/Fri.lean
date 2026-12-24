import Polynomial
import Mask

/- Radix-two folds of polynomial functions. All points are nonzero.
   The inverse direction concerns exact agreement, not proximity. -/
namespace No.Fri
open No.Polynomial
variable {F : Type} [Lean.Grind.Field F]

def pair (beta x a b : F) := (a+b)/2 + beta*((a-b)/(2*x))

theorem split {n : Nat} {p : F → F} (h : Degree (2*n+1) p) :
    ∃ e o : F → F, Degree n e ∧ Degree n o ∧
      ∀ x, p x = e (x*x) + x * o (x*x) := by
  induction n generalizing p with
  | zero =>
    cases h with
    | step k g =>
      cases g with
      | constant l => exact ⟨_, _, .constant k, .constant l, fun _ => rfl⟩
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega] at h
    cases h with
    | step k g =>
      cases g with
      | step l f =>
        obtain ⟨e, o, he, ho, eq⟩ := ih f
        refine ⟨_, _, .step k he, .step l ho, ?_⟩
        intro x
        have := eq x
        grind

theorem honest_fold {n : Nat} {p : F → F} (odd : (2 : F) ≠ 0)
    (h : Degree (2*n+1) p) (beta : F) :
    ∃ q : F → F, Degree n q ∧ ∀ x, x ≠ 0 → pair beta x (p x) (p (-x)) = q (x*x) := by
  obtain ⟨e, o, he, ho, eq⟩ := split h
  refine ⟨_, he.add (ho.scale beta), ?_⟩
  intro x nz
  have neg : p (-x) = e (x*x) - x * o (x*x) := by
    rw [eq (-x), show -x * -x = x*x by grind]
    grind
  rw [neg, eq x]
  exact No.fold_pair _ _ x beta nz odd

inductive Rounds : (F → F) → List F → Prop where
  | last (c : F) : Rounds (fun _ => c) []
  | next {p q : F → F} {beta : F} {bs : List F} :
      (∀ x, x ≠ 0 → pair beta x (p x) (p (-x)) = q (x*x)) →
      Rounds q bs → Rounds p (beta :: bs)

/-- Degree strictly below 2^r reaches a constant for every sequence
    of r challenges. No randomness or commitment assumption is needed. -/
theorem complete (odd : (2 : F) ≠ 0) {p : F → F} (bs : List F)
    (h : Degree (2^bs.length-1) p) : Rounds p bs := by
  induction bs generalizing p with
  | nil => cases h; exact .last _
  | cons b bs ih =>
    have nz := Nat.pow_pos (n := bs.length) (by decide : 0 < 2)
    rw [List.length_cons, Nat.pow_succ,
      show 2^bs.length*2-1 = 2*(2^bs.length-1)+1 by omega] at h
    obtain ⟨q, d, eq⟩ := honest_fold odd h b
    exact .next eq (ih d)

theorem square_degree {p : F → F} {n : Nat} (h : Degree n p) :
    Degree (2*n) (fun x => p (x*x)) := by
  induction h with
  | constant k => exact .constant k
  | @step n r k _ ih =>
    have eq : (fun x => k + x*x*r (x*x)) = (fun x => k + x*(0+x*r (x*x))) := by
      funext x
      grind
    rw [eq, show 2*(n+1) = 2*n+1+1 by omega]
    exact .step k (.step 0 ih)

-- A pair of exact polynomial folds determines a low-degree polynomial
-- agreeing at each of the tested opposite pairs.
theorem recover {n : Nat} {a b : F} (diff : a ≠ b) (odd : (2 : F) ≠ 0)
    {p q : F → F} (hp : Degree n p) (hq : Degree n q) :
    ∃ f : F → F, Degree (2*n+1) f ∧
    ∀ x u v, x ≠ 0 → pair a x u v = p (x*x) → pair b x u v = q (x*x) →
      f x = u ∧ f (-x) = v := by
  let o := fun y => (1/(a-b)) * (p y - q y)
  let e := fun y => p y - a*o y
  have ho : Degree n o := (hp.sub hq).scale _
  have he : Degree n e := hp.sub (ho.scale a)
  refine ⟨_, (square_degree he).inc.add (.step 0 (square_degree ho)), ?_⟩
  intro x u v nz left right
  have inv : o (x*x) = (u-v)/(2*x) := by
    unfold o
    rw [← left, ← right]
    unfold pair
    grind
  have even : e (x*x) = (u+v)/2 := by
    unfold e
    rw [inv, ← left]
    unfold pair
    grind
  rw [show -x * -x = x*x by grind, even, inv]
  grind

-- Distances count opposite pairs, not individual cells. An exception
-- list can have duplicates, which only spends more of the budget.
def ClosePairs (xs : List F) (v : F → F) (d r : Nat) : Prop :=
  ∃ (f : F → F) (errors : List F), Degree d f ∧ errors.length ≤ r ∧
    ∀ x ∈ xs, x ∉ errors → f x = v x ∧ f (-x) = v (-x)

def CloseFold (xs : List F) (v : F → F) (d r : Nat) (a : F) : Prop :=
  ∃ (p : F → F) (errors : List F), Degree d p ∧ errors.length ≤ r ∧
    ∀ x ∈ xs, x ∉ errors → pair a x (v x) (v (-x)) = p (x*x)

/-- If the input is farther than 2r bad pairs from every polynomial of
    degree ≤ 2n+1, at most one challenge folds it within r errors of a
    polynomial of degree ≤ n. The factor of two is local to this lemma. -/
theorem unique_close_challenge {xs : List F} {v : F → F} {n r : Nat} {a b : F}
    (odd : (2 : F) ≠ 0) (nonzero : ∀ x ∈ xs, x ≠ 0)
    (far : ¬ ClosePairs xs v (2*n+1) (2*r))
    (left : CloseFold xs v n r a) (right : CloseFold xs v n r b) : a = b := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨p, badA, hp, sizeA, hA⟩ := left
  obtain ⟨q, badB, hq, sizeB, hB⟩ := right
  obtain ⟨f, hf, equal⟩ := recover diff odd hp hq
  apply far
  refine ⟨f, badA ++ badB, hf, by rw [List.length_append]; omega, ?_⟩
  intro x hx good
  exact equal x _ _ (nonzero x hx)
    (hA x hx fun h => good (List.mem_append_left _ h))
    (hB x hx fun h => good (List.mem_append_right _ h))

#print axioms unique_close_challenge
#print axioms honest_fold
#print axioms complete
#print axioms recover
end No.Fri
