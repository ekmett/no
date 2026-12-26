import Fri

/- Count accepting sequences in the idealized experiment with replacement.
   Commitments and the transcript prefix are fixed before the query draw.
   All paths refer to authenticated evaluations. -/
namespace No.Sampling
open No.Fri

-- The full Cartesian power is a proof population. Compiled readers
-- sample individual coordinates without materializing this list.
noncomputable def draws {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => xs.flatMap fun x => (draws xs k).map (x :: ·)

private theorem step_count {α : Type} (ok : α → Bool) (xs : List α) (tails : List (List α)) :
    ((xs.flatMap fun x => tails.map (x :: ·)).filter (fun v => v.all ok)).length =
       (xs.filter ok).length * (tails.filter (fun v => v.all ok)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_map,
        List.length_map]
    cases h : ok x <;> simp [Function.comp_def, h, Nat.succ_mul, Nat.add_comm]

theorem draw_count {α : Type} (ok : α → Bool) (xs : List α) (k : Nat) :
    ((draws xs k).filter (fun v => v.all ok)).length = (xs.filter ok).length ^ k := by
  induction k with
  | zero => simp [draws]
  | succ k ih =>
    rw [draws, step_count, ih, Nat.pow_succ, Nat.mul_comm]

theorem total {α : Type} (xs : List α) (k : Nat) :
    (draws xs k).length = xs.length ^ k := by
  have eq := draw_count (fun _ => true) xs k
  rw [List.filter_eq_self.mpr (by simp [List.all_eq_true]),
      List.filter_eq_self.mpr (by simp)] at eq
  exact eq

variable {F : Type} [Lean.Grind.Field F]

inductive Transcript (F : Type) where
  | constant (c : F)
  | step (v : F → F) (beta : F) (tail : Transcript F)

def values : Transcript F → F → F
  | .constant c => fun _ => c
  | .step v _ _ => v

def bound : Transcript F → Nat
  | .constant _ => 0
  | .step _ _ t => 2 * bound t + 1

def square (xs : List F) := xs.map fun x => x*x

def accepts : Transcript F → F → Prop
  | .constant _, _ => True
  | .step v beta t, x =>
    pair beta x (v x) (v (-x)) = values t (x*x) ∧ accepts t (x*x)

def Exceptional (xs : List F) (v : F → F) (d : Nat) (beta : F) :=
  ¬ ClosePairs xs v (2*d+1) 0 ∧ CloseFold xs v d 0 beta

theorem at_most_one {xs : List F} {v : F → F} {d : Nat} {a b : F}
    (odd : (2:F) ≠ 0) (nz : ∀ x ∈ xs, x ≠ 0)
    (left : Exceptional xs v d a) (right : Exceptional xs v d b) : a = b :=
  unique_close_challenge odd nz left.1 left.2 right.2

def regular : Transcript F → List F → Prop
  | .constant _, _ => True
  | .step v beta t, xs => ¬ Exceptional xs v (bound t) beta ∧ regular t (square xs)

/-- If every sampled path would pass, the entire first layer agrees
    on the paired domain, unless some beta is exceptional. -/
theorem exhaustive {t : Transcript F} {xs : List F}
    (reg : regular t xs) (all : ∀ x ∈ xs, accepts t x) :
    ClosePairs xs (values t) (bound t) 0 := by
  induction t generalizing xs with
  | constant c => exact ⟨_, [], .constant c, by simp, fun _ _ _ => ⟨rfl,rfl⟩⟩
  | step v beta t ih =>
    have tail : ∀ y ∈ square xs, accepts t y := by
      intro y mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact (all x hx).2
    obtain ⟨p, errors, deg, len, exactTail⟩ := ih reg.2 tail
    have empty : errors = [] := List.length_eq_zero_iff.mp (by omega)
    subst errors
    apply Classical.byContradiction
    intro far
    apply reg.1
    refine ⟨far, p, [], deg, by simp, ?_⟩
    intro x hx _
    have sq : x*x ∈ square xs := List.mem_map.mpr ⟨x,hx,rfl⟩
    exact (all x hx).1.trans (exactTail (x*x) sq (by simp)).1.symm

/-- No independence of successive FRI layers is assumed. A successful
    path must pass at every layer. Sampling with replacement is counted
    before the implementation coalesces repeated positions. -/
theorem missed {t : Transcript F} {xs : List F} (k : Nat)
    (ok : F → Bool) (decision : ∀ x ∈ xs, ok x = true ↔ accepts t x)
    (reg : regular t xs) (bad : ¬ ClosePairs xs (values t) (bound t) 0) :
    ((draws xs k).filter (fun v => v.all ok)).length ≤ (xs.length-1)^k := by
  rw [draw_count]
  apply Nat.pow_le_pow_left
  have shorter : (xs.filter ok).length < xs.length := by
    rw [List.length_filter_lt_length_iff_exists]
    apply Classical.byContradiction
    intro no
    apply bad
    apply exhaustive reg
    intro x hx
    apply (decision x hx).mp
    exact Classical.byContradiction fun fail => no ⟨x,hx,fail⟩
  omega

-- Quotient composition and pair authentication can only remove paths.
-- Model a stricter verifier by a Boolean precondition on each path.
theorem stricter {α : Type} {ok check : α → Bool} {xs : List α}
    (only : ∀ x ∈ xs, check x = true → ok x = true) :
    (xs.filter check).length ≤ (xs.filter ok).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := only x (by simp)
    have tail := ih (fun y hy => only y (by simp [hy]))
    cases a : ok x <;> cases b : check x <;> simp [a,b] at * <;> omega

theorem coalesce {α : Type} {xs ys : List α} (ok : α → Bool)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.all ok = ys.all ok := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, same]

-- A failed local equation excludes its entire preimage among the
-- starting points. Repeated squares keep multiplicities, as required
-- when counting original draws rather than distinct child rows.
theorem child_bound {xs : List F} {beta : F} {t : Transcript F} {v : F → F}
    (parent child : F → Bool)
    (hp : ∀ x ∈ xs, parent x = true → accepts (.step v beta t) x)
    (hc : ∀ x ∈ square xs, accepts t x → child x = true) :
    (xs.filter parent).length ≤ ((square xs).filter child).length := by
  rw [square, List.filter_map, List.length_map]
  apply stricter
  intro x hx passed
  exact hc _ (List.mem_map.mpr ⟨x, hx, rfl⟩) (hp x hx passed).2

theorem misses_at_least {α : Type} {xs : List α} (ok : α → Bool) (k count : Nat)
    (failures : count ≤ (xs.filter (fun x => !(ok x))).length) :
    ((draws xs k).filter (fun v => v.all ok)).length ≤ (xs.length-count)^k := by
  have split : (xs.filter ok).length + (xs.filter (fun x => !(ok x))).length =
      xs.length := by
    clear failures
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : ok x <;> simp [h] <;> omega
  rw [draw_count]
  exact Nat.pow_le_pow_left (by omega) k

#print axioms coalesce
#print axioms child_bound
#print axioms misses_at_least
#print axioms draw_count
#print axioms total
#print axioms at_most_one
#print axioms exhaustive
#print axioms missed
end No.Sampling
