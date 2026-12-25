import Index

/- Invert a unary natural index. The caller resolves every other variable
   first, so all remaining occurrences denote the same unknown. -/
namespace No.Index.Ix

def diag (e : Ix) (x : Nat) := eval (fun _ => x) e

def Increasing (e : Ix) := ∀ i j, i < j → e.diag i < e.diag j

theorem diag_mono (e : Ix) {i j} (h : i ≤ j) : e.diag i ≤ e.diag j := by
  induction e with
  | var => exact h
  | lit => exact Nat.le_refl _
  | add _ _ l r => exact Nat.add_le_add l r
  | mul _ _ l r => exact Nat.mul_le_mul l r

private theorem add_diag (a b : Ix) (x) : (a.add b).diag x = a.diag x + b.diag x := rfl
private theorem mul_diag (a b : Ix) (x) : (a.mul b).diag x = a.diag x * b.diag x := rfl

-- A zero factor can hide arbitrarily many syntactic occurrences.
-- If both factors grow, the later value of either is strictly positive.
theorem dichotomy (e : Ix) : (∀ n, e.diag n = e.diag 0) ∨ e.Increasing := by
  induction e with
  | lit => exact .inl fun _ => rfl
  | var => exact .inr fun _ _ h => h
  | add a b la lb =>
    rcases la with l | l
    · rcases lb with r | r
      · exact .inl fun n => by rw [add_diag,add_diag,l n,r n]
      · exact .inr fun i j h =>
          Nat.add_lt_add_of_le_of_lt (a.diag_mono (Nat.le_of_lt h)) (r i j h)
    · exact .inr fun i j h =>
        Nat.add_lt_add_of_lt_of_le (l i j h) (b.diag_mono (Nat.le_of_lt h))
  | mul a b la lb =>
    rcases la with l | l
    · by_cases zero : a.diag 0 = 0
      · exact .inl fun n => by simp [mul_diag,l n,zero]
      rcases lb with r | r
      · exact .inl fun n => by rw [mul_diag,mul_diag,l n,r n]
      · right
        intro i j h
        rw [mul_diag,mul_diag,l i,l j]
        exact Nat.mul_lt_mul_of_pos_left (r i j h) (Nat.pos_of_ne_zero zero)
    · rcases lb with r | r
      · by_cases zero : b.diag 0 = 0
        · exact .inl fun n => by simp [mul_diag,r n,zero]
        right
        intro i j h
        rw [mul_diag,mul_diag,r i,r j]
        exact Nat.mul_lt_mul_of_pos_right (l i j h) (Nat.pos_of_ne_zero zero)
      · right
        intro i j h
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (a.diag i) (b.diag_mono (Nat.le_of_lt h)))
          (Nat.mul_lt_mul_of_pos_right (l i j h) (Nat.zero_lt_of_lt (r i j h)))

theorem Increasing.bound {e : Ix} (h : e.Increasing) (i : Nat) : i ≤ e.diag i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (h n _ (Nat.lt_succ_self _))

-- Saturate each operation separately. A multiplication sees operands
-- of at most the cap's width, even for repeated squaring.
def capped (cap x : Nat) : Ix → Nat
  | .var _ => min cap x
  | .lit n => min cap n
  | .add a b => min cap (capped cap x a + capped cap x b)
  | .mul a b => min cap (capped cap x a * capped cap x b)

private theorem cap_mul (k a b : Nat) : min k (min k a * b) = min k (a*b) := by
  rcases Nat.le_total a k with small | large
  · rw [Nat.min_eq_right small]
  rw [Nat.min_eq_left large]
  cases b with
  | zero => simp
  | succ b =>
    have pos := Nat.succ_pos b
    rw [Nat.min_eq_left (Nat.le_mul_of_pos_right k pos),
      Nat.min_eq_left (Nat.le_trans large (Nat.le_mul_of_pos_right a pos))]

theorem capped_eq (e : Ix) (k x : Nat) : capped k x e = min k (e.diag x) := by
  induction e with
  | lit | var => rfl
  | add a b l r => rw [capped,l,r,add_diag]; omega
  | mul a b l r =>
    rw [capped,l,r,mul_diag,cap_mul,Nat.mul_comm,cap_mul,Nat.mul_comm (b.diag x)]

-- During each search step the closed interval shrinks to at most half
-- its former width. The fuel counts probes, not possible input values.
private def bisect (e : Ix) (target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if capped (target+1) mid e < target then bisect e target fuel (mid+1) hi
      else bisect e target fuel lo mid
    else lo

private theorem boundary {e : Ix} {target lo : Nat}
    (before : ∀ i, i < lo → e.diag i < target) (endPoint : target ≤ e.diag lo) :
    ∀ i, i < lo ↔ e.diag i < target := by
  intro i
  refine ⟨before i,fun lt => ?_⟩
  by_cases ge : lo ≤ i
  · have := e.diag_mono ge; omega
  · omega

private theorem bisect_spec {e target fuel lo hi}
    (bounds : lo ≤ hi) (width : hi - lo < 2^fuel)
    (before : ∀ i, i < lo → e.diag i < target)
    (endPoint : target ≤ e.diag hi) :
    ∀ i, i < bisect e target fuel lo hi ↔ e.diag i < target := by
  induction fuel generalizing lo hi with
  | zero =>
    have eq : lo = hi := by simp at width; omega
    exact boundary before (eq.symm ▸ endPoint)
  | succ n ih =>
    by_cases openRange : lo < hi
    · rw [Nat.pow_succ] at width
      let mid := (lo+hi)/2
      by_cases lt : capped (target+1) mid e < target
      · simp only [bisect,if_pos openRange,show (lo+hi)/2 = mid from rfl,if_pos lt]
        rw [capped_eq] at lt
        refine ih (by omega) (by omega) ?_ endPoint
        intro i h
        have := e.diag_mono (show i ≤ mid by omega)
        omega
      · simp only [bisect,if_pos openRange,show (lo+hi)/2 = mid from rfl,if_neg lt]
        rw [capped_eq] at lt
        exact ih (by omega) (by omega) before (by omega)
    · simp only [bisect,if_neg openRange]
      exact boundary before (by rwa [show lo = hi by omega])

def lowerBound (e : Ix) (target : Nat) :=
  bisect e target (target.log2+1) 0 target

theorem lowerBound_iff {e : Ix} (h : e.Increasing) (target i : Nat) :
    i < e.lowerBound target ↔ e.diag i < target := by
  have size : target < 2^(target.log2+1) := by
    by_cases zero : target = 0
    · subst target; decide
    exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
  exact bisect_spec (Nat.zero_le _) (by simpa using size)
    (fun i h => False.elim (Nat.not_lt_zero _ h)) (h.bound target) i

-- Two probes detect constant functions and ranges entirely above the
-- target. The final equality rejects holes in a strictly increasing image.
-- One capped traversal per step gives at most target.log2 + 4 traversals.
-- A compatibility test after a miss takes one additional traversal.
def inverse (e : Ix) (target : Nat) : Option Nat := do
  guard (capped (target+1) 0 e < capped (target+1) 1 e)
  let n := e.lowerBound target
  guard (capped (target+1) n e = target)
  return n

def compatible (e : Ix) (target : Nat) : Bool :=
  capped (target+1) 0 e == target

private theorem Increasing.unique {e : Ix} (h : e.Increasing) {target n}
    (hit : e.diag n = target) (m) (also : e.diag m = target) : m = n := by
  rcases Nat.lt_trichotomy m n with lt | eq | gt
  · have := h _ _ lt; omega
  · exact eq
  · have := h _ _ gt; omega

private theorem lowerBound_eq {e : Ix} (h : e.Increasing) {n target}
    (hit : e.diag n = target) : e.lowerBound target = n := by
  have endPoint := lowerBound_iff h target (e.lowerBound target)
  have bound := lowerBound_iff h target n
  by_cases lt : e.lowerBound target < n
  · have := h _ _ lt; omega
  · omega

theorem inverse_iff {e : Ix} {target n : Nat} :
    e.inverse target = some n ↔ e.diag n = target ∧ ∀ m, e.diag m = target → m = n := by
  simp [inverse,guard,Option.bind_eq_some_iff,capped_eq]
  rcases e.dichotomy with constant | rising
  · simp only [constant]
    constructor
    · intro impossible; omega
    · rintro ⟨value,unique⟩
      have := unique (n+1) value
      omega
  · constructor
    · rintro ⟨_,test,rfl⟩
      have hit : e.diag (e.lowerBound target) = target := by omega
      exact ⟨hit,rising.unique hit⟩
    · rintro ⟨hit,_⟩
      rw [lowerBound_eq rising hit]
      have := rising 0 1 (by decide)
      have := e.diag_mono (Nat.zero_le n)
      omega

theorem inverse_bound {e : Ix} {target n : Nat} (h : e.inverse target = some n) :
    n ≤ target := by
  obtain ⟨hit,unique⟩ := inverse_iff.mp h
  rcases e.dichotomy with constant | rising
  · have := unique (n+1) (by rw [constant,← constant n,hit])
    omega
  · rw [← hit]; exact rising.bound n

-- After a miss the remaining fiber is either empty or all naturals.
-- Only in this context does the test at zero suffice.
private theorem all_of_miss {e : Ix} {target n} (miss : e.inverse target = none)
    (hit : e.diag n = target) (m : Nat) : e.diag m = target := by
  rcases e.dichotomy with constant | rising
  · exact (constant m).trans ((constant n).symm.trans hit)
  · have found := inverse_iff.mpr ⟨hit,rising.unique hit⟩
    rw [miss] at found
    contradiction

theorem constant_iff {e : Ix} {target : Nat} (miss : e.inverse target = none) :
    e.compatible target = true ↔ ∀ n, e.diag n = target := by
  simp only [compatible,beq_iff_eq,capped_eq]
  constructor
  · intro ok
    exact all_of_miss (n := 0) miss (by omega)
  · intro all
    rw [all 0]; omega

theorem compatible_iff {e : Ix} {target : Nat} (miss : e.inverse target = none) :
    e.compatible target = true ↔ ∃ n, e.diag n = target := by
  rw [constant_iff miss]
  exact ⟨fun all => ⟨0,all 0⟩,fun ⟨_,hit⟩ => all_of_miss miss hit⟩

-- Syntactic repetitions can yield a unique solution, an image gap,
-- or an unconstrained variable hidden below a zero factor.
private def square := Ix.mul (.var 0) (.var 0)
example : square.inverse 81 = some 9 ∧ square.inverse 82 = none ∧
    square.compatible 82 = false := by decide
example : (square.mul (.lit 0)).inverse 0 = none ∧
    (square.mul (.lit 0)).compatible 0 = true := by decide
example : square.inverse 0 = some 0 := by decide

#print axioms dichotomy
#print axioms capped_eq
#print axioms lowerBound_iff
#print axioms inverse_iff
#print axioms inverse_bound
#print axioms compatible_iff
#print axioms constant_iff
end No.Index.Ix
