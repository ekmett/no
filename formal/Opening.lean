import Polynomial
import Composition

/- Root-of-unity interpolation and the out-of-domain quotient test.
   Each row is keyed by its evaluation point in this model. -/
namespace No.Opening
open Polynomial Composition
variable {F : Type} [Lean.Grind.Field F]

def count : Nat → F
  | 0 => 0
  | n+1 => count n + 1

def divided : Nat → F → F → F
  | 0, _, _ => 0
  | n+1, a, z => a^n + z * divided n a z

theorem divided_degree (n : Nat) (a : F) : Degree (n-1) (divided n a) := by
  cases n with
  | zero => exact .constant 0
  | succ n =>
    induction n with
    | zero =>
      have eq : divided 1 a = fun _ => a^0 := by
        funext x
        rw [divided, divided]
        grind
      rw [eq]
      exact .constant _
    | succ n ih => exact .step _ ih

theorem geometric (n : Nat) (a z : F) : (z-a)*divided n a z = z^n - a^n := by
  induction n with
  | zero => rw [divided]; grind
  | succ n ih =>
    rw [divided, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ a]
    grind

theorem diagonal (n : Nat) (a : F) : a * divided n a a = count n * a^n := by
  induction n with
  | zero => rw [divided, count]; grind
  | succ n ih =>
    rw [divided, count, Lean.Grind.Semiring.pow_succ]
    grind

def interpolate (n : Nat) (v : F → F) : List F → F → F
  | [], _ => 0
  | a :: xs, z => (v a * a / count n) * divided n a z + interpolate n v xs z

theorem degree (n : Nat) (v : F → F) (xs : List F) :
    Degree (n-1) (interpolate n v xs) := by
  induction xs with
  | nil => exact const _ _
  | cons a xs ih => exact ((divided_degree n a).scale _).add ih

theorem hits {n : Nat} {xs : List F} (v : F → F)
    (nonzero : (count n : F) ≠ 0) (sep : xs.Nodup)
    (roots : ∀ a ∈ xs, a ^ n = 1) (z : F) (hz : z^n = 1) :
    (z ∈ xs → interpolate n v xs z = v z) ∧
    (z ∉ xs → interpolate n v xs z = 0) := by
  induction xs with
  | nil => simp [interpolate]
  | cons a xs ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp sep
    have ha := roots a (by simp)
    obtain ⟨hit, miss⟩ := ih distinct (fun b hb => roots b (by simp [hb]))
    rw [interpolate]
    by_cases eq : z = a
    · subst z
      rw [miss fresh]
      have := diagonal n a
      grind
    · have zero : divided n a z = 0 := by
        have := geometric n a z
        grind
      rw [zero]
      simp [eq]
      grind

def barycentric (n : Nat) (v : F → F) : List F → F → F
  | [], _ => 0
  | a :: xs, z => ((z^n-1) / count n) * (a/(z-a)) * v a + barycentric n v xs z

theorem eval {n : Nat} {xs : List F} (v : F → F) (z : F)
    (roots : ∀ a ∈ xs, a^n = 1) (outside : z^n ≠ 1) :
    barycentric n v xs z = interpolate n v xs z := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := roots a (by simp)
    have ne : z ≠ a := by intro h; apply outside; rw [h, ha]
    have h := geometric n a z
    rw [barycentric, interpolate, ih (fun b hb => roots b (by simp [hb]))]
    grind

theorem agreement {n : Nat} {xs : List F} {p : F → F} (v : F → F) (z : F)
    (positive : 0 < n) (nonzero : (count n : F) ≠ 0) (sep : xs.Nodup)
    (length : xs.length = n) (roots : ∀ a ∈ xs, a^n = 1) (outside : z^n ≠ 1)
    (small : Degree (n-1) p) (rows : ∀ a ∈ xs, p a = v a) :
    barycentric n v xs z = p z := by
  rw [eval v z roots outside]
  have same := ((degree n v xs).sub small).zeros xs sep (by omega) (by
    intro a ha
    have := (hits v nonzero sep roots a (roots a ha)).1 ha
    rw [this, rows a ha]
    grind)
  have := same z
  grind

-- If the divided difference fits the claimed degree on enough points,
-- the claimed opening is necessarily the actual value at z.
theorem opening {n : Nat} {xs : List F} {p : F → F} {z c : F}
    (sep : xs.Nodup) (enough : 2*n < xs.length)
    (away : ∀ x ∈ xs, x ≠ z) (small : Degree (n-1) p)
    (check : Fits xs (2*n-1) (fun x => (p x-c) / (x-z))) (positive : 0 < n) :
    p z = c := by
  obtain ⟨q, hq, eq⟩ := check
  have linear : Degree 1 (fun x : F => x-z) := by
    have e : (fun x : F => x-z) = (fun x => -z + x*1) := by funext x; grind
    rw [e]
    exact .step _ (.constant _)
  have num := (small.sub (const _ c)).weaken (by omega : n-1 ≤ 2*n)
  have diff := num.sub ((linear.mul hq).weaken (by omega))
  have all := diff.zeros xs sep enough (by
    intro x hx
    have ne := away x hx
    rw [eq x hx]
    grind)
  have := all z
  grind

/-- A single fixed incorrect trace polynomial can open consistently
    with the committed rows at fewer than n distinct outside challenges.
    The divided-difference polynomial may depend on the challenge. -/
theorem bad_points {n : Nat} {xs tests domain : List F} {p : F → F} {v : F → F}
    (nonzero : (count n : F) ≠ 0) (sep : xs.Nodup)
    (length : xs.length = n) (roots : ∀ a ∈ xs, a^n = 1)
    (small : Degree (n-1) p) (wrong : ∃ a ∈ xs, p a ≠ v a)
    (disjoint : ∀ z ∈ tests, z^n ≠ 1 ∧ ∀ x ∈ domain, x ≠ z)
    (unique : tests.Nodup) (distinct : domain.Nodup)
    (many : 2*n < domain.length)
    (passed : ∀ z ∈ tests, Fits domain (2*n-1)
      (fun x => (p x - barycentric n v xs z) / (x-z))) :
    tests.length < n := by
  obtain ⟨a, ha, neq⟩ := wrong
  have pos : 0 < n := length ▸ List.length_pos_of_mem ha
  apply Nat.lt_of_not_ge
  intro large
  have all := (small.sub (degree n v xs)).zeros tests unique (by omega) (by
    intro z hz
    obtain ⟨outside, away⟩ := disjoint z hz
    have agrees := opening distinct many away small (passed z hz) pos
    rw [agrees, eval v z roots outside]
    grind)
  have := all a
  rw [(hits v nonzero sep roots a (roots a ha)).1 ha] at this
  grind

#print axioms bad_points
#print axioms agreement
#print axioms opening
end No.Opening
