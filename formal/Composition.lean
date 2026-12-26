import Polynomial

/- Exact agreement on a fixed extension domain. Quantifying over random
   weights, query sampling and proximity are separate protocol obligations. -/
namespace No.Composition
open Polynomial
variable {F : Type} [Lean.Grind.Field F]

def Fits (xs : List F) (d : Nat) (v : F → F) :=
  ∃ p, Degree d p ∧ ∀ x ∈ xs, p x = v x

theorem Fits.add {xs : List F} {d : Nat} {v w : F → F}
    (a : Fits xs d v) (b : Fits xs d w) : Fits xs d (fun x => v x + w x) := by
  obtain ⟨p, hp, h⟩ := a
  obtain ⟨q, hq, g⟩ := b
  exact ⟨_, hp.add hq, fun x hx => by rw [h x hx, g x hx]⟩

theorem honest_mix {xs : List F} {n : Nat} {v : F → F} (pos : 0 < n)
    (h : Fits xs (n-1) v) (a b : F) :
    Fits xs (2*n-1) (fun x => (a+b*x^n)*v x) := by
  obtain ⟨p, hp, h⟩ := h
  have degree := ((const n a).add ((power n).scale b)).mul hp
  exact ⟨_, degree.weaken (by omega), fun x hx => by rw [h x hx]⟩

theorem extract {xs : List F} {d : Nat} {v w : F → F} {a b : F}
    (ne : a ≠ b)
    (left : Fits xs d (fun x => w x + a*v x))
    (right : Fits xs d (fun x => w x + b*v x)) : Fits xs d v := by
  obtain ⟨p, hp, pa⟩ := left
  obtain ⟨q, hq, qb⟩ := right
  refine ⟨_, (hp.sub hq).scale (1/(a-b)), ?_⟩
  intro x hx
  rw [pa x hx, qb x hx]
  grind

/-- Peel k leading zero coefficients. Use only nonzero evaluation points
    for cancellation. Each step recovers the constant term by interpolation. -/
theorem deshift_from {xs : List F} {p g : F → F} {m d k : Nat}
    (sep : xs.Nodup) (nz : ∀ x ∈ xs, x ≠ 0) (enough : max (k+m) d < xs.length)
    (hp : Degree m p) (hg : Degree d g)
    (agree : ∀ x ∈ xs, g x = x^k * p x) :
    Fits xs (d-k) p := by
  have aux : ∀ (j : Nat) (r : F → F), j ≤ k → Degree (d-(k-j)) r →
      (∀ x ∈ xs, r x = x^j * p x) → Fits xs (d-k) p := by
    intro j
    induction j with
    | zero =>
      intro r _ hr eq
      refine ⟨r, hr, ?_⟩
      intro x hx
      have := eq x hx
      grind
    | succ j ih =>
      intro r le hr eq
      have vanish := ((hr.weaken (by omega : d-(k-(j+1)) ≤ max (k+m) d)).sub
        (((power (j+1)).mul hp).weaken (by omega))).zeros xs sep (by omega) (by
          intro x hx
          have := eq x hx
          grind)
      have zero : r 0 = 0 := by
        have at0 := vanish 0
        rw [Lean.Grind.Semiring.pow_succ] at at0
        grind
      obtain ⟨s, hs, rule⟩ := hr.split 0
      apply ih s (by omega) (hs.weaken (by omega))
      intro x hx
      have h := eq x hx
      rw [rule, zero, Lean.Grind.Semiring.pow_succ] at h
      have := nz x hx
      grind
  exact aux k g (by omega) (hg.weaken (by omega)) agree

theorem deshift {xs : List F} {p g : F → F} {d k : Nat}
    (sep : xs.Nodup) (nz : ∀ x ∈ xs, x ≠ 0) (enough : k+d < xs.length)
    (hp : Degree d p) (hg : Degree d g)
    (agree : ∀ x ∈ xs, g x = x^k * p x) :
    Fits xs (d-k) p :=
  deshift_from sep nz (by omega) hp hg agree

/-- Plain and shifted degree tests at the common exclusive bound 2n
    force the actual trace column to have degree strictly below n. -/
theorem trace_degree {xs : List F} {v : F → F} {n : Nat}
    (sep : xs.Nodup) (nz : ∀ x ∈ xs, x ≠ 0) (enough : 3*n ≤ xs.length)
    (plain : Fits xs (2*n-1) v) (shifted : Fits xs (2*n-1) (fun x => x^n*v x)) :
    Fits xs (n-1) v := by
  obtain ⟨p, hp, agreement⟩ := plain
  obtain ⟨q, hq, eq⟩ := shifted
  by_cases zero : n = 0
  · subst n
    exact ⟨p, hp, agreement⟩
  obtain ⟨s, hs, ok⟩ := deshift (k:=n) sep nz (by omega) hp hq
    (fun x hx => by rw [eq x hx, agreement x hx])
  exact ⟨s, hs.weaken (by omega), fun x hx => (ok x hx).trans (agreement x hx)⟩

#print axioms honest_mix
#print axioms extract
#print axioms trace_degree
end No.Composition
