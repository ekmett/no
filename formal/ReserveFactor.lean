import ScalarReserve
import HonestFri

/- A mask with h independent values in the reserve has the form
   Z times a polynomial of degree below h. Alignment rows contribute
   factors too, so they use no additional random coefficients. -/
namespace No.ReserveFactor
open PaddingMask Polynomial
variable {F : Type} [Lean.Grind.Field F] (s : Schedule F)

def Z := Streaming.factors (s.active ++ s.alignment)

variable [DecidableEq F]

theorem size (valid : s.Valid) :
    (s.active ++ s.alignment).length + s.reserve.length = s.n := by
  have len := valid.domain.length
  simp only [Schedule.roots,List.length_append] at len ⊢
  omega

theorem degree (valid : s.Valid) : Degree (s.n - s.reserve.length) (Z s) := by
  apply (Streaming.factors_degree _).weaken
  have := size s valid
  omega

theorem nonzero (valid : s.Valid) {x : F} (away : x^s.n ≠ 1) : Z s x ≠ 0 := by
  suffices ∀ ys : List F, (∀ y ∈ ys, y^s.n = 1) → Streaming.factors ys x ≠ 0 by
    exact this _ (fun y h => valid.domain.roots _ (by
      simp only [Schedule.roots,List.mem_append] at h ⊢; grind))
  intro ys
  induction ys with
  | nil => rw [Streaming.factors]; grind
  | cons y ys ih =>
    intro roots
    obtain ⟨root,rest⟩ := List.forall_mem_cons.mp roots
    have nz := ih rest
    rw [Streaming.factors]; grind

theorem factor (valid : s.Valid) (positive : 0 < s.reserve.length)
    (d : s.Coins) (j : Column) :
    ∃ R, Degree (s.reserve.length-1) R ∧ ∀ x, ScalarReserve.noise s d j x = Z s x * R x := by
  have sep := List.nodup_append.mp valid.domain.distinct
  have distinct : (s.active ++ s.alignment).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_append.mp sep.1).1,sep.2.1,fun x hx => sep.2.2 x (List.mem_append_left _ hx)⟩
  obtain ⟨R,deg,eq⟩ := HonestFri.factor (ScalarReserve.noise_degree s d j) distinct
    (ScalarReserve.vanishes s valid d j)
  have := size s valid
  exact ⟨R,deg.weaken (by omega),eq⟩

#print axioms degree
#print axioms nonzero
#print axioms factor
end No.ReserveFactor
