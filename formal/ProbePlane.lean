import PolynomialRow

/- During a collision test T is the remaining pivot coordinate and Y
   is the original unobserved input. Coefficients retain the physical
   order of the linear and quadratic terms in T. -/
namespace No.ZeroProbe
open SpanRows (Poly)
open SignedText (Op)

structure Plane where
  linear : Poly
  offset : Poly

def fits (limit : Nat) (p : Poly) :=
  decide (p.x.natAbs ≤ limit ∧ p.y.natAbs ≤ limit ∧ p.bias.natAbs ≤ limit)

namespace Plane

def constant (z : Int) : Plane := ⟨SpanRows.constant 0,SpanRows.constant z⟩
def eval (p : Plane) (t y : Int) := SpanCheck.eval p.linear t * y + SpanCheck.eval p.offset t
def base (p : Plane) := p.offset.bias

def parallel (p q : Plane) :=
  decide (p.linear.x = q.linear.x ∧ p.linear.y = q.linear.y ∧ p.linear.bias = q.linear.bias ∧
    p.offset.x = q.offset.x ∧ p.offset.y = q.offset.y)

def scalar (p : Plane) := if p.parallel (constant 0) then some p.base else none
def clash (p q : Plane) := p.parallel q && p.base != q.base

def fits (limit : Nat) (p : Plane) := ZeroProbe.fits limit p.linear && ZeroProbe.fits limit p.offset

def plus (p q : Plane) : Plane :=
  ⟨SpanRows.plus p.linear q.linear,SpanRows.plus p.offset q.offset⟩

def minus (p q : Plane) : Plane :=
  ⟨SpanRows.minus p.linear q.linear,SpanRows.minus p.offset q.offset⟩

private def independent (p : Plane) :=
  decide (p.linear.x = 0 ∧ p.linear.y = 0 ∧ p.linear.bias = 0)

-- At least one factor must be independent of Y. The existing
-- univariate product checks the degree of both resulting coefficients.
private def times (c : Poly) (p : Plane) : Option Plane := do
  return ⟨← SpanRows.combine .mul c p.linear,← SpanRows.combine .mul c p.offset⟩

def combine : Op → Plane → Plane → Option Plane
  | .add,p,q => some (p.plus q)
  | .sub,p,q => some (p.minus q)
  | .mul,p,q =>
    if p.independent then times p.offset q
    else if q.independent then times q.offset p
    else none

theorem eval_constant (n t y) : (constant n).eval t y = n := by
  simp [constant,eval,SpanRows.eval_constant]

theorem parallel_ok {p q : Plane} (eq : p.parallel q = true) (t y) :
    p.eval t y - p.base = q.eval t y - q.base := by
  simp [parallel] at eq
  simp only [eval,SpanCheck.eval,base,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2]
  omega

theorem scalar_ok {p : Plane} {z} (hit : p.scalar = some z) (t y) : p.eval t y = z := by
  simp [scalar] at hit
  have eq := parallel_ok hit.1 t y
  rw [eval_constant,hit.2] at eq
  simp [base,constant,SpanRows.constant] at eq
  omega

theorem same {p q : Plane} {t y} (hit : p.eval t y = q.eval t y) : p.clash q = false := by
  by_cases h : p.parallel q = true
  · have eq := parallel_ok h t y
    have low : p.base = q.base := by omega
    simp [clash,low]
  · simp [clash,h]

theorem eval_plus (p q : Plane) (t y) : (p.plus q).eval t y = p.eval t y + q.eval t y := by
  simp only [eval,plus,SpanRows.eval_plus,Int.add_mul]
  omega

theorem eval_minus (p q : Plane) (t y) : (p.minus q).eval t y = p.eval t y - q.eval t y := by
  simp only [eval,minus,SpanRows.eval_minus,Int.sub_mul]
  omega

private theorem eval_times {c p z} (ok : times c p = some z) (t y) :
    z.eval t y = SpanCheck.eval c t * p.eval t y := by
  obtain ⟨a,l,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,r,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  simp only [eval,SpanRows.eval_combine l,SpanRows.eval_combine r,Op.eval,Int.mul_add,Int.mul_assoc]

private theorem eval_independent {p : Plane} (ok : p.independent = true) (t y) :
    p.eval t y = SpanCheck.eval p.offset t := by
  simp [independent] at ok
  simp [eval,SpanCheck.eval,QuadraticBounds.term,ok.1,ok.2.1,ok.2.2]

theorem eval_combine {op p q z} (ok : combine op p q = some z) (t y) :
    z.eval t y = op.eval (p.eval t y) (q.eval t y) := by
  cases op with
  | add => cases ok;exact eval_plus ..
  | sub => cases ok;exact eval_minus ..
  | mul =>
    rw [combine] at ok
    split at ok
    · next left => rw [eval_times ok,eval_independent left];rfl
    · split at ok <;> try contradiction
      next right => rw [eval_times ok,eval_independent right,Op.eval,Int.mul_comm]

#print axioms parallel_ok
#print axioms same
#print axioms eval_combine
end Plane
end No.ZeroProbe
