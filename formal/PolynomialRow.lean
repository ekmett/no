import SignedSource
import SpanCheck

/- Degree-two arithmetic at one integer root. The lowerer accepts
   partial source slots and rejects any remaining higher terms. -/
namespace No.SpanRows
open SignedText FusedSweep SpanCheck

abbrev Poly := Line Int
abbrev Row := Array Poly

def values (r : Row) (x : Int) : Array Int := r.map (eval · x)

def constant (z : Int) : Poly := ⟨0,0,z⟩
def plus (p q : Poly) : Poly := ⟨p.x+q.x,p.y+q.y,p.bias+q.bias⟩
def minus (p q : Poly) : Poly := ⟨p.x-q.x,p.y-q.y,p.bias-q.bias⟩

-- Reject a product if a cubic or quartic term remains. Large
-- coefficients change the arithmetic cost, never the number of rows.
private def times (p q : Poly) : Option Poly := do
  guard (p.y*q.y = 0 ∧ p.y*q.x + p.x*q.y = 0)
  return ⟨p.x*q.bias + p.bias*q.x,p.y*q.bias + p.x*q.x + p.bias*q.y,p.bias*q.bias⟩

theorem eval_constant (z x) : eval (constant z) x = z := by
  simp [eval,constant,QuadraticBounds.term]

theorem eval_plus (p q x) : eval (plus p q) x = eval p x + eval q x := by
  simp only [eval,plus,QuadraticBounds.term]
  grind

theorem eval_minus (p q x) : eval (minus p q) x = eval p x - eval q x := by
  simp only [eval,minus,QuadraticBounds.term]
  grind

private theorem eval_times {p q z} (ok : times p q = some z) (x) :
    eval z x = eval p x * eval q x := by
  simp [times,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨quartic,cubic⟩,rfl⟩ := ok
  simp only [eval,QuadraticBounds.term]
  have := congrArg (fun a => a*x*x*x*x) quartic
  have := congrArg (fun a => a*x*x*x) cubic
  grind

-- A partial reader lets the same arithmetic operate while some
-- source coordinates have not yet received an expression.
def lowerWith (read : Nat → Option Poly) : Expr → Option Poly
  | .lit z => some (constant z)
  | .arg i => read i
  | .bin op a b => do
    let p ← lowerWith read a
    let q ← lowerWith read b
    match op with
    | .add => return plus p q
    | .mul => times p q
    | .sub => return minus p q

theorem lowerWith_ok {read e p x} {vs : Array Int}
    (valid : ∀ i q, read i = some q → eval q x = vs[i]?.getD 0)
    (ok : lowerWith read e = some p) : eval p x = e.eval vs := by
  induction e generalizing p with
  | lit z => cases ok; exact eval_constant z x
  | arg i => exact valid i p ok
  | bin op a b left right =>
    rw [lowerWith] at ok
    obtain ⟨p,h,q,g,done⟩ := by simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using ok
    rw [Expr.eval,← left h,← right g]
    cases op with
    | add => cases done; exact eval_plus p q x
    | mul => exact eval_times done x
    | sub => cases done; exact eval_minus p q x

private def lower (r : Row) := lowerWith (fun i => r[i]?)

private theorem lower_ok {r e p} (ok : lower r e = some p) (x) :
    eval p x = e.eval (values r x) := by
  apply lowerWith_ok _ ok
  intro i q hit
  simp [values,hit]

def residual (r : Row) (t : Atom) : Option Poly := do
  let p ← lower r t.left
  let q ← lower r t.right
  return minus p q

theorem holds_iff {r t p} (found : residual r t = some p) (x) :
    t.holds (values r x) ↔
      ((if t.less then eval p x < 0 else eval p x ≠ 0) ↔ t.negated = false) := by
  simp [residual,Option.bind_eq_some_iff] at found
  obtain ⟨_,left,_,right,rfl⟩ := found
  rw [Atom.holds,eval_minus,lower_ok left,lower_ok right]
  cases t.less <;> simp <;> omega

#print axioms lowerWith_ok
#print axioms holds_iff
end No.SpanRows
