import SignedTerms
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
def times (p q : Poly) : Option Poly := do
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

theorem eval_times {p q z} (ok : times p q = some z) (x) :
    eval z x = eval p x * eval q x := by
  simp [times,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨quartic,cubic⟩,rfl⟩ := ok
  simp only [eval,QuadraticBounds.term]
  have := congrArg (fun a => a*x*x*x*x) quartic
  have := congrArg (fun a => a*x*x*x) cubic
  grind

def combine : Op → Poly → Poly → Option Poly
  | .add,p,q => some (plus p q)
  | .sub,p,q => some (minus p q)
  | .mul,p,q => times p q

theorem eval_combine {op p q z} (ok : combine op p q = some z) (x) :
    eval z x = op.eval (eval p x) (eval q x) := by
  cases op with
  | add => cases ok; exact eval_plus ..
  | sub => cases ok; exact eval_minus ..
  | mul => exact eval_times ok x

-- Check the coefficients at the leaves and every intermediate,
-- before a later cancellation can hide an excessive subexpression.
@[specialize] def lowerBy (accept : Poly → Bool) (read : Nat → Option Poly) : Expr → Option Poly
  | .lit z => (some (constant z)).filter accept
  | .arg i => (read i).filter accept
  | .bin op a b => do
    let p ← lowerBy accept read a
    let q ← lowerBy accept read b
    (combine op p q).filter accept

theorem lowerBy_ok {accept read e p x} {vs : Array Int}
    (valid : ∀ i q, read i = some q → eval q x = vs[i]?.getD 0)
    (ok : lowerBy accept read e = some p) : eval p x = e.eval vs := by
  induction e generalizing p with
  | lit z =>
    simp [lowerBy,Option.filter] at ok
    exact ok.2 ▸ eval_constant z x
  | arg i => exact valid i p (Option.filter_eq_some_iff.mp ok).1
  | bin op a b left right =>
    rw [lowerBy] at ok
    obtain ⟨l,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,g,tail⟩ := Option.bind_eq_some_iff.mp tail
    have done := (Option.filter_eq_some_iff.mp tail).1
    rw [Expr.eval,← left h,← right g]
    cases op with
    | add => cases done; exact eval_plus l r x
    | mul => exact eval_times done x
    | sub => cases done; exact eval_minus l r x

-- A partial reader lets the same arithmetic operate while some
-- source coordinates have not yet received an expression.
def lowerWith (read : Nat → Option Poly) := lowerBy (fun _ => true) read

theorem lowerWith_ok {read e p x} {vs : Array Int}
    (valid : ∀ i q, read i = some q → eval q x = vs[i]?.getD 0)
    (ok : lowerWith read e = some p) : eval p x = e.eval vs :=
  lowerBy_ok valid ok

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
