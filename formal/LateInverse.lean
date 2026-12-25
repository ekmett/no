import PolynomialFields
import ScaledObservation

/- A source equality may determine a new original field after a
   finite pivot is known. Reversing a signed scale requires an exact
   integer quotient. A missing quotient leaves no row for that digit. -/
namespace No.LateChoice
open SignedText AnswerSupport.Components

structure Step where
  position : Nat
  reverse : Bool

structure Target where
  origin : Nat
  slope : Int
  offset : Int

def Target.invert (f : Target) (y : Int) :=
  ScaledObservation.exactQuotient (y-f.offset) f.slope

-- Pins are constants and repeated aliases read one original coordinate.
def target (q : Query) (x : Expr) : Option Target := do
  let i ← (reads x).findSome? (origin q)
  let p ← PolynomialFields.lowerAt q i x
  guard (PolynomialFields.within p ∧ p.y = 0 ∧ p.x ≠ 0)
  return ⟨i,p.x,p.bias⟩

variable {q : Query} {v : Array Int} {f : Target} {x : Expr}

theorem target_lt (scope : q.Scoped) (hit : target q x = some f) :
    f.origin < q.args.size := by
  obtain ⟨i,live,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,k,_,_,slot,_⟩ := List.findSome?_eq_some_iff.mp live
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp checked
  cases done
  obtain ⟨_,pos,_⟩ := Option.bind_eq_some_iff.mp (live_origin scope slot)
  exact (Array.getElem?_eq_some_iff.mp pos).choose

theorem target_value (size : q.args.size = v.size) (args : Bindings q.args v)
    (hit : target q x = some f) :
    f.slope ≠ 0 ∧ x.eval v = f.slope * (v[f.origin]?.getD 0) + f.offset := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,built,checked⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp checked
  have flags : PolynomialFields.within p ∧ p.y = 0 ∧ p.x ≠ 0 := by simpa [guard] using ok
  cases done
  refine ⟨flags.2.2,?_⟩
  rw [← PolynomialFields.lowerAt_bound size args built]
  simp [SpanCheck.eval,QuadraticBounds.term,flags.2.1,Int.add_comm]

theorem target_iff (size : q.args.size = v.size) (args : Bindings q.args v)
    (hit : target q x = some f) (y : Int) :
    x.eval v = y ↔ f.invert y = some (v[f.origin]?.getD 0) := by
  obtain ⟨live,eq⟩ := target_value size args hit
  rw [Target.invert,ScaledObservation.quotient_iff live,eq]
  omega

def destination (q : Query) (x : Expr) : Option (Nat × AffineView.View) := do
  let t ← target q x
  guard (t.slope = 1 ∨ t.slope = -1)
  return (t.origin,⟨t.slope == -1,t.offset⟩)

theorem destination_iff {i r} (size : q.args.size = v.size) (args : Bindings q.args v)
    (hit : destination q x = some (i,r)) (y : Int) :
    x.eval v = y ↔ v[i]?.getD 0 = r.inverse.eval y := by
  obtain ⟨t,read,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have sign : t.slope = 1 ∨ t.slope = -1 := by
    simp [guard] at ok
    omega
  rw [(target_value size args read).2]
  rcases sign with h|h <;>
    simp [AffineView.View.inverse,AffineView.View.eval,h] <;> omega

def oriented (q : Query) (e : Step) : Option (Expr × Expr) := do
  let t ← q.atoms[e.position]?
  guard (!t.less && t.negated)
  return if e.reverse then (t.right,t.left) else (t.left,t.right)

theorem oriented_ok {e rhs} (scope : q.Scoped) (stmt : Statement q v)
    (read : oriented q e = some (x,rhs)) :
    x.Scoped q.args.size ∧ rhs.Scoped q.args.size ∧ x.eval v = rhs.eval v := by
  obtain ⟨t,pos,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,h,done⟩ := Option.bind_eq_some_iff.mp rest
  have flags : t.less = false ∧ t.negated = true := by simpa [guard] using h
  have hit := Array.mem_of_getElem? pos
  have eq : t.left.eval v = t.right.eval v := by
    simpa [Atom.holds,flags.1,flags.2] using stmt.2.2 _ hit
  obtain ⟨l,r⟩ := scope.terms _ hit
  split at done <;> cases done
  · exact ⟨r,l,eq.symm⟩
  · exact ⟨l,r,eq⟩

def equation (q : Query) (e : Step) : Option (Target × Expr) := do
  let (lhs,rhs) ← oriented q e
  return (← target q lhs,rhs)

theorem equation_ok {e rhs} (scope : q.Scoped) (stmt : Statement q v)
    (read : equation q e = some (f,rhs)) :
    rhs.Scoped q.args.size ∧ f.invert (rhs.eval v) = some (v[f.origin]?.getD 0) := by
  obtain ⟨⟨_,_⟩,pos,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,hit,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨_,typed,eq⟩ := oriented_ok scope stmt pos
  exact ⟨typed,(target_iff stmt.1 stmt.2.1 hit _).mp eq⟩

theorem equation_lt {e rhs} (scope : q.Scoped) (read : equation q e = some (f,rhs)) :
    f.origin < q.args.size := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,hit,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact target_lt scope hit

#print axioms target_iff
#print axioms destination_iff
#print axioms equation_ok
end No.LateChoice
