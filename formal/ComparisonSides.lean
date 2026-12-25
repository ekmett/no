import ScalarPropagation

/- A comparison with a sum can bound a product relative to one of the
   summands before either side has an absolute bound. Use the live range
   of the other summand. The original factor expressions stay in place. -/
namespace No.ScalarBounds
open AffineView SignedText

-- Each pair is a signed shift and its remainder. Subtraction here is
-- integer subtraction, so either operand can cross zero.
private def addends : Expr → List (Expr × Expr)
  | .bin .add x y => [(x,y),(y,x)]
  | .bin .sub x y =>
    let z := Expr.bin .sub (.lit 0) y
    [(x,z),(z,x)]
  | _ => []

private theorem addends_ok {e x y} (h : (x,y) ∈ addends e) (a : Array Int) :
    e.eval a = x.eval a + y.eval a := by
  unfold addends at h
  split at h <;> try contradiction
  all_goals
    simp at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Expr.eval,Op.eval] <;> omega

private def compareAt (t : Atom) (x y : Int) :=
  (if t.less then x < y else x ≠ y) ↔ t.negated = false

private theorem move (t : Atom) (x u v : Int) :
    (compareAt t x (u+v) ↔ compareAt t (x-u) v) ∧
    (compareAt t (u+v) x ↔ compareAt t v (x-u)) := by
  cases lt : t.less <;> cases neg : t.negated <;> simp [compareAt,lt,neg] <;> omega

private def shifted {q} (axes : Axes q) (s : Table) (t : Atom)
    (left : Bool) (x y : Expr) : List (Expr × Domain) :=
  match x with
  | .bin .mul .. =>
    (addends y).filterMap fun (u,v) => do
      let d := range axes s v
      let out := if left then leftBound t.less t.negated d else (exchange t.less t.negated d top).2
      guard (out.low.isSome || out.high.isSome)
      return (.bin .sub x u,out)
  | _ => []

private theorem shifted_ok {q a s t} {x y : Expr} (axes : Axes q) (stmt : Statement q a)
    (good : Good s a) (left : Bool)
    (cmp : if left then compareAt t (x.eval a) (y.eval a) else compareAt t (y.eval a) (x.eval a)) :
    ∀ p ∈ shifted axes s t left x y, p.2.allows (p.1.eval a) := by
  intro p hit
  have both := move t (x.eval a)
  unfold shifted at hit
  split at hit <;> try contradiction
  obtain ⟨⟨u,v⟩,part,out⟩ := List.mem_filterMap.mp hit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp out
  cases eq
  rw [addends_ok part a] at cmp
  have valid := range_ok axes stmt good v
  specialize both (u.eval a) (v.eval a)
  cases left
  · exact (exchange_ok valid (l:=range axes s v) (r:=top)
      (by simp [top,Domain.allows]) (both.2.mp cmp)).2
  · exact leftBound_ok valid (both.1.mp cmp)

-- Pure disequalities supply no endpoints. A strict comparison and
-- its negation transfer opposite endpoints without swapping ports.
def sides {q} (axes : Axes q) (s : Table) (t : Atom) : List (Expr × Domain) :=
  if t.less || t.negated then
    shifted axes s t true t.left t.right ++ shifted axes s t false t.right t.left
  else []

theorem sides_ok {q a s t} (axes : Axes q) (stmt : Statement q a)
    (good : Good s a) (hit : t ∈ q.atoms) :
    ∀ p ∈ sides axes s t, p.2.allows (p.1.eval a) := by
  unfold sides
  split
  · rw [List.forall_mem_append]
    exact ⟨shifted_ok axes stmt good true (stmt.2.2 t hit),
      shifted_ok axes stmt good false (stmt.2.2 t hit)⟩
  · simp

#print axioms sides_ok
end No.ScalarBounds
