import AffineProduct

/- In a translated target such as xy−x=t, absorb the affine copy of
   the first factor into its peer. The target t remains a free supplier.
   Root equality is sufficient even for reflected or offset aliases. -/
namespace No.ProductBounds.FactorDifference
open SignedText AffineView

abbrev Locate := Expr → Option (Nat × View)

private def remove (locate : Locate) (x y t : Expr) : Option Expr := do
  let (i,l) ← locate x
  let (j,r) ← locate t
  guard (i = j)
  let f := r.comp l.inverse
  let peer := Expr.bin .add y (.lit (if f.reflected then 1 else -1))
  return .bin .sub (.bin .mul x peer) (.lit f.offset)

private def absorb (locate : Locate) (e t : Expr) : Option Expr := do
  let .bin .mul x y := e | failure
  remove locate x y t <|> remove locate y x t

private def neg (e : Expr) := Expr.bin .sub (.lit 0) e

private def attempt (locate : Locate) : Expr → Option Expr
  | .bin .add a b => absorb locate a (neg b) <|> absorb locate b (neg a)
  | .bin .sub a b => absorb locate a b <|> (absorb locate b a).map neg
  | _ => none

def normalize (locate : Locate) (e : Expr) := (attempt locate e).getD e

variable {locate : Locate} {a : Array Int} {w : Assignment}

private theorem remove_ok
    (sound : ∀ {e i v}, locate e = some (i,v) → View.eval v (w i) = e.eval a)
    {x y t z} (hit : remove locate x y t = some z) :
    z.eval a = x.eval a * y.eval a - t.eval a := by
  simp only [remove,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at hit
  obtain ⟨⟨i,l⟩,first,⟨j,r⟩,other,enabled⟩ := hit
  simp at enabled
  obtain ⟨rfl,rfl⟩ := enabled
  have same : (r.comp l.inverse).eval (x.eval a) = t.eval a := by
    rw [← sound first,View.comp_eval,View.cancel,sound other]
  rw [← same]
  exact Window.shift_delta _ _ _

private theorem absorb_ok
    (sound : ∀ {e i v}, locate e = some (i,v) → View.eval v (w i) = e.eval a)
    {e t z} (hit : absorb locate e t = some z) :
    z.eval a = e.eval a - t.eval a := by
  cases e with
  | arg | lit => contradiction
  | bin op x y =>
    cases op <;> try contradiction
    simp only [Expr.eval,Op.eval]
    simp only [absorb] at hit
    cases h : remove locate x y t with
    | none =>
      rw [Int.mul_comm]
      exact remove_ok sound (by simpa [h] using hit)
    | some r =>
      have eq : r = z := by simpa [h] using hit
      exact remove_ok sound (h.trans (congrArg some eq))

theorem eval (sound : ∀ {e i v}, locate e = some (i,v) → View.eval v (w i) = e.eval a)
    (e : Expr) : (normalize locate e).eval a = e.eval a := by
  unfold normalize
  cases h : attempt locate e with
  | none => rfl
  | some z =>
    change z.eval a = _
    cases e <;> try contradiction
    rename_i op x y
    cases op <;> try contradiction
    · rw [Expr.eval,Op.eval]
      rw [attempt] at h
      cases l : absorb locate x (neg y) with
      | some r =>
        have same : r = z := by simpa [l] using h
        subst z
        simp [absorb_ok sound l,neg,Expr.eval,Op.eval]
      | none =>
        have got : absorb locate y (neg x) = some z := by simpa [l] using h
        simp [absorb_ok sound got,neg,Expr.eval,Op.eval,Int.add_comm]
    · rw [Expr.eval,Op.eval]
      rw [attempt] at h
      cases l : absorb locate x y with
      | some r =>
        have same : r = z := by simpa [l] using h
        exact absorb_ok sound (l.trans (congrArg some same))
      | none =>
        have got : (absorb locate y x).map neg = some z := by simpa [l] using h
        obtain ⟨r,hit,rfl⟩ := Option.map_eq_some_iff.mp got
        simp [neg,Expr.eval,Op.eval,absorb_ok sound hit]
        omega

#print axioms eval
end No.ProductBounds.FactorDifference
