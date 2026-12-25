import Lexical

/- Finite specialization of symbolic binder grades. A universal claim
   uses one fixed program across all assignments. Each specialization
   uses the existing concrete checker for both typing and residuals. -/
namespace No.Multiplicity
open No.Kernel (Grade)
open No.Kernel.Grade No.Core No.Core.Ty

deriving instance DecidableEq for No.Core.Term

-- All assignments, including the unique empty substitution.
def assignments : Nat → List (List Grade)
  | 0 => [[]]
  | n+1 => (assignments n).flatMap fun tail => [zero::tail,one::tail,many::tail]

theorem assignment_iff (n : Nat) (xs : List Grade) :
    xs ∈ assignments n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [assignments]
  | succ n ih =>
    cases xs with
    | nil => simp [assignments]
    | cons q xs => cases q <;> simp [assignments,ih]

theorem assignment_count (n : Nat) : (assignments n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have expand (ys : List (List Grade)) :
        (ys.flatMap fun tail => [zero::tail,one::tail,many::tail]).length = ys.length * 3 := by
      induction ys <;> simp_all <;> omega
    rw [assignments,expand,ih,Nat.pow_succ]

-- This is a specification for finite checking, not an inference algorithm
-- for the rest of LF. All instances must erase to the same fixed term.
structure Family where
  arity : Nat
  term : Term
  goal : List Grade → Ty
  evidence : List Grade → Evidence

def good (f : Family) (xs : List Grade) : Bool :=
  decide (erase (f.evidence xs) = f.term) && Levels.accepts (f.goal xs) (f.evidence xs)

def solutions (f : Family) := (assignments f.arity).filter (good f)
def universal (f : Family) := (assignments f.arity).all (good f)

theorem solutions_iff (f : Family) (xs : List Grade) :
    xs ∈ solutions f ↔ xs.length = f.arity ∧ good f xs = true := by
  simp [solutions,assignment_iff]

theorem universal_iff (f : Family) :
    universal f = true ↔ ∀ xs, xs.length = f.arity → good f xs = true := by
  simp [universal,List.all_eq_true,assignment_iff]

theorem specializes {f : Family} {xs} (h : universal f = true) (length : xs.length = f.arity) :
    Has [] f.term (f.goal xs) := by
  have ok := (universal_iff f).mp h xs length
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [← ok.1]
  exact Levels.derives ok.2

def scale : Grade → Grade → Grade
  | zero, _ | _, zero => zero
  | one, one => one
  | _, _ => many

def plus : Grade → Grade → Grade
  | zero, q | q, zero => q
  | _, _ => many

def join (p q : Grade) := if p = q then p else many

-- 0 and 1 are incomparable. Both can be supplied by a reusable value.
def allows (available demand : Grade) := available = demand ∨ available = many
instance (a b : Grade) : Decidable (allows a b) := by unfold allows; infer_instance

theorem identity (p : Grade) :
    Levels.accepts (arr nat nat p) (.lam (.var 0)) = true ↔ p ≠ zero := by
  cases p <;> decide

-- λg f x. g (f x). Let the last two binders have grades s and r.
def composeTy (p q s r : Grade) :=
  arr (arr nat nat q) (arr (arr nat nat p) (arr nat nat r) s)
def compose (p q : Grade) : Evidence :=
  .lam (.lam (.lam (.app q nat (.var 2) (.app p nat (.var 1) (.var 0)))))

theorem compose_iff (p q s r : Grade) :
    Levels.accepts (composeTy p q s r) (compose p q) = true ↔
      allows s q ∧ allows r (scale q p) := by
  cases p <;> cases q <;> cases s <;> cases r <;> decide

theorem compose_all (p q : Grade) :
    Levels.accepts (composeTy p q q (scale q p)) (compose p q) = true :=
  (compose_iff ..).mpr ⟨.inl rfl, .inl rfl⟩

-- λf g x. combine (f x) (g x). The two calls consume f and g
-- sequentially. In the alternative version each must be reusable.
def splitTy (p q r : Grade) :=
  arr (arr nat (arr nat nat)) (arr (arr nat nat p) (arr (arr nat nat q) (arr nat nat r)))
def split (p q : Grade) : Evidence :=
  .lam (.lam (.lam (.lam (.app .one nat
    (.app .one nat (.var 3) (.app p nat (.var 2) (.var 0)))
    (.app q nat (.var 1) (.var 0))))))

def offerTy (p q r : Grade) :=
  arr (arr nat nat p) (arr (arr nat nat q) (arr nat (both nat nat) r) many) many
def offer (p q : Grade) : Evidence :=
  .lam (.lam (.lam (.pair (.app p nat (.var 2) (.var 0)) (.app q nat (.var 1) (.var 0)))))

theorem split_iff (p q r : Grade) :
    Levels.accepts (splitTy p q r) (split p q) = true ↔ allows r (plus p q) := by
  cases p <;> cases q <;> cases r <;> decide

theorem offer_iff (p q r : Grade) :
    Levels.accepts (offerTy p q r) (offer p q) = true ↔ allows r (join p q) := by
  cases p <;> cases q <;> cases r <;> decide

theorem split_linear (p q : Grade) :
    Levels.accepts (splitTy p q one) (split p q) = true ↔
      (p = one ∧ q = zero) ∨ (p = zero ∧ q = one) := by
  rw [split_iff]; cases p <;> cases q <;> decide

theorem offer_linear (p q : Grade) :
    Levels.accepts (offerTy p q one) (offer p q) = true ↔ p = one ∧ q = one := by
  rw [offer_iff]; cases p <;> cases q <;> decide

def identityFamily : Family where
  arity := 1
  term := .lam (.var 0)
  goal xs := arr nat nat (xs.headD zero)
  evidence _ := .lam (.var 0)

theorem inferred_identity : solutions identityFamily = [[one],[many]] := by decide
theorem polymorphic_identity : universal identityFamily = false := by decide

def composed : Family where
  arity := 2
  term := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
  goal xs :=
    let p := xs.headD zero
    let q := xs[1]?.getD zero
    composeTy p q q (scale q p)
  evidence xs := compose (xs.headD zero) (xs[1]?.getD zero)

theorem polymorphic_compose : universal composed = true := by decide

#print axioms assignment_count
#print axioms solutions_iff
#print axioms universal_iff
#print axioms specializes
#print axioms inferred_identity
#print axioms polymorphic_identity
#print axioms polymorphic_compose
#print axioms identity
#print axioms compose_iff
#print axioms compose_all
#print axioms split_iff
#print axioms offer_iff
#print axioms split_linear
#print axioms offer_linear
end No.Multiplicity
