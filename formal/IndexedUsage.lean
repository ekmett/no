import Indexed

/- All binder sorts share a lexical telescope. The scope check counts
   natural and type variables separately, even in erased arguments. -/
namespace No.Index
open No.Kernel (Grade)
open No.Usage (Flow)

def Ix.fits (n : Nat) : Ix → Bool
  | .lit _ => true
  | .var i => decide (i < n)
  | .add x y | .mul x y => x.fits n && y.fits n

mutual
  def Ty.fitsAt (u n : Nat) : Ty → Bool
    | .base _ => true
    | .tvar i => decide (i < u)
    | .family _ xs => xs.fitsAt u n
    | .lt x y | .ne x y => x.fits n && y.fits n
    | .pi _ b => b.fitsAt u (n+1)
    | .allTy b => b.fitsAt (u+1) n
    | .arr _ a b | .both a b => a.fitsAt u n && b.fitsAt u n
    | .neg a => a.fitsAt u n
  def Args.fitsAt (u n : Nat) : Args → Bool
    | .nil => true
    | .nat x xs => x.fits n && xs.fitsAt u n
    | .ty a xs => a.fitsAt u n && xs.fitsAt u n
end

def Ty.fits (n : Nat) := Ty.fitsAt 0 n

def Proof.fitsAt (u n : Nat) : Proof → Bool
  | .localVar _ | .base _ | .decide => true
  | .natural x => x.fits n
  | .lam _ t | .double t | .cancel t | .inl t | .inr t => t.fitsAt u n
  | .intro _ t => t.fitsAt u (n+1)
  | .introTy t => t.fitsAt (u+1) n
  | .app _ a f x | .cut a f x => a.fitsAt u n && f.fitsAt u n && x.fitsAt u n
  | .atNat _ b f x => b.fitsAt u (n+1) && f.fitsAt u n && x.fits n
  | .atTy b a f => b.fitsAt (u+1) n && a.fitsAt u n && f.fitsAt u n
  | .pair x y => x.fitsAt u n && y.fitsAt u n
  | .fst a t | .snd a t => a.fitsAt u n && t.fitsAt u n
  | .cases a b s l r =>
    a.fitsAt u n && b.fitsAt u n && s.fitsAt u n && l.fitsAt u n && r.fitsAt u n
  | .counter _ x e => x.fits n && e.fitsAt u n
  | .unpack _ b p k => b.fitsAt u (n+1) && p.fitsAt u n && k.fitsAt u n

def Proof.fits (n : Nat) := Proof.fitsAt 0 n

inductive Kind where
  | index | typeVar | proof
  deriving DecidableEq

abbrev Grades := List (Kind × Grade)

-- A mixed lexical telescope. The result is a de Bruijn slot among the
-- live linear binders. Erasure permits every in-scope occurrence, so
-- check scope independently before projecting a subtree to .erased.
def use (want : Kind) : Grades → Nat → Nat → Flow
  | [], _, _ => .blocked
  | (kind,q)::rest, i, linear =>
    if kind = want && i = 0 then
      match q with
      | .one => .read linear
      | .many => .skip
      | .zero => .blocked
    else use want rest (if kind = want then i-1 else i)
      (if q = .one then linear+1 else linear)

def Ix.flow (gs : Grades) : Ix → Flow
  | .lit _ => .skip
  | .var i => use .index gs i 0
  | .add x y | .mul x y => .seq (x.flow gs) (y.flow gs)

def Proof.flow (gs : Grades) : Proof → Flow
  | .localVar i => use .proof gs i 0
  | .base _ | .decide => .skip
  | .natural x => x.flow gs
  | .lam q t => Quantitative.scope q (t.flow ((.proof,q)::gs))
  | .intro q t => Quantitative.scope q (t.flow ((.index,q)::gs))
  | .introTy t => t.flow ((.typeVar,.zero)::gs)
  | .atTy _ _ f => f.flow gs
  | .app q _ f x => .seq (f.flow gs) (Quantitative.arg q (x.flow gs))
  | .atNat q _ f x => .seq (f.flow gs) (Quantitative.arg q (x.flow gs))
  | .pair a b => .alt (a.flow gs) (b.flow gs)
  | .fst _ t | .snd _ t | .double t | .cancel t | .inl t | .inr t => t.flow gs
  | .cases _ _ s l r => .seq (s.flow gs) (.alt (l.flow gs) (r.flow gs))
  | .counter q x e => .seq (Quantitative.arg q (x.flow gs)) (e.flow gs)
  | .unpack _ _ p k | .cut _ p k => .seq (p.flow gs) (k.flow gs)

-- Signature declarations are unrestricted, and closed with respect to
-- natural and type variables. Family symbols and core atoms are parameters.
def signature (Γ : List Ty) : Grades := Γ.map (fun _ => (.proof,.many))

def verify (Γ : List Ty) (goal : Ty) (e : Proof) : Bool :=
  Γ.all (Ty.fits 0) && goal.fits 0 && e.fits 0 && check Γ goal e &&
    decide (Usage.run (e.flow (signature Γ)) [] = some [])

theorem verified {Γ goal e} (ok : verify Γ goal e = true) :
    (∀ v R ρ, Valid v R ρ Γ → holds v R ρ goal) ∧
    Usage.run (e.flow (signature Γ)) [] = some [] := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨sound ok.1.2,ok.2⟩

theorem once {Γ goal body} (ok : verify Γ goal (.intro .one body) = true)
    {path} (execution : Usage.Path (body.flow ((.index,.one)::signature Γ)) path) :
    path 0 = 1 := Usage.binder_once (verified ok).2 execution

-- The witness is recovered from the term. A successful counterexample
-- refutes the body at that natural for every interpretation of the atoms.
theorem refutes_fiber {q b x e} (ok : verify [] (.neg (.pi q b)) (.counter q x e) = true)
    (v R ρ) : ¬ holds v R (Core.cons (eval ρ x) ρ) b := by
  simp only [verify,Bool.and_eq_true,check,decide_eq_true_eq] at ok
  have negative : ¬ holds v R ρ (inst b x) :=
    sound ok.1.2.2 v R ρ (by simp [Valid])
  exact fun yes => negative ((instantiate v R ρ b x).mpr yes)

-- examples/refute.no
def small : Ty := .pi .many (.lt (.var 0) (.lit 10))
example : verify [] (.neg small) (.counter .many (.lit 10) .decide) = true := by decide
example : verify [] (.neg small) (.counter .many (.lit 9) .decide) = false := by decide
example : verify [] (.neg small) (.counter .one (.lit 10) .decide) = false := by decide
example : verify [] (.neg small) (.counter .many (.var 0) .decide) = false := by decide

-- A handler can return the natural witness. The refutation stays linear
-- and is passed to the supplied observer at exactly the same index.
def observe : Ty := .pi .many (.arr .one (.neg (.lt (.var 0) (.lit 10))) (.base .nat))
example : verify [observe] (.arr .one (.neg small) (.base .nat))
    (.lam .one (.unpack .many (.lt (.var 0) (.lit 10)) (.localVar 0) (.localVar 1))) = true := by decide

-- examples/dependent.no. build is a signature assumption. The n input
-- occurs in both premise types, in the goal and once in the body.
def premises : Ty := .arr .one (.pred 0 (.var 0))
    (.arr .one (.pred 1 (.var 0)) (.pred 2 (.var 0)))
def build : Ty := .pi .one premises

def intro (i : Ix) : Proof :=
  .intro .one (.lam .one (.lam .one
    (.app .one (.pred 1 (.var 0))
      (.app .one (.pred 0 (.var 0)) (.atNat .one premises (.localVar 2) i) (.localVar 1))
      (.localVar 0))))

example : verify [build] build (intro (.var 0)) = true := by decide
example : verify [build] build (intro (.lit 0)) = false := by decide
example : verify [build] build (intro (.add (.var 0) (.var 0))) = false := by decide
example : verify [] (.pi .one (.base .nat)) (.intro .one (.natural (.var 0))) = true := by decide
example : verify [] (.pi .one (.base .nat))
    (.intro .one (.natural (.add (.var 0) (.var 0)))) = false := by decide
example : verify [] (.pi .zero (.base .nat)) (.intro .zero (.natural (.var 0))) = false := by decide

-- The function and its natural argument occupy different slots even
-- with an intervening erased type binder.
private def applyGoal : Ty := .pi .one (.allTy (.arr .one (.pi .one (.tvar 0)) (.tvar 0)))
private def applyAt (x : Ix) : Proof :=
  .intro .one (.introTy (.lam .one (.app .one (.base .nat) (.localVar 0) (.natural x))))
example : verify [] applyGoal (applyAt (.var 0)) = true := by decide
example : verify [] applyGoal (applyAt (.lit 0)) = false := by decide
example : verify [] applyGoal (applyAt (.add (.var 0) (.var 0))) = false := by decide

-- Erased specialization still checks the argument's scope, even when
-- the result does not depend on it.
private def constantAt (a : Ty) : Proof :=
  .atTy (.base .nat) a (.introTy (.natural (.lit 0)))
example : verify [] (.base .nat) (constantAt (.base .nat)) = true := by decide
example : check [] (.base .nat) (constantAt (.tvar 0)) = true ∧
    verify [] (.base .nat) (constantAt (.tvar 0)) = false := by decide

-- An open addition folds when the second specialization supplies its
-- natural. Swapping argument sorts changes the family instance.
private def fiber : Ty := .family 2 (.ty (.tvar 0) (.nat (.add (.var 0) (.lit 1)) .nil))
private def specialized : Proof :=
  .atNat .zero (instTy fiber (.base .nat))
    (.atTy (.pi .zero fiber) (.base .nat) (.localVar 0)) (.lit 7)
example : verify [.allTy (.pi .zero fiber)]
    (.family 2 (.ty (.base .nat) (.nat (.lit 8) .nil))) specialized = true := by decide
example : verify [.allTy (.pi .zero fiber)]
    (.family 2 (.nat (.lit 8) (.ty (.base .nat) .nil))) specialized = false := by decide

-- Both alternatives must discharge their own input. The second one
-- cannot be ignored just because the scrutinee is a left injection.
private def choose (r : Ix) : Proof :=
  .intro .one (.cases (.base .nat) (.base .nat) (.inl (.natural (.var 0)))
    (.intro .one (.natural (.var 0))) (.intro .one (.natural r)))
example : verify [] (.pi .one (.base .nat)) (choose (.var 0)) = true := by decide
example : verify [] (.pi .one (.base .nat)) (choose (.lit 0)) = false := by decide

#print axioms verified
#print axioms once
#print axioms refutes_fiber
end No.Index
