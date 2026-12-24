import Indexed

/- Natural and proof binders share one usage budget, even though the
   syntax of indices is independent of the proof-variable telescope. -/
namespace No.Index
open No.Kernel (Grade)
open No.Usage (Flow)

def Ix.fits (n : Nat) : Ix → Bool
  | .lit _ => true
  | .var i => decide (i < n)
  | .add x y | .mul x y => x.fits n && y.fits n

def Ty.fits (n : Nat) : Ty → Bool
  | .base _ => true
  | .pred _ x => x.fits n
  | .lt x y | .ne x y => x.fits n && y.fits n
  | .pi _ b => b.fits (n+1)
  | .arr _ a b | .both a b => a.fits n && b.fits n
  | .neg a => a.fits n

def Proof.fits (n : Nat) : Proof → Bool
  | .localVar _ | .base _ | .decide => true
  | .natural x => x.fits n
  | .lam _ t | .double t | .cancel t => t.fits n
  | .intro _ t => t.fits (n+1)
  | .app _ a f x | .cut a f x => a.fits n && f.fits n && x.fits n
  | .atNat _ b f x => b.fits (n+1) && f.fits n && x.fits n
  | .pair x y => x.fits n && y.fits n
  | .fst a t | .snd a t => a.fits n && t.fits n
  | .counter _ x e => x.fits n && e.fits n
  | .unpack _ b p k => b.fits (n+1) && p.fits n && k.fits n

inductive Kind where
  | index | proof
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
  | .app q _ f x => .seq (f.flow gs) (Quantitative.arg q (x.flow gs))
  | .atNat q _ f x => .seq (f.flow gs) (Quantitative.arg q (x.flow gs))
  | .pair a b => .alt (a.flow gs) (b.flow gs)
  | .fst _ t | .snd _ t | .double t | .cancel t => t.flow gs
  | .counter q x e => .seq (Quantitative.arg q (x.flow gs)) (e.flow gs)
  | .unpack _ _ p k | .cut _ p k => .seq (p.flow gs) (k.flow gs)

-- Signature declarations are unrestricted, and closed with respect to
-- natural variables. Predicate symbols and core atoms are parameters.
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

#print axioms verified
#print axioms once
#print axioms refutes_fiber
end No.Index
