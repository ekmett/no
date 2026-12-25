import Indexed

/- All binder sorts share a lexical telescope. The scope check counts
   natural, type and motive variables separately, even in erased arguments. -/
namespace No.Index
open No.Kernel (Grade)
open No.Usage (Flow)

def Ix.fits (n : Nat) : Ix → Bool
  | .lit _ => true
  | .var i => decide (i < n)
  | .add x y | .mul x y => x.fits n && y.fits n

mutual
  def Ty.fitsIn (m u n : Nat) : Ty → Bool
    | .base _ => true
    | .tvar i => decide (i < u)
    | .motive i xs => decide (i < m) && xs.all (Ix.fits n)
    | .family _ xs => xs.fitsIn m u n
    | .lt x y | .ne x y => x.fits n && y.fits n
    | .pi _ b => b.fitsIn m u (n+1)
    | .allTy b => b.fitsIn m (u+1) n
    | .allMotive _ b => b.fitsIn (m+1) u n
    | .arr _ a b | .both a b => a.fitsIn m u n && b.fitsIn m u n
    | .neg a => a.fitsIn m u n
  def Args.fitsIn (m u n : Nat) : Args → Bool
    | .nil => true
    | .nat x xs => x.fits n && xs.fitsIn m u n
    | .ty a xs => a.fitsIn m u n && xs.fitsIn m u n
end

def Ty.fitsAt (u n : Nat) := Ty.fitsIn 0 u n
def Args.fitsAt (u n : Nat) := Args.fitsIn 0 u n
def Ty.fits (n : Nat) := Ty.fitsAt 0 n

def Proof.fitsIn (m u n : Nat) : Proof → Bool
  | .localVar _ | .base _ | .decide => true
  | .natural x => x.fits n
  | .lam _ t | .double t | .cancel t | .inl t | .inr t => t.fitsIn m u n
  | .intro _ t => t.fitsIn m u (n+1)
  | .introTy t => t.fitsIn m (u+1) n
  | .introMotive t => t.fitsIn (m+1) u n
  -- The erased family is checked under its whole telescope, even
  -- when the result ignores the actual argument.
  | .atMotive k b p f => b.fitsIn (m+1) u n && p.fitsIn m u (n+k) && f.fitsIn m u n
  | .app _ a f x | .cut a f x => a.fitsIn m u n && f.fitsIn m u n && x.fitsIn m u n
  | .atNat _ b f x => b.fitsIn m u (n+1) && f.fitsIn m u n && x.fits n
  | .atTy b a f => b.fitsIn m (u+1) n && a.fitsIn m u n && f.fitsIn m u n
  | .pair x y => x.fitsIn m u n && y.fitsIn m u n
  | .fst a t | .snd a t | .convert a t => a.fitsIn m u n && t.fitsIn m u n
  | .cases a b s l r =>
    a.fitsIn m u n && b.fitsIn m u n && s.fitsIn m u n && l.fitsIn m u n && r.fitsIn m u n
  | .counter _ x e => x.fits n && e.fitsIn m u n
  | .unpack _ b p k => b.fitsIn m u (n+1) && p.fitsIn m u n && k.fitsIn m u n

def Proof.fitsAt (u n : Nat) := Proof.fitsIn 0 u n
def Proof.fits (n : Nat) := Proof.fitsAt 0 n

inductive Kind where
  | index | typeVar | motive | proof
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
  | .introMotive t => t.flow ((.motive,.zero)::gs)
  | .atTy _ _ f | .atMotive _ _ _ f => f.flow gs
  | .app q _ f x => .seq (f.flow gs) (Quantitative.arg q (x.flow gs))
  | .atNat q _ f x => .seq (f.flow gs) (Quantitative.arg q (x.flow gs))
  | .pair a b => .alt (a.flow gs) (b.flow gs)
  | .fst _ t | .snd _ t | .convert _ t | .double t | .cancel t | .inl t | .inr t => t.flow gs
  | .cases _ _ s l r => .seq (s.flow gs) (.alt (l.flow gs) (r.flow gs))
  | .counter q x e => .seq (Quantitative.arg q (x.flow gs)) (e.flow gs)
  | .unpack _ _ p k | .cut _ p k => .seq (p.flow gs) (k.flow gs)

-- Signature declarations are unrestricted, and closed with respect to
-- natural, type and motive variables. Family symbols and core atoms are parameters.
def signature (Γ : List Ty) : Grades := Γ.map (fun _ => (.proof,.many))

def verify (Γ : List Ty) (goal : Ty) (e : Proof) : Bool :=
  Γ.all (Ty.fits 0) && goal.fits 0 && e.fits 0 && check Γ goal e &&
    decide (Usage.run (e.flow (signature Γ)) [] = some [])

theorem verify_convert {Γ a b t} :
    verify Γ b (.convert a t) = true ↔
      verify Γ a t = true ∧ b.fits 0 = true ∧ normal a = normal b := by
  simp only [verify,Proof.fits,Proof.fitsAt,Proof.fitsIn,Proof.flow,check,Ty.fits,Ty.fitsAt,
    Bool.and_eq_true,decide_eq_true_eq]
  simp only [and_assoc,and_comm,and_left_comm]

-- A natural-domain arrow can change representation while retaining
-- its grade. The checker also requires evidence at the stated source.
private def sourceArrow := Ty.arr .one (.base .nat) (.base .nat)
example :
    verify [sourceArrow] (.pi .one (.base .nat)) (.convert sourceArrow (.localVar 0)) = true ∧
    verify [sourceArrow] (.pi .many (.base .nat)) (.convert sourceArrow (.localVar 0)) = false ∧
    verify [.base .nat] (.pi .one (.base .nat)) (.convert sourceArrow (.localVar 0)) = false :=
  ⟨rfl,rfl,rfl⟩

theorem verifiedIn {Γ goal e} (ok : verify Γ goal e = true) :
    (∀ v R ρ δ μ, Valid v R ρ Γ δ μ → holds v R ρ goal δ μ) ∧
    Usage.run (e.flow (signature Γ)) [] = some [] := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨soundIn ok.1.2,ok.2⟩

theorem verified {Γ goal e} (ok : verify Γ goal e = true) :
    (∀ v R ρ, Valid v R ρ Γ → holds v R ρ goal) ∧
    Usage.run (e.flow (signature Γ)) [] = some [] := by
  obtain ⟨soundness,usage⟩ := verifiedIn ok
  exact ⟨fun v R ρ => soundness v R ρ v noMotives,usage⟩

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

-- The fold in examples/transpose.no uses i ↦ vec m (vec i a).
-- Under the step's k binder, the width m remains the next outer index.
private def vector (n : Ix) (a : Ty) : Ty := .family 0 (.nat n (.ty a .nil))
private def columns (width : Nat) := vector (.var width) (vector (.var 0) (.tvar 0))
private def folded := Ty.pi .zero (.arr .one (.motive 0 [.var 0]) (.motive 0 [.add (.var 0) (.lit 1)]))
example : instMotive folded (columns 1) =
    .pi .zero (.arr .one (columns 1) (vector (.var 1) (vector (.add (.var 0) (.lit 1)) (.tvar 0)))) := rfl

private def identityBody := Ty.pi .zero (.arr .one (.motive 0 [.var 0]) (.motive 0 [.var 0]))
private def useMotive (width : Nat) : Proof :=
  .intro .many (.introTy (.atMotive 1 identityBody (columns width)
    (.introMotive (.intro .zero (.lam .one (.localVar 0))))))
private def expected := Ty.pi .many (.allTy (.pi .zero (.arr .one (columns 1) (columns 1))))

example : verify [] expected (useMotive 1) = true := by decide
example : verify [] expected (useMotive 0) = false := by decide

-- Under its formal slot, the erased motive may refer to the ambient n.
-- Only the operational occurrence can discharge its linear binder.
private def erasedMotive (k : Nat) (p : Ty) (x : Ix) : Proof :=
  .intro .one (.atMotive k (.base .nat) p (.introMotive (.natural x)))
example : verify [] (.pi .one (.base .nat))
    (erasedMotive 1 (.pred 0 (.var 1)) (.var 0)) = true := by decide
example : verify [] (.pi .one (.base .nat))
    (erasedMotive 1 (.pred 0 (.var 1)) (.lit 0)) = false := by decide
example : verify [] (.pi .one (.base .nat))
    (erasedMotive 1 (.motive 0 [.var 0]) (.var 0)) = false := by decide
example : verify [] (.pi .one (.base .nat))
    (erasedMotive 1 (.pred 0 (.var 2)) (.var 0)) = false := by decide

-- The final formal parameter occupies slot zero. Exchanging two
-- indices changes the instantiated family, even with the same arity.
private def indexedId (a : Ty) := Ty.arr .one a a
private def applyId (k : Nat) (xs : List Ix) (p : Ty) : Proof :=
  .atMotive k (indexedId (.motive 0 xs)) p (.introMotive (.lam .one (.localVar 0)))
private def cell (x y : Ix) : Ty := .family 0 (.nat x (.nat y .nil))

example : verify [] (indexedId (.family 0 .nil)) (applyId 0 [] (.family 0 .nil)) = true :=
  by decide
example : verify [] (indexedId (cell (.lit 2) (.lit 5)))
    (applyId 2 [.lit 2,.lit 5] (cell (.var 1) (.var 0))) = true := by decide
example : verify [] (indexedId (cell (.lit 2) (.lit 5)))
    (applyId 2 [.lit 2,.lit 5] (cell (.var 0) (.var 1))) = false := by decide
example : verify [] (indexedId (.family 0 .nil))
    (applyId 2 [.lit 2] (.family 0 .nil)) = false := by decide

-- At arity four a free index starts at four. It still cannot pay
-- for an omitted live occurrence of the ambient linear variable.
example : verify [] (.pi .one (.base .nat))
    (erasedMotive 4 (.pred 0 (.var 4)) (.var 0)) = true := by decide
example : verify [] (.pi .one (.base .nat))
    (erasedMotive 4 (.pred 0 (.var 5)) (.var 0)) = false := by decide
example : verify [] (.pi .one (.base .nat))
    (erasedMotive 4 (.pred 0 (.var 4)) (.lit 0)) = false := by decide

#print axioms verifiedIn
#print axioms verify_convert
#print axioms verified
#print axioms once
#print axioms refutes_fiber
end No.Index
