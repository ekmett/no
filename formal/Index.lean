import Quantitative

/- Natural indices in the LF object language. Natural variables have
   their own de Bruijn stack. An object proof binder does not shift it.
   Indexed atoms can occur under arrows, pairs, refutation and Pi. -/
namespace No.Index
open No.Kernel (Grade)

inductive Ix where
  | var (i : Nat)
  | lit (n : Nat)
  | add (x y : Ix)
  | mul (x y : Ix)
  deriving DecidableEq

abbrev Env := Nat → Nat
abbrev Relations := Nat → Nat → Prop

def eval (ρ : Env) : Ix → Nat
  | .var i => ρ i
  | .lit n => n
  | .add x y => eval ρ x + eval ρ y
  | .mul x y => eval ρ x * eval ρ y

def replace (σ : Nat → Ix) : Ix → Ix
  | .var i => σ i
  | .lit n => .lit n
  | .add x y => .add (replace σ x) (replace σ y)
  | .mul x y => .mul (replace σ x) (replace σ y)

def shift := replace (fun i => .var (i+1))

def lift (σ : Nat → Ix) : Nat → Ix
  | 0 => .var 0
  | i+1 => shift (σ i)

theorem eval_replace (ρ : Env) (σ : Nat → Ix) (e : Ix) :
    eval ρ (replace σ e) = eval (eval ρ ∘ σ) e := by
  induction e <;> simp_all [eval,replace]

theorem eval_shift (ρ : Env) (n : Nat) (e : Ix) :
    eval (Core.cons n ρ) (shift e) = eval ρ e := by
  rw [shift,eval_replace]
  rfl

inductive Ty where
  | base (a : Core.Ty)
  | pred (key : Nat) (index : Ix)
  | lt (x y : Ix)
  | ne (x y : Ix)
  | pi (q : Grade) (b : Ty)
  | arr (q : Grade) (a b : Ty)
  | both (a b : Ty)
  | neg (a : Ty)
  deriving DecidableEq

def map (σ : Nat → Ix) : Ty → Ty
  | .base a => .base a
  | .pred p x => .pred p (replace σ x)
  | .lt x y => .lt (replace σ x) (replace σ y)
  | .ne x y => .ne (replace σ x) (replace σ y)
  | .pi q b => .pi q (map (lift σ) b)
  | .arr q a b => .arr q (map σ a) (map σ b)
  | .both a b => .both (map σ a) (map σ b)
  | .neg a => .neg (map σ a)

def weaken := map (fun i => .var (i+1))
def inst (b : Ty) (x : Ix) := map (Core.cons x Ix.var) b

def holds (v : Nat → Prop) (R : Relations) (ρ : Env) : Ty → Prop
  | .base a => Core.holds v a
  | .pred p x => R p (eval ρ x)
  | .lt x y => eval ρ x < eval ρ y
  | .ne x y => eval ρ x ≠ eval ρ y
  | .pi _ b => ∀ n : Nat, holds v R (Core.cons n ρ) b
  | .arr _ a b => holds v R ρ a → holds v R ρ b
  | .both a b => holds v R ρ a ∧ holds v R ρ b
  | .neg a => ¬ holds v R ρ a

theorem substitute (v : Nat → Prop) (R : Relations) (ρ : Env) (σ : Nat → Ix) (a : Ty) :
    holds v R ρ (map σ a) ↔ holds v R (eval ρ ∘ σ) a := by
  induction a generalizing σ ρ <;> simp_all [map,holds,eval_replace]
  apply forall_congr'
  intro n
  have eq : eval (Core.cons n ρ) ∘ lift σ = Core.cons n (eval ρ ∘ σ) := by
    funext i
    cases i with
    | zero => rfl
    | succ j => exact eval_shift ρ n (σ j)
  rw [eq]

theorem weakening (v R ρ n a) :
    holds v R (Core.cons n ρ) (weaken a) ↔ holds v R ρ a := by
  rw [weaken, substitute]
  rfl

theorem instantiate (v R ρ b x) :
    holds v R ρ (inst b x) ↔ holds v R (Core.cons (eval ρ x) ρ) b := by
  rw [inst, substitute]
  have eq : eval ρ ∘ Core.cons x Ix.var = Core.cons (eval ρ x) ρ := by
    funext i
    cases i <;> rfl
  rw [eq]

-- Partial evaluation is permitted only when a comparison is closed.
def ground : Ix → Option Nat
  | .var _ => none
  | .lit n => some n
  | .add x y => return (← ground x) + (← ground y)
  | .mul x y => return (← ground x) * (← ground y)

theorem ground_ok {e : Ix} {n : Nat} (h : ground e = some n) (ρ : Env) :
    eval ρ e = n := by
  induction e generalizing n with
  | var => contradiction
  | lit => exact Option.some.inj h
  | add x y hx hy | mul x y hx hy =>
    obtain ⟨a,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,h2,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [eval,hx h1,hy h2]

example : inst (.pi .one (.lt (.var 1) (.var 0))) (.var 0) =
    .pi .one (.lt (.var 1) (.var 0)) := rfl
example : inst (.pi .one (.lt (.var 1) (.var 0))) (.lit 17) =
    .pi .one (.lt (.lit 17) (.var 0)) := rfl

#print axioms substitute
#print axioms instantiate
#print axioms ground_ok
end No.Index
