import Stlc

/- Canonical higher-order syntax for the term indices of examples/stlc.no.
   Object abstraction is the constant lam applied to an LF abstraction.
   Object application is distinct from LF application. Other signatures
   and the process of normalizing arbitrary LF terms are outside the model. -/
namespace No.Stlc.Hoas
open No.Core

inductive Raw where
  | var (i : Nat)
  | num (n : Nat)
  | lit | lam | app
  | ofLit | ofLam | ofApp
  | abs (body : Raw)
  | call (f x : Raw)
  | invalid

def literal (n : Nat) := Raw.call .lit (.num n)
def lambda (b : Raw) := Raw.call .lam (.abs b)
def applyTm (m n : Raw) := Raw.call (.call .app m) n

def encode (ρ : Nat → Nat) : Term → Raw
  | .num n => literal n
  | .var i => .var (ρ i)
  | .lam b => lambda (encode (liftIndex ρ) b)
  | .app m n => applyTm (encode ρ m) (encode ρ n)
  | _ => .invalid

def ren (ρ : Nat → Nat) : Raw → Raw
  | .var i => .var (ρ i)
  | .call f x => .call (ren ρ f) (ren ρ x)
  | .abs b => .abs (ren (liftIndex ρ) b)
  | x => x

def up (s : Nat → Raw) : Nat → Raw
  | 0 => .var 0
  | i+1 => ren Nat.succ (s i)

def sub (s : Nat → Raw) : Raw → Raw
  | .var i => s i
  | .call f x => .call (sub s f) (sub s x)
  | .abs b => .abs (sub (up s) b)
  | x => x

def beta (b x : Raw) := sub (cons x Raw.var) b

theorem natural (t : Term) (ρ τ σ : Nat → Nat) (eq : ∀ i, ρ (σ i) = τ i) :
    encode ρ (Stlc.rename σ t) = encode τ t := by
  induction t generalizing ρ τ σ with
  | var i => exact congrArg Raw.var (eq i)
  | lam b ih =>
    apply congrArg lambda
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (eq i)
  | app m n l r =>
    simp only [Stlc.rename,walk,encode] at *
    rw [l _ _ _ eq,r _ _ _ eq]
  | _ => rfl

theorem rename_index (t : Term) (ρ τ σ : Nat → Nat) (eq : ∀ i, σ (ρ i) = τ i) :
    ren σ (encode ρ t) = encode τ t := by
  induction t generalizing ρ τ σ with
  | var i => exact congrArg Raw.var (eq i)
  | lam b ih =>
    apply congrArg lambda
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (eq i)
  | app m n l r =>
    simp only [encode,applyTm,ren]
    rw [l _ _ _ eq,r _ _ _ eq]
  | _ => rfl

theorem shift_index (t : Term) (ρ) :
    encode (liftIndex ρ) (shift t) = ren Nat.succ (encode ρ t) := by
  exact (natural t _ (Nat.succ ∘ ρ) Nat.succ (fun _ => rfl)).trans
    (rename_index t ρ _ Nat.succ (fun _ => rfl)).symm

theorem substitution_index (t : Term) (ρ τ : Nat → Nat) (σ : Nat → Term) (s : Nat → Raw)
    (eq : ∀ i, encode ρ (σ i) = s (τ i)) :
    encode ρ (Stlc.replace σ t) = sub s (encode τ t) := by
  induction t generalizing ρ τ σ s with
  | var i => exact eq i
  | lam b ih =>
    apply congrArg lambda
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [liftTerm,shift_index,eq]
      rfl
  | app m n l r =>
    simp only [Stlc.replace,walk,encode,applyTm,sub] at *
    rw [l _ _ _ _ eq,r _ _ _ _ eq]
  | _ => rfl

-- The LF beta step F V is exactly the substitution in evApp.
theorem beta_index (t v : Term) (ρ) :
    encode ρ (subst v t) = beta (encode (liftIndex ρ) t) (encode ρ v) := by
  unfold subst beta
  apply substitution_index
  intro i
  cases i <;> rfl

def object (i : Nat) := i*2+1

-- An ofLam body has an additional typing hypothesis above the
-- term variable. This is the shift from F to its occurrence under h.
theorem under_hypothesis (b : Term) :
    ren Nat.succ (encode (liftIndex object) b) = encode object b := by
  apply rename_index
  intro i
  cases i <;> simp [liftIndex,object] <;> omega

inductive Run : Raw → Raw → Prop where
  | lit : Run (literal n) (literal n)
  | lam : Run (lambda f) (lambda f)
  | app : Run m (lambda f) → Run n v → Run (beta f v) w → Run (applyTm m n) w

theorem forward {m v} (ρ) (e : Eval m v) : Run (encode ρ m) (encode ρ v) := by
  induction e with
  | lit => exact .lit
  | lam => exact .lam
  | app _ _ _ f x r =>
    rw [beta_index] at r
    exact .app f x r

private theorem inv_literal {ρ m n} (h : encode ρ m = literal n) : m = .num n := by
  cases m <;> simp_all [encode,literal,lambda,applyTm]

private theorem inv_lambda {ρ m f} (h : encode ρ m = lambda f) :
    ∃ b, m = .lam b ∧ encode (liftIndex ρ) b = f := by
  cases m <;> simp_all [encode,literal,lambda,applyTm]

private theorem inv_app {ρ m x y} (h : encode ρ m = applyTm x y) :
    ∃ t u, m = .app t u ∧ encode ρ t = x ∧ encode ρ u = y := by
  cases m <;> simp_all [encode,literal,lambda,applyTm]
  exact ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem backward {i o} (ρ) (h : Run i o) :
    ∀ m, encode ρ m = i → ∃ v, Nonempty (Eval m v) ∧ encode ρ v = o := by
  induction h with
  | lit =>
    intro m eq
    cases inv_literal eq
    exact ⟨_,⟨.lit⟩,rfl⟩
  | lam =>
    intro m eq
    obtain ⟨b,rfl,rfl⟩ := inv_lambda eq
    exact ⟨_,⟨.lam⟩,rfl⟩
  | app _ _ _ f x r =>
    intro m eq
    obtain ⟨t,u,rfl,tx,uy⟩ := inv_app eq
    obtain ⟨fnVal,⟨ef⟩,body⟩ := f t tx
    obtain ⟨b,rfl,rfl⟩ := inv_lambda body
    obtain ⟨v,⟨ex⟩,rfl⟩ := x u uy
    obtain ⟨w,⟨er⟩,result⟩ := r (subst v b) (beta_index b v ρ)
    exact ⟨w,⟨.app ef ex er⟩,result⟩

theorem run_iff {ρ t raw} :
    Run (encode ρ t) raw ↔ ∃ v, Nonempty (Eval t v) ∧ encode ρ v = raw := by
  constructor
  · exact fun h => backward ρ h t rfl
  · rintro ⟨v,⟨e⟩,rfl⟩
    exact forward ρ e

theorem deterministic {ρ t v w}
    (h : Run (encode ρ t) v) (g : Run (encode ρ t) w) : v = w := by
  obtain ⟨m,⟨e⟩,rfl⟩ := run_iff.mp h
  obtain ⟨n,⟨f⟩,rfl⟩ := run_iff.mp g
  exact congrArg (encode ρ) (Stlc.unique e f)

#print axioms beta_index
#print axioms under_hypothesis
#print axioms run_iff
#print axioms deterministic
end No.Stlc.Hoas
