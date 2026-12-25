import Stlc

/- Canonical higher-order syntax for the term indices of examples/stlc.no.
   Object abstraction is the constant lam applied to an LF abstraction.
   Object application is distinct from LF application. Other signatures
   and the process of normalizing arbitrary LF terms are outside the model. -/
namespace No.Stlc.Hoas
open No.Core

inductive Raw where
  | var (i : Nat)
  -- Local evaluation evidence is distinct from de Bruijn variables.
  | evaluation (i : Nat)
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

-- A permission grants access to an object address. The route then
-- determines the result address. Neither address is a typing proof.
inductive RunTo (σ : Nat → Nat) (allows : Nat → Prop) : Raw → Raw → Prop where
  | hyp : allows i → RunTo σ allows (.var i) (.var (σ i))
  | lit : RunTo σ allows (literal n) (literal n)
  | lam : RunTo σ allows (lambda f) (lambda f)
  | app : RunTo σ allows m (lambda f) → RunTo σ allows n v → RunTo σ allows (beta f v) w →
      RunTo σ allows (applyTm m n) w

abbrev RunAt := RunTo id
abbrev Run := RunAt (fun _ => False)

theorem variable_iff {σ allows i y} :
    RunTo σ allows (.var i) y ↔ allows i ∧ y = .var (σ i) := by
  constructor
  · intro h
    cases h with
    | hyp hit => exact ⟨hit,rfl⟩
  · rintro ⟨hit,rfl⟩
    exact .hyp hit

example (i y) : ¬Run (.var i) y := fun h => (variable_iff.mp h).1

theorem forwardTo {dest σ m v allows} (ρ : Nat → Nat) (comm : ∀ i, σ (ρ i) = ρ (dest i))
    (e : EvalAt dest m v) (ok : e.Licensed (allows ∘ ρ)) :
    RunTo σ allows (encode ρ m) (encode ρ v) := by
  induction e with
  | hyp =>
    rw [encode,encode,← comm]
    exact .hyp ok
  | lit => exact .lit
  | lam => exact .lam
  | app _ _ _ f x r =>
    have result := r ok.2.2
    rw [beta_index] at result
    exact .app (f ok.1) (x ok.2.1) result

theorem forward {m v allows} (ρ) (e : Eval m v) (ok : e.Licensed (allows ∘ ρ)) :
    RunAt allows (encode ρ m) (encode ρ v) :=
  forwardTo ρ (fun _ => rfl) e ok

private theorem inv_var {ρ m i} (h : encode ρ m = .var i) :
    ∃ j, m = .var j ∧ ρ j = i := by
  cases m <;> simp_all [encode,literal,lambda,applyTm]

private theorem inv_literal {ρ m n} (h : encode ρ m = literal n) : m = .num n := by
  cases m <;> simp_all [encode,literal,lambda,applyTm]

private theorem inv_lambda {ρ m f} (h : encode ρ m = lambda f) :
    ∃ b, m = .lam b ∧ encode (liftIndex ρ) b = f := by
  cases m <;> simp_all [encode,literal,lambda,applyTm]

private theorem inv_app {ρ m x y} (h : encode ρ m = applyTm x y) :
    ∃ t u, m = .app t u ∧ encode ρ t = x ∧ encode ρ u = y := by
  cases m <;> simp_all [encode,literal,lambda,applyTm]
  exact ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem backwardTo {dest σ i o allows} (ρ : Nat → Nat) (comm : ∀ j, σ (ρ j) = ρ (dest j))
    (h : RunTo σ allows i o) :
    ∀ m, encode ρ m = i →
      ∃ v, ∃ e : EvalAt dest m v, e.Licensed (allows ∘ ρ) ∧ encode ρ v = o := by
  induction h with
  | hyp hit =>
    intro m eq
    obtain ⟨j,rfl,rfl⟩ := inv_var eq
    exact ⟨_,.hyp,hit,congrArg Raw.var (comm j).symm⟩
  | lit =>
    intro m eq
    cases inv_literal eq
    exact ⟨_,.lit,trivial,rfl⟩
  | lam =>
    intro m eq
    obtain ⟨b,rfl,rfl⟩ := inv_lambda eq
    exact ⟨_,.lam,trivial,rfl⟩
  | app _ _ _ f x r =>
    intro m eq
    obtain ⟨t,u,rfl,tx,uy⟩ := inv_app eq
    obtain ⟨fnVal,ef,validF,body⟩ := f t tx
    obtain ⟨b,rfl,rfl⟩ := inv_lambda body
    obtain ⟨v,ex,validX,rfl⟩ := x u uy
    obtain ⟨w,er,validR,result⟩ := r (subst v b) (beta_index b v ρ)
    exact ⟨w,.app ef ex er,⟨validF,validX,validR⟩,result⟩

theorem runTo_iff {ρ dest σ : Nat → Nat} {t raw allows} (comm : ∀ i, σ (ρ i) = ρ (dest i)) :
    RunTo σ allows (encode ρ t) raw ↔
      ∃ v, ∃ e : EvalAt dest t v, e.Licensed (allows ∘ ρ) ∧ encode ρ v = raw := by
  constructor
  · exact fun h => backwardTo ρ comm h t rfl
  · rintro ⟨v,e,ok,rfl⟩
    exact forwardTo ρ comm e ok

theorem runAt_iff {ρ t raw allows} :
    RunAt allows (encode ρ t) raw ↔
      ∃ v, ∃ e : Eval t v, e.Licensed (allows ∘ ρ) ∧ encode ρ v = raw :=
  runTo_iff (fun _ => rfl)

-- No local rule can occur in a closed, well-typed derivation. The
-- original correspondence holds even if the observer permits more.
theorem run_iff {ρ t raw a} (d : Of [] t a) (allows : Nat → Prop := fun _ => False) :
    RunAt allows (encode ρ t) raw ↔ ∃ v, Nonempty (Eval t v) ∧ encode ρ v = raw := by
  rw [runAt_iff]
  constructor
  · rintro ⟨v,e,_,h⟩
    exact ⟨v,⟨e⟩,h⟩
  · rintro ⟨v,⟨e⟩,h⟩
    exact ⟨v,e,(e.closed d).mono (fun _ h => h.elim),h⟩

theorem deterministic {σ p q x v w}
    (h : RunTo σ p x v) (g : RunTo σ q x w) : v = w := by
  induction h generalizing w with
  | hyp | lit | lam => cases g; rfl
  | app _ _ _ f n b =>
    cases g with
    | app h k t =>
      have same := f h
      simp [lambda] at same
      cases same
      cases n k
      exact b t

#print axioms beta_index
#print axioms under_hypothesis
#print axioms variable_iff
#print axioms runTo_iff
#print axioms runAt_iff
#print axioms run_iff
#print axioms deterministic
end No.Stlc.Hoas
