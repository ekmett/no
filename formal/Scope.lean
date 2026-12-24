import Core

/- Substitution can reuse any subtree whose variables are all protected
   by the current binder depth. Terms here contain no unsolved symbols. -/
namespace No.Core
open Term

def loose : Term → Nat
  | .var i => i+1
  | .num _ | .decide => 0
  | .lam t => loose t - 1
  | .app f x | .pair f x | .counter f x | .unpack f x | .cut f x =>
    max (loose f) (loose x)
  | .proj _ p | .inj _ p | .hide p => loose p
  | .cases s l r => max (loose s) (max (loose l) (loose r))

theorem Has.scoped {Γ t a} (h : Has Γ t a) : loose t ≤ Γ.length := by
  induction h with
  | var mem =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp mem
    exact lt
  | _ => simp_all [loose] <;> omega

def Protects {ρ : Type} (read : ρ → Nat → Term) (σ : ρ) (d : Nat) :=
  ∀ i, i < d → read σ i = var i

theorem walk_fixed {ρ : Type} (read : ρ → Nat → Term) (up : ρ → ρ)
    (lift : ∀ s d, Protects read s d → Protects read (up s) (d+1))
    {σ : ρ} {d : Nat} (unchanged : Protects read σ d)
    {t : Term} (fixed : loose t ≤ d) : walk read up σ t = t := by
  induction t generalizing σ d with
  | var i => exact unchanged i fixed
  | lam t ih =>
    have in_scope : loose t ≤ d+1 := by simp [loose] at fixed; omega
    exact congrArg lam (ih (lift σ d unchanged) in_scope)
  | num | decide => rfl
  | app _ _ l r | pair _ _ l r | counter _ _ l r | unpack _ _ l r | cut _ _ l r =>
    simp only [loose, Nat.max_le] at fixed
    simp only [walk, l unchanged fixed.1, r unchanged fixed.2]
  | proj _ _ ih | inj _ _ ih | hide _ ih =>
    simp only [loose] at fixed
    simp only [walk, ih unchanged fixed]
  | cases _ _ _ s l r =>
    simp only [loose, Nat.max_le] at fixed
    simp only [walk, s unchanged fixed.1, l unchanged fixed.2.1, r unchanged fixed.2.2]

theorem rename_fixed {d : Nat} {σ : Nat → Nat}
    (fixed : ∀ i, i < d → σ i = i) {t : Term} (inside : loose t ≤ d) :
    walk (fun f i => var (f i)) liftIndex σ t = t := by
  refine walk_fixed (fun f i => var (f i)) liftIndex ?_ (σ:=σ) (d:=d) ?_ inside
  · intro f n ok i hi
    cases i with
    | zero => rfl
    | succ i =>
      have e : f i = i := Term.var.inj (ok i (by omega))
      change var (liftIndex f (i+1)) = var (i+1)
      simp [liftIndex, e]
  · intro i hi
    exact congrArg var (fixed i hi)

theorem substitution_fixed {d : Nat} {σ : Nat → Term}
    (fixed : ∀ i, i < d → σ i = var i) {t : Term} (inside : loose t ≤ d) :
    walk (fun f i => f i) liftTerm σ t = t := by
  refine walk_fixed (fun (f : Nat → Term) i => f i) liftTerm ?_ (σ:=σ) (d:=d) fixed inside
  intro f n ok i hi
  cases i with
  | zero => rfl
  | succ i =>
    have e : f i = var i := ok i (by omega)
    change liftTerm f (i+1) = var (i+1)
    rw [liftTerm, e]
    rfl

theorem closed_subst {t : Term} {a : Ty} (h : Has [] t a) (x : Term) :
    subst x t = t := by
  exact substitution_fixed (d := 0) (by intro i hi; omega) h.scoped

theorem closed_shift {t : Term} {a : Ty} (h : Has [] t a) : shift t = t := by
  exact rename_fixed (d := 0) (by intro i hi; omega) h.scoped

#print axioms Has.scoped
#print axioms walk_fixed
#print axioms closed_subst
#print axioms closed_shift
end No.Core
