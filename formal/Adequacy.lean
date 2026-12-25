import Hoas
import HoasUsage

/- The canonical explicit part of 'of' evidence. Hidden LF arguments
   are represented by the indices of Typed, and are omitted from Raw.
   This judgment describes the normalized constructor fragment only. -/
namespace No.Stlc.Hoas
open No.Core

def intro (d : Raw) := Raw.call .ofLam (.abs (.abs d))
def elim (f x : Raw) := Raw.call (.call .ofApp f) x

inductive Typed : Context → Raw → Tp → Raw → Prop where
  | hyp : Γ[i]? = some a → Typed Γ (.var (object i)) a (.var (i*2))
  | lit : Typed Γ (literal n) .base .ofLit
  | lam : Typed (a::Γ) (ren Nat.succ body) b d →
      Typed Γ (lambda body) (.arr a b) (intro d)
  | app : Typed Γ m (.arr a b) f → Typed Γ n a x →
      Typed Γ (applyTm m n) b (elim f x)

def proof {Γ m a} : Of Γ m a → Raw
  | .hyp (i:=i) _ => .var (i*2)
  | .lit => .ofLit
  | .lam b => intro (proof b)
  | .app f x => elim (proof f) (proof x)

theorem represents {Γ m a} (d : Of Γ m a) :
    Typed Γ (encode object m) a (proof d) := by
  induction d with
  | hyp h => exact .hyp h
  | lit => exact .lit
  | lam _ ih =>
    apply Typed.lam
    rw [under_hypothesis]
    exact ih
  | app _ _ f x => exact .app f x

private theorem retract (t : Raw) (ρ τ : Nat → Nat) (ok : ∀ i, ρ (τ i) = i) :
    ren ρ (ren τ t) = t := by
  induction t generalizing ρ τ with
  | var => simp [ren,ok]
  | call _ _ l r => simp only [ren,l ρ τ ok,r ρ τ ok]
  | abs _ ih =>
    apply congrArg Raw.abs
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ok i)
  | _ => rfl

theorem lift_injective {x y : Raw} (eq : ren Nat.succ x = ren Nat.succ y) : x = y := by
  have := congrArg (ren Nat.pred) eq
  simpa only [retract _ Nat.pred Nat.succ (fun _ => rfl)] using this

theorem recover {Γ x a p} (h : Typed Γ x a p) :
    ∃ m, ∃ d : Of Γ m a, encode object m = x ∧ proof d = p := by
  induction h with
  | hyp hit => exact ⟨_,.hyp hit,rfl,rfl⟩
  | lit => exact ⟨_,.lit,rfl,rfl⟩
  | lam _ ih =>
    obtain ⟨m,d,eq,rfl⟩ := ih
    rw [← under_hypothesis] at eq
    exact ⟨.lam m,.lam d,congrArg lambda (lift_injective eq),rfl⟩
  | app _ _ left right =>
    obtain ⟨f,l,rfl,rfl⟩ := left
    obtain ⟨x,r,rfl,rfl⟩ := right
    exact ⟨_,.app l r,rfl,rfl⟩

-- On typable source expressions the object representation also
-- reflects equality, even when the two derivations use different types.
theorem faithful {Γ Δ m n a b} (d : Of Γ m a) (e : Of Δ n b)
    {ρ} (inj : Function.Injective ρ) :
    encode ρ m = encode ρ n ↔ m = n := by
  refine ⟨?_,congrArg (encode ρ)⟩
  intro eq
  induction d generalizing Δ n b ρ with
  | hyp _ =>
    cases e <;> simp [encode,literal,lambda,applyTm] at *
    exact inj eq
  | lit => cases e <;> simp_all [encode,literal,lambda,applyTm]
  | lam _ ih =>
    cases e with
    | lam body =>
      have lift : Function.Injective (liftIndex ρ) := by
        intro i j h
        cases i <;> cases j <;> simp [liftIndex] at *
        exact inj h
      simp only [encode,lambda,Raw.call.injEq,Raw.abs.injEq,true_and] at eq
      exact congrArg Term.lam (ih body lift eq)
    | _ => simp [encode,lambda,literal,applyTm] at eq
  | app _ _ f x =>
    cases e with
    | app g y =>
      simp only [encode,applyTm,Raw.call.injEq,true_and] at eq
      exact congr (congrArg Term.app (f g inj eq.1)) (x y inj eq.2)
    | _ => simp [encode,lambda,literal,applyTm] at eq

theorem typed_iff {Γ x a p} :
    Typed Γ x a p ↔ ∃ m, ∃ d : Of Γ m a, encode object m = x ∧ proof d = p := by
  refine ⟨recover,?_⟩
  rintro ⟨m,d,rfl,rfl⟩
  exact represents d

def project (q : Kernel.Grade) : Raw → Levels.Steps
  | .var i => .ref i
  | .ofLit => .skip
  | .call .ofLam (.abs (.abs d)) => Levels.argument q (.lam .zero (.lam q (project q d)))
  | .call (.call .ofApp f) x => .seq (Levels.argument q (project q f))
      (Levels.argument q (project q x))
  | _ => .blocked

theorem project_ok {Γ m a} (q) (d : Of Γ m a) : project q (proof d) = evidence q d := by
  induction d <;> simp_all [proof,project,intro,elim,evidence]

-- The destination comes from the table of object addresses. Its
-- typing follows from the original context and route, without assuming
-- a proof for the resulting term.
theorem preservationTo {Γ x a p y allows} {σ dest : Nat → Nat}
    (comm : ∀ i, σ (object i) = object (dest i)) (safe : TypedRoute Γ dest)
    (typed : Typed Γ x a p) (evaluated : RunTo σ allows x y) :
    ∃ out, Typed Γ y a out := by
  obtain ⟨m,d,rfl,rfl⟩ := recover typed
  obtain ⟨v,e,_,rfl⟩ := (runTo_iff comm).mp evaluated
  exact ⟨_,represents (preserveAt e d safe).val⟩

theorem preservation {Γ x a p y allows} (typed : Typed Γ x a p) (evaluated : RunAt allows x y) :
    ∃ out, Typed Γ y a out :=
  preservationTo (dest:=id) (σ:=id) (fun _ => rfl) (TypedRoute.id Γ) typed evaluated

theorem linear_preservation {Γ x a p y s r allows} (typed : Typed Γ x a p) (evaluated : RunAt allows x y)
    (fit : List.length s ≤ Γ.length)
    (checked : Levels.exec (blocks .one Γ) (project .one p) (liveSet Γ s) = some r) :
    ∃ out, Typed Γ y a out ∧
      Levels.exec (blocks .one Γ) (project .one out) (liveSet Γ s) = some r := by
  obtain ⟨m,d,rfl,rfl⟩ := recover typed
  obtain ⟨v,e,_,rfl⟩ := runAt_iff.mp evaluated
  rw [project_ok] at checked
  obtain ⟨out,_,_,left⟩ := verified e d fit checked
  exact ⟨proof out,represents out,by rw [project_ok]; exact left⟩

#print axioms faithful
#print axioms typed_iff
#print axioms project_ok
#print axioms preservationTo
#print axioms preservation
#print axioms linear_preservation
end No.Stlc.Hoas
