import Checker
import Usage

/- Check the explicit object certificate and derive its usage flow from
   the very same types and application grades. No separate flow witness
   is accepted from the caller. -/
namespace No.Quantitative
open No.Core No.Usage
open No.Kernel (Grade)

def linear (q : Grade) := decide (q = .one)

-- Only quantity-one variables occupy slots in the residual budget.
def lookup (grades : List Grade) (i : Nat) : Flow :=
  match grades[i]? with
  | some .one => .read ((grades.take i).countP linear)
  | some .many => .skip
  | _ => .blocked

def arg : Grade → Flow → Flow
  | .zero, t => .erased t
  | .one, t => t
  | .many, t => .many t

def scope : Grade → Flow → Flow
  | .one, t => .bind t
  | _, t => t

def flow (gs : List Grade) (goal : Ty) : Evidence → Flow
  | .var i => lookup gs i
  | .num _ | .decide => .skip
  | .introTy t =>
    match goal with
    | .allTy b => flow gs b t
    | _ => .blocked
  | .elimTy b _ t => flow gs (.allTy b) t
  | .hide s n =>
    match goal with
    | .neg (.allTy b) => flow gs (.neg (inst b s)) n
    | _ => .blocked
  | .openTy b p h =>
    .seq (flow gs (.neg (.allTy b)) p) (flow gs (.allTy (.arr (.neg b) (raiseTy goal))) h)
  | .lam t =>
    match goal with
    | .arr _ b q => scope q (flow (q::gs) b t)
    | _ => .blocked
  | .app q a f x => .seq (flow gs (.arr a goal q) f) (arg q (flow gs a x))
  | .pair l r =>
    match goal with
    | .both a b => .alt (flow gs a l) (flow gs b r)
    | _ => .blocked
  | .fst b p => flow gs (.both goal b) p
  | .snd a p => flow gs (.both a goal) p
  | .inl x =>
    match goal with
    | .neg (.both (.neg a) (.neg _)) => flow gs a x
    | _ => .blocked
  | .inr y =>
    match goal with
    | .neg (.both (.neg _) (.neg b)) => flow gs b y
    | _ => .blocked
  | .cases a b s l r => .seq (flow gs (either a b) s)
      (.alt (flow gs (.arr a goal) l) (flow gs (.arr b goal) r))
  | .counter x n =>
    match goal with
    | .neg (.arr a b q) => .seq (arg q (flow gs a x)) (flow gs (.neg b) n)
    | _ => .blocked
  | .unpack q a b s h => .seq (flow gs (.neg (.arr a b q)) s)
      (flow gs (.arr a (.arr (.neg b) goal) q) h)
  | .cut a x n => .seq (flow gs a x) (flow gs (.neg a) n)
  | .convert a e => flow gs a e

def verify (Γ : Ctx) (gs : List Grade) (goal : Ty) (e : Evidence) (budget : Env) :
    Option Env :=
  if gs.length = Γ.length ∧ budget.length = gs.countP linear ∧
      Core.check Γ goal e = true then run (flow gs goal e) budget
  else none

theorem sound {Γ gs goal e budget rest}
    (ok : verify Γ gs goal e budget = some rest) :
    Has Γ (erase e) goal ∧
    ∀ counts, Path (flow gs goal e) counts →
      ∀ i, counts i + units rest i = units budget i := by
  unfold verify at ok
  split at ok
  · rename_i checked
    exact ⟨Core.sound checked.2.2,fun _ p => balance ok p⟩
  · contradiction

def closed (goal : Ty) (e : Evidence) : Bool :=
  decide (verify [] [] goal e [] = some [])

theorem derives {goal e} (ok : closed goal e = true) : Has [] (erase e) goal :=
  (sound (of_decide_eq_true ok : verify [] [] goal e [] = some [])).1

theorem rejects_void (e : Evidence) : closed .void e = false := by
  cases ok : closed .void e with
  | true => exact False.elim (no_closed_void _ (derives ok))
  | false => rfl

theorem linear_once {a b t} (ok : closed (.arr a b .one) (.lam t) = true)
    {counts} (p : Path (flow [.one] b t) counts) : counts 0 = 1 := by
  have h : verify [] [] (.arr a b .one) (.lam t) [] = some [] := of_decide_eq_true ok
  unfold verify at h
  split at h
  · exact binder_once h p
  · contradiction

open Ty
example : closed (arr nat nat .one) (.lam (.var 0)) = true := by decide
example : closed (arr nat nat .one) (.lam (.num 7)) = false := by decide
example : closed (arr nat nat .zero) (.lam (.var 0)) = false := by decide
example : closed (arr nat (both nat nat)) (.lam (.pair (.var 0) (.var 0))) = true := by decide
example : closed (arr nat (both nat nat)) (.lam (.pair (.var 0) (.num 0))) = false := by decide
example : closed (arr nat nat .one)
    (.lam (.app .many nat (.lam (.var 0)) (.var 0))) = false := by decide
-- The erased argument can drop its own linear input and mention an outer
-- linear variable again. A computational occurrence must still consume it.
example : closed (arr nat nat .one)
    (.lam (.app .zero (arr nat nat) (.lam (.var 1)) (.lam (.var 1)))) = true := by decide
example : closed (arr nat nat .one)
    (.lam (.app .zero (arr nat nat) (.lam (.num 1)) (.lam (.var 1)))) = false := by decide
-- A grade change cannot be smuggled through conversion.
example : closed (arr nat nat .many)
    (.convert (arr nat nat .one) (.lam (.var 0))) = false := by decide

#print axioms sound
#print axioms rejects_void
#print axioms linear_once
end No.Quantitative
