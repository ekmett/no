import Selection
import GraphOperand

/- A single contraction of an additive projection, below eliminations
   and lexical binders. Which such contractions are actually demanded
   after dispatch is a separate question from preservation. -/
namespace No.EventText
open Explicit (Raw)
open Eliminators

inductive MethodStep : Raw → Raw → Prop where
  | left : MethodStep (.proj true (.pair a b)) a
  | right : MethodStep (.proj false (.pair a b)) b
  | frame (f : Demand) : MethodStep x y → MethodStep (f.fill x) (f.fill y)
  | lam : MethodStep x y → MethodStep (.lam x) (.lam y)

namespace MethodStep
variable {x y : Raw}

-- Motives may begin with lambdas. A Core type operand has
-- neither binders nor reducible projections in demand positions.
def inert (binders : Bool) : Raw → Prop
  | .app f x => inert false f ∧ inert false x
  | .lam t => binders ∧ inert binders t
  | .cases t _ _ => inert binders t
  | .proj .. => False
  | .atom n => n % 3 ≠ 2
  | _ => True

theorem active (step : MethodStep x y) (binders : Bool := true) : ¬ inert binders x := by
  induction step generalizing binders with
  | left | right => exact id
  | frame f => cases f <;> cases binders <;> simp_all [Demand.fill,inert]
  | lam _ ih => exact fun h => ih _ h.2

private theorem ix {binders} (v : Index.Ix) : inert binders (indexRaw v) := by
  induction v generalizing binders <;> simp_all [indexRaw,inert]

private theorem args (xs : List Index.Ix) (ok : ∀ b, inert b x) :
    ∀ b, inert b (apps x (xs.map indexRaw)) := by
  induction xs generalizing x with
  | nil => exact ok
  | cons v vs ih => exact ih (x:=.app x (indexRaw v)) (fun _ => ⟨ok _,ix v⟩)

private theorem form {binders} (f : Form) : inert binders f.dataRaw := by
  induction f generalizing binders with
  | atom j => cases j <;> simp [Form.dataRaw,inert] <;> omega
  | head => simp [Form.dataRaw,inert]
  | motive i xs => exact args xs (x:=.var i) (fun _ => True.intro) _
  | _ => simp_all [Form.dataRaw,inert,ix]

theorem core_inert {s : Signature} {g : Graph} {cs i a n}
    (read : (g.statement s).argument cs i = some a) (exp : g.expand n i = some x) :
    inert false x := by
  rcases core_argument read exp with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ix _
  · exact form _

theorem erased_inert {allow} (shape : ErasedOperand x allow) : inert allow x := by
  induction shape with
  | index => exact ix _
  | form => exact form _
  | lam _ ih => exact ⟨rfl,ih⟩

theorem excludes (step : MethodStep x y) (shape : ErasedOperand x) : False :=
  step.active true (erased_inert shape)

end MethodStep

-- The result is a selected subterm of the operand. This bounds the
-- next recursive call even when further projections expose that pair.
private def selectPair : (t : Raw) → {u : Raw // Selection t u}
  | .proj side p =>
    match selectPair p with
    | ⟨.pair a b,hit⟩ =>
      match side with
      | true =>
        let u := selectPair a
        ⟨u.val,.left hit u.property⟩
      | false =>
        let u := selectPair b
        ⟨u.val,.right hit u.property⟩
    | _ => ⟨.proj side p,.same⟩
  | t => ⟨t,.same⟩
termination_by t => sizeOf t
decreasing_by
  all_goals first | simp; done | have s := hit.size; simp at s ⊢; omega

def exposePairs (t : Raw) : Raw := (selectPair t).val

theorem Selection.reached (t : Raw) : Selection t (exposePairs t) :=
  (selectPair t).property

theorem exposePairs_proj (side : Bool) (t : Raw) :
    exposePairs (.proj side t) =
      match exposePairs t with
      | .pair a b => exposePairs (if side then a else b)
      | _ => .proj side t := by
  unfold exposePairs
  rw [selectPair]
  obtain ⟨u,hit⟩ := selectPair t
  cases u <;> cases side <;> rfl

theorem exposePairs_fixed {t : Raw} (final : ∀ side x, t ≠ .proj side x) :
    exposePairs t = t := by
  rw [exposePairs,selectPair.eq_2 t final]

theorem Selection.complete {t u} (step : Selection t u)
    (final : ∀ side x, u ≠ .proj side x) : exposePairs t = u := by
  induction step with
  | same => exact exposePairs_fixed final
  | left _ _ operand arm =>
    rw [exposePairs_proj,operand (by simp)]
    exact arm final
  | right _ _ operand arm =>
    rw [exposePairs_proj,operand (by simp)]
    exact arm final

-- Complete the route before exposing the chosen handler. A prefix
-- reaching a neutral projection is not a selected method.
def selectMethod (u : Raw) : Raw :=
  let term := spine u
  match exposePairs term.1 with
  | .proj .. => u
  | selected => apps selected term.2

theorem selectMethod_shape (u : Raw) :
    selectMethod u = u ∨ ∃ h, Selection (spine u).1 h ∧
      (∀ side x, h ≠ .proj side x) ∧ selectMethod u = apps h (spine u).2 := by
  simp only [selectMethod]
  split
  · exact .inl rfl
  · exact .inr ⟨_,Selection.reached _,by assumption,rfl⟩

theorem MethodStep.under {x y} (step : MethodStep x y) (n : Nat) (fs : List Demand) :
    MethodStep (closeLams n (Demand.plug fs x)) (closeLams n (Demand.plug fs y)) := by
  induction n with
  | zero =>
    induction fs with
    | nil => exact step
    | cons f _ ih => exact .frame f ih
  | succ _ ih => exact .lam ih

#print axioms selectMethod_shape
#print axioms Selection.complete
#print axioms MethodStep.under
#print axioms MethodStep.excludes
end No.EventText
