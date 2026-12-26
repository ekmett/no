import LFRelativeModel

/- Transport the exact mixed environment through weakening and a
   single substitution. A semantic variable carries the entire value,
   including its sort and its result at each argument list. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (lift instantiate Scoped)

-- The binders crossed on the way into a body are kept intact.
-- Insert or remove the ambient slot immediately after them.
variable (M : Model) (ρ : Env M)

private theorem eval_insert (more : Env M) (t : Raw) (bound : Env M) :
    eval M (bound ++ (more ++ ρ)) (lift more.length bound.length t) =
      eval M (bound ++ ρ) t := by
  induction t generalizing bound with
  | var i =>
    by_cases lt : i < bound.length
    · simp [lift,eval,lt,List.getElem?_append_left lt]
    · have ge : bound.length ≤ i := by omega
      rw [lift,if_neg lt,eval,eval,
        List.getElem?_append_right (show bound.length ≤ i + more.length by omega),
        List.getElem?_append_right (show more.length ≤ i + more.length - bound.length by omega),
        List.getElem?_append_right ge]
      rw [show i + more.length - bound.length - more.length = i-bound.length by omega]
  | lam b ih =>
    funext args
    cases args with
    | nil => rfl
    | cons i is => exact congrFun (ih (point i :: bound)) is
  | app f x hf hx => simp only [lift,eval,hf,hx]
  | _ => rfl

theorem eval_lift (newer : Env M) (a : Raw) :
    eval M (newer ++ ρ) (lift newer.length 0 a) = eval M ρ a :=
  eval_insert M ρ newer a []

private theorem eval_remove (x b : Raw) (bound : Env M) :
    eval M (bound ++ ρ) (instantiate [x] bound.length b) =
      eval M (bound ++ eval M ρ x :: ρ) b := by
  induction b generalizing bound with
  | var i =>
    by_cases lt : i < bound.length
    · simp [instantiate,eval,lt,List.getElem?_append_left lt]
    rw [instantiate,if_neg lt,eval,List.getElem?_append_right (by omega : bound.length ≤ i)]
    cases h : i - bound.length with
    | zero => exact eval_lift M ρ bound x
    | succ j =>
      have ge : bound.length ≤ j + bound.length := by omega
      simp [Eliminators.read,lift,eval,List.getElem?_append_right ge]
  | lam b ih =>
    funext args
    cases args with
    | nil => rfl
    | cons i is => exact congrFun (ih (point i :: bound)) is
  | app f x hf hx => simp only [instantiate,eval,hf,hx]
  | _ => rfl

theorem eval_subst (x b : Raw) :
    eval M ρ (instantiate [x] 0 b) = eval M (eval M ρ x :: ρ) b :=
  eval_remove M ρ x b []

-- A plain argument cannot replace an atomic constraint by a new
-- quantifier. A product already present in the body is kept exactly.
private theorem plain_lift (a : Raw) (n d : Nat) : Plain (lift n d a) = Plain a := by
  cases a with
  | var => rw [lift]; split <;> rfl
  | _ => rfl

theorem plain_remove {x : Raw} (ok : Plain x) (b : Raw) (d : Nat) :
    Plain (instantiate [x] d b) = Plain b := by
  cases b with
  | var i =>
    rw [instantiate]
    split
    · rfl
    rw [plain_lift]
    cases i-d with
    | zero => exact ok
    | succ j => rfl
  | _ => rfl

private theorem atomic (ρ : Env M) (a : Raw) (v : Value M) (plain : Plain a) :
    Member M ρ a v ↔ (eval M ρ a []).2 (v []).1 := by
  cases a <;> first | rfl | contradiction

theorem member_insert (more : Env M) (a : Raw) (v : Value M) (bound : Env M) :
    Member M (bound ++ (more ++ ρ)) (lift more.length bound.length a) v ↔
      Member M (bound ++ ρ) a v := by
  induction a generalizing bound v with
  | «universe» => rfl
  | pi q dom cod hd hc =>
    rw [lift,Member,Member]
    apply forall_congr'
    intro x
    rw [hd]
    apply imp_congr_right
    intro _
    exact exists_congr fun y => hc y (x::bound)
  | _ =>
    rw [atomic M _ _ _ (by rw [plain_lift]; rfl),eval_insert]
    rfl

theorem member_lift (newer : Env M) (a : Raw) (v : Value M) :
    Member M (newer ++ ρ) (lift newer.length 0 a) v ↔ Member M ρ a v :=
  member_insert M ρ newer a v []

theorem member_closed (a : Raw) (v : Value M) (ok : Scoped 0 a) :
    Member M ρ a v ↔ Member M [] a v := by
  have eq := member_lift M [] ρ a v
  rwa [Eliminators.lift_fixed ok.no_bound,List.append_nil] at eq

theorem member_remove (x b : Raw) (v : Value M) (ok : Plain x) (bound : Env M) :
    Member M (bound ++ ρ) (instantiate [x] bound.length b) v ↔
      Member M (bound ++ eval M ρ x :: ρ) b v := by
  induction b generalizing bound v with
  | «universe» => rfl
  | pi q dom cod hd hc =>
    rw [instantiate,Member,Member]
    apply forall_congr'
    intro y
    rw [hd]
    apply imp_congr_right
    intro _
    exact exists_congr fun z => hc z (y::bound)
  | _ =>
    rw [atomic M _ _ _ (by rw [plain_remove ok]; rfl),eval_remove]
    rfl

theorem member_subst (x b : Raw) (v : Value M) (ok : Plain x) :
    Member M ρ (instantiate [x] 0 b) v ↔ Member M (eval M ρ x :: ρ) b v :=
  member_remove M ρ x b v ok []

#print axioms plain_remove
#print axioms member_insert
#print axioms member_remove
#print axioms eval_lift
#print axioms eval_subst
#print axioms member_lift
#print axioms member_closed
#print axioms member_subst
end No.LFRelative
