import OpenLawChecks
import RawBounds

/- Universal equations apply the declaration to the variables already
   in scope. Selecting a branch need not inspect its sibling's body. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams)
open Eliminators (Prefix Forward Scoped variables instantiate apps)

variable {p : Prefix} {n key : Nat} {body t u : Raw}

-- The newest variable is at de Bruijn index zero. Source application
-- order is reversed by simultaneous substitution.
theorem original_variables (scope : Scoped n body) :
    instantiate (variables n 0).reverse 0 body = body := by
  have same : instantiate (variables n 0).reverse 0 body = instantiate [] 0 body := by
    apply Eliminators.agree
    intro i used
    simp [Eliminators.read,variables,scope i used]
  exact same.trans (Eliminators.serial_parallel [] body).symm

-- Substitute precisely the original sequence of arguments. The
-- application order and the de Bruijn environment have opposite orders.
theorem call_applied {args : List Raw} (defined : p.body key = some (closeLams n body))
    (length : args.length = n) :
    Forward p (apps (.atom key) args) (instantiate args.reverse 0 body) := by
  apply Foundation.applyDefinition
  rw [defined,Option.some.injEq,length]
  clear defined length
  induction n with
  | zero => rfl
  | succ m ih => exact congrArg Raw.lam ih

theorem call_exact (defined : p.body key = some (closeLams n body)) (scope : Scoped n body) :
    Forward p (apps (.atom key) (variables n 0)) body := by
  have beta := call_applied (args:=variables n 0) defined (by simp [variables])
  rwa [original_variables scope] at beta

abbrev Path := List Bool

-- Root first, with true for fst and false for snd.
def observe (path : Path) (t : Raw) := path.foldl (fun x side => .proj side x) t

def select : Path → Raw → Option Raw
  | [],t => some t
  | true::ps,.pair x _ => select ps x
  | false::ps,.pair _ y => select ps y
  | _,_ => none

theorem observe_forward {path : Path} (step : Forward p t body) (hit : select path body = some u) :
    Forward p (observe path t) u := by
  induction path generalizing t body with
  | nil => cases hit; exact step
  | cons side ps ih =>
    cases side
    · cases body <;> try contradiction
      exact ih (.trans (.proj step) .right) hit
    · cases body <;> try contradiction
      exact ih (.trans (.proj step) .left) hit

theorem select_instantiated {path : Path} (hit : select path body = some u)
    (sub : List Raw) :
    select path (instantiate sub 0 body) = some (instantiate sub 0 u) := by
  induction path generalizing body with
  | nil => cases hit; rfl
  | cons side ps ih =>
    cases side <;> cases body <;> try contradiction
    all_goals exact ih hit

-- The corollary works under any declared substitution, even if the
-- concrete reader allows only scope-checked permutations.
theorem observe_applied {path : Path} {args : List Raw}
    (defined : p.body key = some (closeLams n body)) (length : args.length = n)
    (hit : select path body = some u) :
    Forward p (observe path (apps (.atom key) args)) (instantiate args.reverse 0 u) :=
  observe_forward (call_applied defined length) (select_instantiated hit _)

theorem observe_exact {path : Path}
    (defined : p.body key = some (closeLams n body)) (scope : Scoped n body)
    (hit : select path body = some u) :
    Forward p (observe path (apps (.atom key) (variables n 0))) u :=
  observe_forward (call_exact defined scope) hit

#print axioms call_applied
#print axioms observe_applied
#print axioms call_exact
#print axioms observe_exact
end No.OpenLaw
