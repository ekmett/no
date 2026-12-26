import EliminatorStep

/- Abstract ambient variables, global atoms and the primitive nat in the mixed LF
   telescope. The last argument supplies the innermost new binder.
   References under a lambda or product retain their original scope. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (instantiate lift)

private def selectRef (env : List Raw) (d : Nat) (x fallback : Raw) :=
  match env.idxOf? x with
  | some j => Raw.var (j+d)
  | none => fallback

private def abstractAt (env : List Raw) (d : Nat) : Raw → Raw
  | .var i => if i < d then .var i else
      selectRef env d (.var (i-d)) (.var (i+env.length))
  | .atom i => selectRef env d (.atom i) (.atom i)
  | .nat => selectRef env d .nat .nat
  | .pi q a b => .pi q (abstractAt env d a) (abstractAt env (d+1) b)
  | .lam b => .lam (abstractAt env (d+1) b)
  | .proj s x => .proj s (abstractAt env d x)
  | .inj s x => .inj s (abstractAt env d x)
  | .neg x => .neg (abstractAt env d x)
  | .app x y => .app (abstractAt env d x) (abstractAt env d y)
  | .ann x y => .ann (abstractAt env d x) (abstractAt env d y)
  | .both x y => .both (abstractAt env d x) (abstractAt env d y)
  | .pair x y => .pair (abstractAt env d x) (abstractAt env d y)
  | .cut x y => .cut (abstractAt env d x) (abstractAt env d y)
  | .counter x y => .counter (abstractAt env d x) (abstractAt env d y)
  | .unpack x y => .unpack (abstractAt env d x) (abstractAt env d y)
  | .cases x y z => .cases (abstractAt env d x) (abstractAt env d y) (abstractAt env d z)
  | t => t

-- Arguments are in declaration order. The rightmost match wins.
-- Other arguments occupy a binder but introduce no rewrite.
def abstractMotive (args : List Raw) (goal : Raw) := abstractAt args.reverse 0 goal

private theorem found {env : List Raw} {x : Raw} {i : Nat}
    (hit : env.idxOf? x = some i) : env[i]? = some x := by
  induction env generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.idxOf?_cons] at hit
    split at hit
    · next h => cases hit; simp [eq_of_beq h]
    · obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih h

private theorem selected (env : List Raw) (d : Nat) (x fallback : Raw)
    (miss : instantiate env d fallback = lift d 0 x) :
    instantiate env d (selectRef env d x fallback) = lift d 0 x := by
  unfold selectRef
  split
  · rename_i j hit
    simp [instantiate,Eliminators.read,found hit,show ¬ j+d < d by omega]
  · exact miss

private theorem restored (env : List Raw) (d : Nat) (t : Raw) :
    instantiate env d (abstractAt env d t) = t := by
  induction t generalizing d with
  | var i =>
    by_cases low : i < d
    · simp [abstractAt,instantiate,low]
    rw [abstractAt,if_neg low]
    have miss : instantiate env d (.var (i+env.length)) = lift d 0 (.var (i-d)) := by
      have high : env.length ≤ i+env.length-d := by omega
      simp [instantiate,show ¬i+env.length < d by omega,Eliminators.read,
        List.getElem?_eq_none high,show i+env.length-d-env.length=i-d by omega]
    rw [selected _ _ _ _ miss]
    simp [lift,Nat.sub_add_cancel (Nat.le_of_not_gt low)]
  | atom i => exact selected env d (.atom i) (.atom i) rfl
  | nat => exact selected env d .nat .nat rfl
  | _ => simp_all [abstractAt,instantiate]

theorem inst_abstractMotive (args : List Raw) (goal : Raw) :
    instantiate args.reverse 0 (abstractMotive args goal) = goal :=
  restored args.reverse 0 goal

-- The local binder remains local. The global and ambient index
-- occupy different formal slots, and the unselected variable moves.
example : abstractMotive [.var 0,.atom 7]
    (.pi .one (.var 1) (.app (.app (.app (.atom 8) (.var 0)) (.var 1)) (.atom 7))) =
    .pi .one (.var 3) (.app (.app (.app (.atom 8) (.var 0)) (.var 2)) (.var 1)) := rfl

example : abstractMotive [.var 0,.nat,.var 0] (.lam (.app (.app (.atom 8) .nat) (.var 1))) =
    .lam (.app (.app (.atom 8) (.var 2)) (.var 1)) := rfl

#print axioms inst_abstractMotive
end No.LFRelative
