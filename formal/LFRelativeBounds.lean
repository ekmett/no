import LFRelativeSubst

/- The relative signatures expose only the fixed void body. Replay
   applications with the kernel's unconsumed product and mixed binder
   stack. Check argument and result substitutions before making copies. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine Telescope)
open Usage (Flow)
open Meter (Paid reserve normalize)

namespace Meter

private def context (globals : Nat → Option Raw) (locals : Telescope) : Signature :=
  ⟨primitive,globals,locals,1⟩

-- Each comparison pays separately for the inferred type and the goal.
-- Only the prepaid results reach structural equality.
private def fits (globals : Nat → Option Raw) (locals : Telescope) (goal : Raw)
    (t : Spine) (fuel : Nat) : Paid fuel ((context globals locals).fit goal t) := do
  let ⟨(ty,n),a,typed⟩ ← subst t.args t.rest fuel
  let ⟨(left,m),b,fromTy⟩ ← normalize ty n
  let ⟨(right,l),c,fromGoal⟩ ← normalize goal m
  if same : left = right then
    return ⟨(t.flow,l),Nat.le_trans c (Nat.le_trans b a),by
      have agree : (context globals locals).agrees t.ty goal := by
        change Eliminators.aliases primitive 1 (Eliminators.instantiate t.args 0 t.rest) =
          Eliminators.aliases primitive 1 goal
        rw [Option.some.inj typed,Option.some.inj fromTy,Option.some.inj fromGoal]
        exact same
      rw [Signature.fit,if_pos agree]⟩
  failure

mutual
private def infer (g : Nat → Option Raw) (ls : Telescope) (t : Raw) (fuel : Nat) :
    Paid fuel ((context g ls).infer t) :=
  match t with
  | .var j => do
    -- Allow one pass each for the length, declaration lookup, grade
    -- map and lookup, take and linear-prefix count.
    let overhead := 6*ls.length
    if overhead ≤ fuel then
      let ⟨(_,a),hit⟩ ← ls[j]?.attach
      let ⟨n,room⟩ ← reserve a (fuel-overhead)
      return ⟨(⟨Eliminators.lift (j+1) 0 a,[],Quantitative.lookup (ls.map Prod.fst) j⟩,n),
        Nat.le_trans (Nat.le_of_lt room) (Nat.sub_le ..),by
          simp only [Signature.infer,context,hit,Option.bind_eq_bind,Option.bind_some]
          rfl⟩
    failure
  | .app f x => do
    let ⟨(head,n),a,fn⟩ ← infer g ls f fuel
    match rest : head.rest with
    | .pi q dom body =>
      let ⟨(input,m),b,insert⟩ ← subst head.args dom n
      let ⟨(u,l),c,arg⟩ ← checking g ls input x m
      return ⟨(⟨body,x::head.args,.seq head.flow (Quantitative.arg q u)⟩,l),
        Nat.le_trans c (Nat.le_trans b a),by
          simp only [Signature.infer,fn,Option.bind_eq_bind,Option.bind_some,Signature.push,rest,
            Option.some.inj insert,arg]
          rfl⟩
    | _ => failure
  | other => do
    let ⟨result,ok⟩ ← ((context g ls).infer other).attach
    return ⟨(result,fuel),Nat.le_refl _,ok⟩
termination_by sizeOf t * 2
decreasing_by all_goals simp_wf <;> omega

private def checking (g : Nat → Option Raw) (ls : Telescope) (goal t : Raw) (fuel : Nat) :
    Paid fuel ((context g ls).check goal t) :=
  match t with
  | .lam body => do
    let ⟨(prod,n),a,typed⟩ ← normalize goal fuel
    match prod with
    | .pi q dom cod =>
      let ⟨(u,m),b,ok⟩ ← checking g ((q,dom)::ls) cod body n
      return ⟨(Quantitative.scope q u,m),Nat.le_trans b a,by
        have shape : Eliminators.aliases primitive 1 goal = .pi q dom cod := Option.some.inj typed
        simp only [Signature.check,context,shape,Option.bind_eq_bind]
        rw [show (⟨primitive,g,(q,dom)::ls,1⟩ : Signature) = context g ((q,dom)::ls) from rfl,ok]
        rfl⟩
    | _ => failure
  | other => do
    let ⟨(head,n),a,hit⟩ ← infer g ls other fuel
    let ⟨(u,m),b,ok⟩ ← fits g ls goal head n
    return ⟨(u,m),Nat.le_trans b a,by
      have neutral : ∀ body, other = .lam body → False := by
        rintro _ rfl; simp [Signature.infer] at hit
      rw [Signature.check.eq_2 _ _ _ neutral,hit,Option.bind_some]
      exact ok⟩
termination_by sizeOf t * 2 + 1
decreasing_by all_goals simp_wf <;> omega
end

-- Classify a product one domain at a time. The same signature is
-- extended only in its codomain, keeping the original binder grade.
private def formation (g : Nat → Option Raw) (ls : Telescope) :
    (t : Raw) → (fuel : Nat) → Paid fuel ((context g ls).formed t)
  | .universe,fuel => some ⟨(.kind,fuel),Nat.le_refl _,rfl⟩
  | .pi q a b,fuel => do
    let ⟨(d,n),first,dom⟩ ← formation g ls a fuel
    if allowed : d = .object ∨ q = .zero then
      let ⟨(e,m),rest,cod⟩ ← formation g ((q,a)::ls) b n
      return ⟨(e,m),Nat.le_trans rest first,
        Signature.formed_pi.mpr ⟨⟨d,dom,allowed⟩,cod⟩⟩
    failure
  | t,fuel => do
    let ⟨(_,n),le,ok⟩ ← checking g ls .universe t fuel
    return ⟨(.object,n),le,Signature.formed_of_check ok⟩

end Meter

def formed (rows : Array Entry) (stop : Nat) (ty : Raw) (fuel : Nat) :
    Option (Kernel.Class × Nat) := do
  let left ← reserve ty fuel
  return (← Meter.formation (arrayPrefix rows stop).globals [] ty left.val).val

def check (rows : Array Entry) (goal term : Raw) (fuel : Nat) :
    Option (Flow × Nat) := do
  let initial ← reserve term fuel
  let left ← reserve goal initial.val
  return (← Meter.checking (arrayPrefix rows rows.size).globals [] goal term left.val).val

variable {rows : Array Entry} {stop fuel left : Nat} {ty goal term : Raw}
    {c : Kernel.Class} {u : Flow}

private theorem formed_ok (ok : formed rows stop ty fuel = some (c,left)) :
    (arrayPrefix rows stop).formed ty = some c ∧ left < fuel := by
  obtain ⟨⟨n,paid⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,le,eq⟩,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  exact ⟨eq,Nat.lt_of_le_of_lt le paid⟩

private theorem check_ok (ok : check rows goal term fuel = some (u,left)) :
    (arrayPrefix rows rows.size).check goal term = some u ∧ left < fuel := by
  obtain ⟨⟨n,paid⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨m,invested⟩,_,rest⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,le,eq⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact ⟨eq,Nat.lt_of_le_of_lt le (Nat.lt_trans invested paid)⟩

theorem formed_eq (ok : formed rows stop ty fuel = some (c,left)) :
    (arrayPrefix rows stop).formed ty = some c := (formed_ok ok).1

theorem check_eq (ok : check rows goal term fuel = some (u,left)) :
    (arrayPrefix rows rows.size).check goal term = some u := (check_ok ok).1

theorem formed_less (ok : formed rows stop ty fuel = some (c,left)) :
    left < fuel := (formed_ok ok).2

theorem check_less (ok : check rows goal term fuel = some (u,left)) :
    left < fuel := (check_ok ok).2


open EventText.CoreReduct (dimensions)

-- Successful checks have already scanned the complete input trees and
-- set aside the same number of units for their checking traversal.
theorem formed_cost (ok : formed rows stop ty fuel = some (c,left)) :
    left + 2*(dimensions ty).1 ≤ fuel := by
  obtain ⟨⟨n,_⟩,hit,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,le,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  rw [((Meter.reserve_cost ..).2 hit).1]
  exact Nat.add_le_add_right le _

theorem check_cost (ok : check rows goal term fuel = some (u,left)) :
    left + 2*(dimensions goal).1 + 2*(dimensions term).1 ≤ fuel := by
  obtain ⟨⟨n,_⟩,first,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨m,_⟩,second,rest⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,le,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have h : fuel = n + 2*(dimensions term).1 := ((Meter.reserve_cost ..).2 first).1
  have k : n = m + 2*(dimensions goal).1 := ((Meter.reserve_cost ..).2 second).1
  rw [h,k]
  exact Nat.add_le_add_right (Nat.add_le_add_right le _) _

#print axioms formed_cost
#print axioms check_cost
#print axioms formed_eq
#print axioms check_eq
#print axioms formed_less
#print axioms check_less
end No.LFRelative
