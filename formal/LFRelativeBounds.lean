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

-- Distinguish a completed negative judgement from a resource failure.
-- Both positive and negative answers retain exactly the remaining fuel.
private abbrev Trial {α : Type} (fuel : Nat) (expected : Option α) :=
  Option {z : Option α × Nat // z.2 ≤ fuel ∧ expected = z.1}

private def product : Raw → Option (Kernel.Grade × Raw × Raw)
  | .pi q a b => some (q,a,b)
  | _ => none

private theorem push (head : Spine) (x : Raw) (test : Raw → Option Flow) :
    Signature.push head x test = do
      let (q,a,b) ← product head.rest
      let u ← test (Eliminators.instantiate head.args 0 a)
      return (⟨b,x::head.args,.seq head.flow (Quantitative.arg q u)⟩ : Spine) := by
  unfold Signature.push
  cases head.rest <;> rfl

private theorem lambda (s : Signature) (goal body : Raw) :
    s.check goal (.lam body) = do
      let (q,a,b) ← product (Eliminators.aliases s.env s.fuel goal)
      let u ← Signature.check {s with locals := (q,a)::s.locals} b body
      return Quantitative.scope q u := by
  rw [Signature.check]
  cases Eliminators.aliases s.env s.fuel goal <;> rfl

private def fits (globals : Nat → Option Raw) (locals : Telescope) (goal : Raw)
    (t : Spine) (fuel : Nat) : Trial fuel ((context globals locals).fit goal t) := do
  let ⟨(ty,n),a,typed⟩ ← subst t.args t.rest fuel
  let ⟨(left,m),b,fromTy⟩ ← normalize ty n
  let ⟨(right,l),c,fromGoal⟩ ← normalize goal m
  let answer := if left = right then some t.flow else none
  return ⟨(answer,l),Nat.le_trans c (Nat.le_trans b a),by
    simp only [Signature.fit,Signature.agrees,Spine.ty,context,Option.some.inj typed,
      Option.some.inj fromTy,Option.some.inj fromGoal]
    rfl⟩

private def neutral : Raw → Bool
  | .lam _ => false
  | _ => true

mutual
private def infer (g : Nat → Option Raw) (ls : Telescope) (t : Raw) (fuel : Nat) :
    Trial fuel ((context g ls).infer t) :=
  match t with
  | .var j => do
    -- Allow one pass each for the length, declaration lookup, grade
    -- map and lookup, take and linear-prefix count.
    let overhead := 6*ls.length
    if overhead ≤ fuel then
      match hit : ls[j]? with
      | none =>
        return ⟨(none,fuel-overhead),Nat.sub_le ..,by simp [Signature.infer,context,hit]⟩
      | some (_,a) =>
        let ⟨n,room⟩ ← reserve a (fuel-overhead)
        return ⟨(some ⟨Eliminators.lift (j+1) 0 a,[],Quantitative.lookup (ls.map Prod.fst) j⟩,n),
          Nat.le_trans (Nat.le_of_lt room) (Nat.sub_le ..),by simp [Signature.infer,context,hit]⟩
    failure
  | .app f x => do
    let ⟨(fn,n),a,hit⟩ ← infer g ls f fuel
    match fn with
    | none => return ⟨(none,n),a,by simp [Signature.infer,hit]⟩
    | some head =>
      match rest : product head.rest with
      | none => return ⟨(none,n),a,by simp [Signature.infer,hit,push,rest]⟩
      | some (q,dom,body) =>
        let ⟨(input,m),b,insert⟩ ← subst head.args dom n
        let ⟨(arg,l),c,ok⟩ ← checking g ls input x m
        let result := arg.map fun u => Spine.mk body (x::head.args) (.seq head.flow (Quantitative.arg q u))
        return ⟨(result,l),Nat.le_trans c (Nat.le_trans b a),by
          simp only [Signature.infer,hit,Option.bind_eq_bind,Option.bind_some,push,rest,
            Option.some.inj insert,ok]
          cases arg <;> rfl⟩
  | other => some ⟨((context g ls).infer other,fuel),Nat.le_refl _,rfl⟩
termination_by sizeOf t * 2
decreasing_by all_goals simp_wf <;> omega

private def checking (g : Nat → Option Raw) (ls : Telescope) (goal t : Raw) (fuel : Nat) :
    Trial fuel ((context g ls).check goal t) :=
  match t with
  | .lam body => do
    let ⟨(prod,n),a,typed⟩ ← normalize goal fuel
    match hit : product prod with
    | none => return ⟨(none,n),a,by simp [lambda,context,Option.some.inj typed,hit]⟩
    | some (q,dom,cod) =>
      let ⟨(u,m),b,ok⟩ ← checking g ((q,dom)::ls) cod body n
      return ⟨(u.map (Quantitative.scope q),m),Nat.le_trans b a,by
        simp only [lambda,context,Option.some.inj typed,hit,Option.bind_eq_bind,Option.bind_some]
        rw [show (⟨primitive,g,(q,dom)::ls,1⟩ : Signature) = context g ((q,dom)::ls) from rfl,ok]
        cases u <;> rfl⟩
  | other => do
    if plain : neutral other then
      have ne : ∀ body, other = .lam body → False := by rintro _ rfl; contradiction
      let ⟨(fn,n),a,hit⟩ ← infer g ls other fuel
      match fn with
      | none => return ⟨(none,n),a,by simp [Signature.check.eq_2 _ _ _ ne,hit]⟩
      | some head =>
        let ⟨(u,m),b,ok⟩ ← fits g ls goal head n
        return ⟨(u,m),Nat.le_trans b a,by
          rw [Signature.check.eq_2 _ _ _ ne,hit,Option.bind_some]; exact ok⟩
    else failure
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
    let ⟨(some _,n),le,ok⟩ ← checking g ls .universe t fuel | failure
    return ⟨(.object,n),le,Signature.formed_of_check ok⟩

end Meter

def formed (rows : Array Entry) (stop : Nat) (ty : Raw) (fuel : Nat) :
    Option (Kernel.Class × Nat) := do
  let left ← reserve ty fuel
  return (← Meter.formation (arrayPrefix rows stop).globals [] ty left.val).val

-- An open operand is checked in the caller's mixed telescope, with
-- the same preflight as a complete submitted term.
def tryCheckOpen (rows : Array Entry) (locals : Telescope) (goal term : Raw) (fuel : Nat) :
    Option (Option Flow × Nat) := do
  let initial ← reserve term fuel
  let left ← reserve goal initial.val
  return (← Meter.checking (arrayPrefix rows rows.size).globals locals goal term left.val).val

def checkOpen (rows : Array Entry) (locals : Telescope) (goal term : Raw) (fuel : Nat) :
    Option (Flow × Nat) := do
  let (some u,left) ← tryCheckOpen rows locals goal term fuel | failure
  return (u,left)

def check (rows : Array Entry) (goal term : Raw) (fuel : Nat) :=
  checkOpen rows [] goal term fuel

variable {rows : Array Entry} {stop fuel left : Nat} {ty goal term : Raw}
    {c : Kernel.Class} {u : Flow}

private theorem formed_ok (ok : formed rows stop ty fuel = some (c,left)) :
    (arrayPrefix rows stop).formed ty = some c ∧ left < fuel := by
  obtain ⟨⟨n,paid⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,le,eq⟩,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  exact ⟨eq,Nat.lt_of_le_of_lt le paid⟩

-- Even a mismatch is a completed kernel answer. Never continue
-- catalog construction after resource exhaustion.
theorem tryCheckOpen_ok {locals : Telescope} {out : Option Flow}
    (ok : tryCheckOpen rows locals goal term fuel = some (out,left)) :
    ({arrayPrefix rows rows.size with locals} : Signature).check goal term = out ∧
      left < fuel := by
  obtain ⟨⟨n,paid⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨m,spent⟩,_,rest⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,le,eq⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact ⟨eq,Nat.lt_of_le_of_lt le (Nat.lt_trans spent paid)⟩

theorem checkOpen_iff {locals : Telescope} :
    checkOpen rows locals goal term fuel = some (u,left) ↔
      tryCheckOpen rows locals goal term fuel = some (some u,left) := by
  unfold checkOpen
  cases tryCheckOpen rows locals goal term fuel with
  | none => simp
  | some p => obtain ⟨x,n⟩ := p; cases x <;> simp

#print axioms tryCheckOpen_ok
#print axioms checkOpen_iff

theorem checkOpen_eq {locals : Telescope} (ok : checkOpen rows locals goal term fuel = some (u,left)) :
    ({arrayPrefix rows rows.size with locals} : Signature).check goal term = some u :=
  (tryCheckOpen_ok (checkOpen_iff.mp ok)).1

theorem checkOpen_less {locals : Telescope} (ok : checkOpen rows locals goal term fuel = some (u,left)) :
    left < fuel := (tryCheckOpen_ok (checkOpen_iff.mp ok)).2

#print axioms checkOpen_eq
#print axioms checkOpen_less

theorem formed_eq (ok : formed rows stop ty fuel = some (c,left)) :
    (arrayPrefix rows stop).formed ty = some c := (formed_ok ok).1

theorem check_eq (ok : check rows goal term fuel = some (u,left)) :
    (arrayPrefix rows rows.size).check goal term = some u := (tryCheckOpen_ok ((checkOpen_iff (locals:=[])).mp ok)).1

theorem formed_less (ok : formed rows stop ty fuel = some (c,left)) :
    left < fuel := (formed_ok ok).2

theorem check_less (ok : check rows goal term fuel = some (u,left)) :
    left < fuel := (tryCheckOpen_ok ((checkOpen_iff (locals:=[])).mp ok)).2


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
  have ok := (checkOpen_iff (locals:=[])).mp ok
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
