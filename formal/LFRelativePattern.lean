import LFRelativeCapture
import LFRelativeArithmetic
import LFRelativeObject
import LFRelativeSequence

/- Match the public query before accepting a graph's actual LF goal.
   Computed domains belong to the completed signature. A logical
   slot is never looked up as a global or a local LF parameter. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Forward instantiate)
open Capture (Bank Fits Extends)
open EventText (Join)

def named : Raw → Bool
  | .atom (_+3) => true
  | .num n => decide (n < 2^256)
  | .app f x => named f && named x
  | _ => false

set_option autoImplicit true in
inductive Matches (σ : Signature) (bank : Bank) : Raw → Raw → Raw → Prop where
  | head : σ.globals (i+3) = some a → Matches σ bank (.atom (i+3)) (.atom (i+3)) a
  | literal : n < 2^256 → Matches σ bank (.num n) (.num n) .nat
  | hole : named x → Fits σ bank i a x → Derives σ x a u →
      Matches σ bank (.var i) x a
  | push : Matches σ bank f g ty → Forward σ.env ty (.pi q a body) →
      Matches σ bank x y a →
      Matches σ bank (.app f x) (.app g y) (instantiate [y] 0 body)
  | convert : Matches σ bank m t a → Join σ.env a b → Matches σ bank m t b

variable {σ : Signature} {b c : Bank} {m t a : Raw}

theorem Matches.extend (h : Matches σ b m t a) (more : Extends b c) :
    Matches σ c m t a := by
  induction h with
  | head g => exact .head g
  | literal bound => exact .literal bound
  | hole rigid found typed => exact .hole rigid (found.extend more) typed
  | push _ step _ hf hx => exact .push hf step hx
  | convert _ joined ih => exact .convert ih joined

theorem Matches.typed (h : Matches σ b m t a) : ∃ u, Derives σ t a u := by
  induction h with
  | head g => exact ⟨_,.global g⟩
  | literal => exact ⟨_,.numeral⟩
  | hole _ _ typed => exact ⟨_,typed⟩
  | push _ step _ hf hx =>
    exact ⟨_,.app (.convert hf.choose_spec ⟨_,step,.refl⟩) hx.choose_spec⟩
  | convert _ joined ih => exact ⟨_,.convert ih.choose_spec joined⟩

namespace Pattern

private abbrev Inferred (σ : Signature) (m t : Raw) (b : Bank) (fuel : Nat) :=
  Option {z : Raw × Bank × Nat // z.2.2 ≤ fuel ∧ Extends b z.2.1 ∧ Matches σ z.2.1 m t z.1}

-- A captured operand is checked in full at its actual instantiated
-- domain. A written subapplication must also match its rigid head.
private def field (σ : Signature) (once : σ.fuel = 1)
    (m t a : Raw) (b : Bank) (fuel : Nat)
    (child : Unit → Inferred σ m t b fuel) :
    Option {z : Bank × Nat // z.2 ≤ fuel ∧ Extends b z.1 ∧ Matches σ z.1 m t a} := do
  match m with
  | .var i =>
    if rigid : named t then
      let ⟨(_,n),got⟩ ← (converted σ a t fuel).attach
      let ⟨(c,k),le,more,fits⟩ ← Capture.add σ once b i a t n
      have ⟨typed,lower⟩ := converted_ok got
      return ⟨(c,k),Nat.le_trans le (Nat.le_of_lt lower),more,.hole rigid fits typed⟩
    failure
  | _ =>
    let ⟨(actual,c,n),le,more,matched⟩ ← child ()
    let ⟨k,lower,same⟩ ← Conversion.meet σ once 256 actual a n
    return ⟨(c,k),Nat.le_trans lower le,more,.convert matched same⟩

private def spine (σ : Signature) (once : σ.fuel = 1) :
    (m t : Raw) → (b : Bank) → (fuel : Nat) → Inferred σ m t b fuel
  | .atom (i+3),.atom (j+3),b,fuel => do
    if eq : i = j then
      let ⟨a,read⟩ ← (σ.globals (i+3)).attach
      return ⟨(a,b,fuel),Nat.le_refl _,Extends.refl _,by subst j; exact .head read⟩
    failure
  | .num i,.num j,b,fuel => do
    if ok : i = j ∧ i < 2^256 then
      return ⟨(.nat,b,fuel),Nat.le_refl _,Extends.refl _,by
        rw [← ok.1]; exact .literal ok.2⟩
    failure
  | .app f x,.app g y,b,fuel => do
    let ⟨(ty,c,n),le,first,hf⟩ ← spine σ once f g b fuel
    let ⟨(.pi q a body,k),less,path⟩ ← Meter.head σ once ty n | failure
    let ⟨(d,left),step,more,hx⟩ ← field σ once x y a c k (fun _ => spine σ once x y c k)
    let ⟨(result,r),cost,eq⟩ ← Meter.subst [y] body left
    return ⟨(result,d,r),Nat.le_trans cost (Nat.le_trans step (Nat.le_trans less le)),
      first.trans more,by
        rw [← Option.some.inj eq]
        exact .push (hf.extend more) path hx⟩
  | _,_,_,_ => none

end Pattern

def Query.selected (q : Query) (goal : Raw) :=
  if q.arity = 0 then (if q.arithmetic then goal else q.goal) else goal

def Realizes (σ : Signature) (q : Query) (goal : Raw) :=
  if q.arity = 0 then
    if q.arithmetic then Computed σ q.goal goal ∧ FormedObject σ q.goal
    else goal = q.goal
  else ∃ b : Bank, b.size = q.arity ∧ b.all Option.isSome ∧ Matches σ b q.goal goal .universe

theorem Realizes.ordinary {q : Query} (plain : q.arity = 0) (same : q.arithmetic = false) :
    Realizes σ q t ↔ t = q.goal := by
  simp [Realizes,plain,same]

theorem Realizes.determined {q : Query} {other : Raw} (plain : q.arity = 0)
    (first : Realizes σ q t) (second : Realizes σ q other) : t = other := by
  rw [Realizes,if_pos plain] at first second
  split at first <;> rename_i mode
  · rw [if_pos mode] at second
    exact first.1.unique second.1
  · rw [if_neg mode] at second
    exact first.trans second.symm

#print axioms Realizes.ordinary
#print axioms Realizes.determined

-- The reader compares ordinary ground queries exactly. For arithmetic
-- check formation before accepting the computed operands. The
-- open case starts with a fresh table per answer and pays for the
-- complete pattern and the actual spine before structural descent.
def matchGoal (σ : Signature) (once : σ.fuel = 1)
    (q : Query) (goal : Raw) (fuel : Nat) :
    Option {left : Nat // left ≤ fuel ∧ Realizes σ q (q.selected goal)} := do
  if plain : q.arity = 0 then
    if arithmetic : q.arithmetic then
      if empty : σ.locals = [] then
        let ⟨(.object,n),formed⟩ ← (Object.classify σ once empty q.goal fuel).attach | failure
        let ⟨left,less,checked⟩ ← Arithmetic.verify σ q.goal goal n
        return ⟨left,by
          obtain ⟨typed,le⟩ := Object.ok formed
          exact ⟨Nat.le_trans (Nat.le_of_lt less) le,by
            simpa [Query.selected,Realizes,plain,arithmetic] using And.intro checked typed⟩⟩
      failure
    else
      return ⟨fuel,Nat.le_refl _,by simp [Query.selected,Realizes,plain,arithmetic]⟩
  else
    let ⟨n,a⟩ ← Meter.reserve q.goal fuel
    let ⟨m,x⟩ ← Meter.reserve goal n
    guard (q.arity ≤ 32768 ∧ 2*q.arity ≤ m)
    let empty := Array.replicate q.arity (none : Option (Raw × Raw))
    let ⟨(ty,b,left),step,_,ok⟩ ← Pattern.spine σ once q.goal goal empty (m-2*q.arity)
    let ⟨r,lower,same⟩ ← Conversion.meet σ once 256 ty .universe left
    if covered : b.size = q.arity ∧ b.all Option.isSome then
      return ⟨r,by dsimp only at step; omega,by
        rw [Realizes,if_neg plain,Query.selected,if_neg plain]
        exact ⟨b,covered.1,covered.2,.convert ok same⟩⟩
    failure

theorem matchGoal_ground (once : σ.fuel = 1) {q : Query} (plain : q.arity = 0)
    (ordinary : q.arithmetic = false) (goal : Raw) (fuel : Nat) :
    (matchGoal σ once q goal fuel).map Subtype.val = some fuel := by
  simp [matchGoal,plain,ordinary]

#print axioms Matches.extend
#print axioms Matches.typed
#print axioms matchGoal
#print axioms matchGoal_ground
end No.LFRelative.Sequence
