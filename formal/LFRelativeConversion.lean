import LFRelativeJoin
import LFRelativeSound

/- Sequence-only extension after a completed comparison mismatch.
   Retain the original declaration, application operand and quantitative
   flow. Every additional conversion is a join in this exact prefix. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature instantiate)
open Usage (Flow)

-- Recognition and evidence are separate. A false comparison is
-- still a valid domain for a named assumption.
private def literalComparison : Raw → Option Core.Ty
  | .app (.app .lt (.num m)) (.num n) =>
    if m < 2^256 ∧ n < 2^256 then some (.lt m n) else none
  | .app (.app .ne (.num m)) (.num n) =>
    if m < 2^256 ∧ n < 2^256 then some (.ne m n) else none
  | _ => none

def closedComparison (goal : Raw) : Bool := (literalComparison goal).isSome

def affirmative (goal : Raw) : Bool :=
  (literalComparison goal).any fun t => (Core.arithmetic t).1

theorem affirmative_ok {a : Raw} :
    affirmative a ↔ EventText.Subject.Replay.Decided a := by
  constructor
  · intro read
    unfold affirmative literalComparison at read
    split at read
    · rename_i m n
      split at read <;> try contradiction
      rename_i small
      exact .less small.1 small.2 ((Core.arithmetic_iff _).1.mp read)
    · rename_i m n
      split at read <;> try contradiction
      rename_i small
      exact .different small.1 small.2 ((Core.arithmetic_iff _).1.mp read)
    · contradiction
  · intro h
    cases h with
    | less m n ok | different m n ok =>
      simp [affirmative,literalComparison,m,n,(Core.arithmetic_iff _).1.mpr ok]

def decisionTrial (goal : Raw) (fuel : Nat) : Option (Bool × Nat) := do
  let left ← Meter.reserve goal fuel
  return (affirmative goal,left.val)

theorem decisionTrial_ok {a : Raw} {fuel left : Nat} {pass : Bool}
    (hit : decisionTrial a fuel = some (pass,left)) :
    left < fuel ∧ (pass ↔ EventText.Subject.Replay.Decided a) := by
  obtain ⟨⟨_,lt⟩,_,done⟩ := Option.bind_eq_some_iff.mp hit
  cases done
  exact ⟨lt,affirmative_ok⟩

#print axioms affirmative_ok
#print axioms decisionTrial_ok

namespace Conversion

private abbrev Typed (σ : Signature) (t : Raw) (fuel : Nat) :=
  Option {z : (Raw × Flow) × Nat // z.2 ≤ fuel ∧ Derives σ t z.1.1 z.1.2}

private abbrev Checked (σ : Signature) (a t : Raw) (fuel : Nat) :=
  Option {z : Flow × Nat // z.2 ≤ fuel ∧ Derives σ t a z.1}

-- A literal product remains legal only in the original erased slot.
-- Its type is still checked by the kernel's strict formation rule.
private def push {σ : Signature} (once : σ.fuel = 1)
    {f : Raw} (x : Raw) {q : Kernel.Grade} {a b : Raw} {u : Flow}
    (typed : Derives σ f (.pi q a b) u) (fuel : Nat)
    (child : Unit → Checked σ a x fuel) :
    Checked σ (instantiate [x] 0 b) (.app f x) fuel := do
  if special : Signature.asProduct true (.pi q a b) a x then
    let ⟨(.object,n),le,ok⟩ ← Meter.domain σ once x fuel | failure
    return ⟨(.seq u (.erased .skip),n),le,by
      unfold Signature.asProduct at special
      split at special
      · have : q = .zero := by grind
        subst q; exact .productArg typed ok
      · contradiction⟩
  let ⟨(v,n),le,ok⟩ ← child ()
  return ⟨(.seq u (Quantitative.arg q v),n),le,.app typed ok⟩

private def product (σ : Signature) (once : σ.fuel = 1) (ty : Raw) (fuel : Nat) :
    Option {z : Kernel.Grade × Raw × Raw × Nat // z.2.2.2 ≤ fuel ∧
      Eliminators.Forward σ.env ty (.pi z.1 z.2.1 z.2.2.1)} := do
  let ⟨(t,n),le,path⟩ ← Meter.head σ once ty fuel
  match h : t with
  | .pi q a b => return ⟨(q,a,b,n),le,by subst t; exact path⟩
  | _ => failure

-- Recheck the actual domain for every occurrence, including shared
-- leaves and erased arguments. A pair of literals is required before
-- invoking the arithmetic checker. No reduction of the operands.
private def decision (goal : Raw) (fuel : Nat) :
    Option {n : Nat // n < fuel ∧ EventText.Subject.Replay.Decided goal} := do
  let ⟨left,paid⟩ ← Meter.reserve goal fuel
  if h : affirmative goal then return ⟨left,paid,affirmative_ok.mp h⟩
  failure

mutual
private def synth (σ : Signature) (once : σ.fuel = 1) (t : Raw) (fuel : Nat) :
    Typed σ t fuel :=
  match t with
  | .app f x => do
    let ⟨((ty,u),n),a,fn⟩ ← synth σ once f fuel
    let ⟨(q,dom,cod,m),b,path⟩ ← product σ once ty n
    have head : Derives σ f (.pi q dom cod) u := .convert fn ⟨_,path,.refl⟩
    let ⟨(v,k),d,ok⟩ ← push once x head m (fun _ => accept σ once dom x m)
    let ⟨(result,r),e,same⟩ ← Meter.subst [x] cod k
    return ⟨((result,v),r),Nat.le_trans e (Nat.le_trans d (Nat.le_trans b a)),by
      rw [Option.some.inj same] at ok
      exact ok⟩
  | other => do
    let ⟨(p,n),a,read⟩ ← Meter.base σ once other fuel
    let ⟨(ty,m),b,same⟩ ← Meter.subst p.args p.rest n
    return ⟨((ty,p.flow),m),Nat.le_trans b a,by
      have h := inferred read
      rw [Eliminators.Spine.ty,Option.some.inj same] at h
      exact h⟩
termination_by sizeOf t * 2
decreasing_by all_goals simp_wf <;> omega

private def accept (σ : Signature) (once : σ.fuel = 1) (goal t : Raw) (fuel : Nat) :
    Checked σ goal t fuel :=
  match t with
  | .decide => do
    let ⟨n,less,d⟩ ← decision goal fuel
    return ⟨(.skip,n),Nat.le_of_lt less,.decision d⟩
  | .lam body => do
    let ⟨(q,dom,cod,n),a,path⟩ ← product σ once goal fuel
    let ⟨(u,m),b,typed⟩ ← accept {σ with locals := (q,dom)::σ.locals} once cod body n
    return ⟨(Quantitative.scope q u,m),Nat.le_trans b a,.convert (.lam typed) ⟨_,.refl,path⟩⟩
  | other => do
    let ⟨((ty,u),n),a,typed⟩ ← synth σ once other fuel
    let ⟨left,b,joined⟩ ← meet σ once 256 ty goal n
    return ⟨(u,left),Nat.le_trans b a,.convert typed joined⟩
termination_by sizeOf t * 2 + 1
decreasing_by all_goals simp_wf <;> omega
end

-- The original attempt already bounded the input trees. A second
-- traversal needs its own charge from the remaining allowance.
def check (σ : Signature) (once : σ.fuel = 1) (goal t : Raw) (fuel : Nat) :
    Option {z : Flow × Nat // z.2 < fuel ∧ Derives σ t goal z.1} := do
  let ⟨m,spent⟩ ← Meter.reserve t fuel
  let ⟨(u,n),le,ok⟩ ← accept σ once goal t m
  return ⟨(u,n),Nat.lt_of_le_of_lt le spent,ok⟩
end Conversion

def converted (σ : Signature) (a t : Raw) (fuel : Nat) : Option (Flow × Nat) := do
  let ⟨(out,left),attempt⟩ ← (attemptAt σ a t fuel).attach
  match out with
  | some u => return (u,left)
  | none =>
    return (← Conversion.check σ (attemptAt_ok attempt).1 a t left).val

variable {σ : Signature} {a t : Raw} {u : Flow} {fuel left : Nat}

theorem converted_ok (ok : converted σ a t fuel = some (u,left)) :
    Derives σ t a u ∧ left < fuel := by
  obtain ⟨⟨⟨out,m⟩,attempt⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,typed,less⟩ := attemptAt_ok attempt
  cases out with
  | some flow => cases done; exact ⟨derive typed,less⟩
  | none =>
    obtain ⟨⟨_,le,proof⟩,_,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
    exact ⟨proof,Nat.lt_trans le less⟩

-- A successful decision at the root certifies that exact target,
-- independently of any definitions in the preceding signature.
theorem converted_decide (ok : converted σ a .decide fuel = some (u,left)) :
    u = .skip ∧ EventText.Subject.Replay.Decided a ∧ left < fuel := by
  have less := (converted_ok ok).2
  obtain ⟨⟨⟨out,m⟩,attempt⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases out with
  | some flow =>
    have hit := (attemptAt_ok attempt).2.2.1
    simp [Signature.check,Signature.infer] at hit
  | none =>
    obtain ⟨⟨_,le,proof⟩,checked,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
    unfold Conversion.check at checked
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨⟨_,_,_⟩,read,final⟩ := Option.bind_eq_some_iff.mp step
    rw [Conversion.accept] at read
    obtain ⟨⟨_,_,truth⟩,_,answer⟩ := Option.bind_eq_some_iff.mp read
    cases answer
    cases final
    exact ⟨rfl,truth,less⟩

#print axioms converted_decide

theorem converted_exact (ok : checkAt σ a t fuel = some (u,left)) :
    converted σ a t fuel = some (u,left) := by
  unfold converted
  rw [Option.attach_eq_some_iff.mpr
    (show attemptAt σ a t fuel = some (⟨(some u,left),attemptAt_exact.mpr ok⟩ :
      {x // attemptAt σ a t fuel = some x}).val from attemptAt_exact.mpr ok)]
  rfl

theorem converted_exhausted (stop : attemptAt σ a t fuel = none) :
    converted σ a t fuel = none := by simp [converted,stop]

-- A mismatch does not reset the allowance. Successful conversion
-- strictly decreases the remaining budget of that completed attempt.
theorem converted_less {remaining}
    (mismatch : attemptAt σ a t fuel = some (none,remaining))
    (hit : converted σ a t fuel = some (u,left)) : left < remaining := by
  obtain ⟨⟨_,attempt⟩,_,done⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj (attempt.symm.trans mismatch)
  obtain ⟨⟨_,lt,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  exact lt

#print axioms converted_less
#print axioms converted_ok
#print axioms converted_exact
#print axioms converted_exhausted
end No.LFRelative
