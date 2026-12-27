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

private def naturalShape : Raw → Bool
  | .num n => decide (n < 2^256)
  | .atom (_+3) => true
  | _ => false

-- Shape only. Scope, natural types and truth have separate checks.
def comparison : Raw → Bool
  | .app (.app .lt x) y | .app (.app .ne x) y => naturalShape x && naturalShape y
  | _ => false

-- The number of links is charged separately from the syntax at the
-- use site. Each link exposes exactly one installed, earlier natural.
inductive NatRead (σ : Signature) : Raw → Nat → Nat → Prop where
  | literal {n} : n < 2^256 → NatRead σ (.num n) n 0
  | name {i t n k} : σ.globals (i+3) = some .nat → σ.env.body (i+3) = some t →
      (∀ j, t = .atom j → j < i+3) → NatRead σ t n k → NatRead σ (.atom (i+3)) n (k+1)

theorem NatRead.forward {σ : Signature} {t : Raw} {n k : Nat} (h : NatRead σ t n k) :
    Eliminators.Forward σ.env t (.num n) := by
  induction h with
  | literal => exact .refl
  | name _ body _ _ ih => exact .trans (.delta body) ih

-- Both positions use the same signature, including inside a lambda.
inductive DecisionAt (σ : Signature) : Raw → Nat → Prop where
  | checked {op x y m n i j} : NatRead σ x m i → NatRead σ y n j →
      EventText.Subject.Replay.Decided (.app (.app op (.num m)) (.num n)) →
      DecisionAt σ (.app (.app op x) y) (i+j)

theorem DecisionAt.typed {σ : Signature} {goal : Raw} {cost : Nat}
    (ok : DecisionAt σ goal cost) : Derives σ .decide goal .skip := by
  cases ok with
  | checked x y truth =>
    exact .convert (.decision truth) ⟨_,.refl,.app (.app .refl x.forward) y.forward⟩

-- Tail recursion keeps long chains out of the call stack.
private def readNat (σ : Signature) (fuel : Nat) (t : Raw) : Option (Nat × Nat) :=
  match t with
  | .num n => if n < 2^256 then some (n,fuel) else none
  | .atom (i+3) => do
    let f+1 := fuel | failure
    guard (σ.globals (i+3) = some .nat)
    let body ← σ.env.body (i+3)
    guard (show Bool from match body with | .atom j => decide (j < i+3) | _ => true)
    readNat σ f body
  | _ => none
termination_by fuel

private theorem readNat_ok {σ : Signature} {fuel n left : Nat} {t : Raw}
    (ok : readNat σ fuel t = some (n,left)) :
    ∃ k, left+k = fuel ∧ NatRead σ t n k := by
  induction fuel,t using readNat.induct with
  | case1 =>
    rw [readNat] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨0,rfl,.literal (by assumption)⟩
  | case2 _ _ h => simp [readNat,h] at ok
  | case3 i f ih =>
    rw [readNat] at ok
    obtain ⟨_,decl,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨body,installed,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,earlier,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨k,cost,h⟩ := ih body more
    refine ⟨k+1,by omega,.name (by simpa [guard] using decl) installed ?_ h⟩
    intro j eq
    subst body
    simpa [guard] using earlier
  | case4 | case5 => rw [readNat] at ok <;> first | contradiction | assumption

#print axioms NatRead.forward
#print axioms DecisionAt.typed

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

-- Pay for the goal at every occurrence, including shared graph leaves.
-- Literal inputs cost no lookup. Alias chains debit the same allowance.
private def decision (σ : Signature) (goal : Raw) (fuel : Nat) :
    Option {n : Nat // ∃ k, n+k < fuel ∧ DecisionAt σ goal k} := do
  let ⟨left,paid⟩ ← Meter.reserve goal fuel
  match goal with
  | .app (.app op x) y =>
    let ⟨(m,r),first⟩ ← (readNat σ left x).attach
    let ⟨(n,s),second⟩ ← (readNat σ r y).attach
    if ok : affirmative (.app (.app op (.num m)) (.num n)) then
      return ⟨s,by
        obtain ⟨i,a,px⟩ := readNat_ok first
        obtain ⟨j,b,py⟩ := readNat_ok second
        exact ⟨i+j,by omega,.checked px py (affirmative_ok.mp ok)⟩⟩
    failure
  | _ => failure

-- A checked argument can leave a redex inside an inferred index.
-- Expose heads under the original binders. Each step pays for its
-- input and substitutions. The final domain check reserves the result.
private def domainReduct (σ : Signature) (once : σ.fuel = 1) :
    Nat → (t : Raw) → (fuel : Nat) →
      Option {z : Raw × Nat // z.2 ≤ fuel ∧ Eliminators.Forward σ.env t z.1}
  | 0,_,_ => none
  | depth+1,t,fuel => do
    let ⟨(a,n),le,path⟩ ← indexHead σ once t fuel
    match shape : a with
    | .app f x =>
      let ⟨(g,m),first,fn⟩ ← domainReduct σ once depth f n
      let ⟨(y,k),rest,arg⟩ ← domainReduct σ once depth x m
      return ⟨(.app g y,k),Nat.le_trans rest (Nat.le_trans first le),by
        subst a; exact .trans path (.app fn arg)⟩
    | .pi q x y =>
      let ⟨(b,m),first,dom⟩ ← domainReduct σ once depth x n
      let ⟨(c,k),rest,cod⟩ ← domainReduct σ once depth y m
      return ⟨(.pi q b c,k),Nat.le_trans rest (Nat.le_trans first le),by
        subst a; exact .trans path (.pi dom cod)⟩
    | .lam b =>
      let ⟨(c,m),less,body⟩ ← domainReduct σ once depth b n
      return ⟨(.lam c,m),Nat.le_trans less le,by subst a; exact .trans path (.lam body)⟩
    | other => return ⟨(other,n),le,path⟩

-- The original pair type was prepaid. Keep a successful strict
-- classification. Only a completed mismatch can use the residual
-- allowance to prove smallness at a reduct.
private def small (σ : Signature) (once : σ.fuel = 1) :
    (t : Raw) → (fuel : Nat) →
      Option {n : Nat // n ≤ fuel ∧ ∃ a, Eliminators.Forward σ.env t a ∧ σ.Small a}
  | .both a b,fuel => do
    let ⟨n,le,left⟩ ← small σ once a fuel
    let ⟨m,lt,right⟩ ← small σ once b n
    return ⟨m,Nat.le_trans lt le,by
      obtain ⟨x,r,l⟩ := left
      obtain ⟨y,s,h⟩ := right
      exact ⟨_,.both r s,.both l h⟩⟩
  | t,fuel => do
    let ⟨(c,n),le,ok⟩ ← Meter.tryDomain σ once t fuel
    match c with
    | some .object => return ⟨n,le,t,.refl,.formed ok⟩
    | some .kind => failure
    | none =>
      let ⟨(a,m),less,path⟩ ← domainReduct σ once 256 t n
      let ⟨(.object,k),bound,valid⟩ ← Meter.domain σ once a m | failure
      return ⟨k,Nat.le_trans bound (Nat.le_trans less le),a,path,.formed valid⟩

-- The same index syntax can have a different type at the next
-- occurrence. Verify the threshold on the original allowance.
#guard Id.run do
  let σ := arrayPrefix #[⟨"a",.universe,[]⟩,⟨"p",.pi .many (.atom 3) .universe,["arrow"]⟩] 2
  let good := {σ with locals := [(.one,.atom 3)]}
  let bad := {σ with locals := [(.one,.nat)]}
  let x := Raw.proj true (.pair (.var 0) (.num 1))
  let t := Raw.app (.atom 4) (.app (.lam (.var 0)) x)
  let some done := small good rfl t 2048 | return false
  let used := 2048 - done.val
  return (small good rfl t used).isSome && (small good rfl t (used-1)).isNone &&
    (small bad rfl t 2048).isNone

mutual
private def synth (σ : Signature) (once : σ.fuel = 1) (t : Raw) (fuel : Nat) :
    Typed σ t fuel :=
  match t with
  | .pair l r => do
    let ⟨((a,u),n),lcost,left⟩ ← synth σ once l fuel
    let ⟨((b,v),m),rcost,right⟩ ← synth σ once r n
    let ⟨k,bound⟩ ← Meter.reserve (.both a b) m
    let ⟨j,lc,la⟩ ← small σ once a k
    let ⟨i,rc,rb⟩ ← small σ once b j
    return ⟨((.both a b,.alt u v),i),by omega,by
      obtain ⟨x,ax,sx⟩ := la
      obtain ⟨y,by',sy⟩ := rb
      exact .convert (.pair (.convert left ⟨x,ax,.refl⟩) (.convert right ⟨y,by',.refl⟩) sx sy)
        ⟨_,.refl,.both ax by'⟩⟩
  | .proj side p => do
    let ⟨((ty,u),left),le,typed⟩ ← synth σ once p fuel
    match shape : ty with
    | .both a b => return ⟨((if side then a else b,u),left),le,by subst ty; exact .project typed⟩
    | _ => failure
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
    let ⟨n,proof⟩ ← decision σ goal fuel
    return ⟨(.skip,n),by
      obtain ⟨_,less,d⟩ := proof
      exact ⟨by dsimp only; omega,d.typed⟩⟩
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
-- including both reads through this exact prefix.
theorem converted_decide (ok : converted σ a .decide fuel = some (u,left)) :
    u = .skip ∧ ∃ k, DecisionAt σ a k ∧ left+k < fuel := by
  obtain ⟨⟨⟨out,m⟩,attempt⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  have less := (attemptAt_ok attempt).2.2.2
  cases out with
  | some flow =>
    have hit := (attemptAt_ok attempt).2.2.1
    simp [Signature.check,Signature.infer] at hit
  | none =>
    obtain ⟨⟨_,le,proof⟩,checked,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
    unfold Conversion.check at checked
    obtain ⟨⟨_,before⟩,_,step⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨⟨_,_,_⟩,read,final⟩ := Option.bind_eq_some_iff.mp step
    rw [Conversion.accept] at read
    obtain ⟨⟨_,k,paid,truth⟩,_,answer⟩ := Option.bind_eq_some_iff.mp read
    cases answer
    cases final
    exact ⟨rfl,k,truth,by omega⟩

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
