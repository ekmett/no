import ProjectionMeet
import ScalarBounds

/- When neither operand is fixed, interval division gives a necessary
   condition for one input. The other input can be the same wire. Only
   the original multiplication tests exact divisibility. -/
namespace No.Separator
open AffineView Record

namespace VariableScale

def bounds (s : Interval) : Domain := ⟨some s.lo,some s.hi,[]⟩

private theorem bounds_ok {i : Interval} {x : Nat} (hit : i.has x) :
    (bounds i).allows x := by
  simpa [bounds,Domain.allows,Interval.has] using hit

-- Keep both finite endpoints or leave the old cover alone. A negative
-- upper bound has empty intersection with every natural interval.
def restrict (old : Interval) (d : Domain) : Option Interval := do
  let lo ← d.low
  let hi ← d.high
  let r := if hi < 0 then (⟨1,0⟩ : Interval)
    else ProjectionMeet.clip old ⟨lo.toNat,hi.toNat⟩
  guard (r.lo ≠ old.lo ∨ r.hi ≠ old.hi)
  return r

theorem absent (old : Interval) (d : Domain) (missing : d.low = none ∨ d.high = none) :
    restrict old d = none := by
  rcases missing with h | h
  · simp [restrict,h]
  · cases lo : d.low <;> simp [restrict,h,lo]

theorem restrict_ok {old : Interval} {d : Domain} {x : Nat}
    (inside : old.has x) (allowed : d.allows x) {r} (hit : restrict old d = some r) :
    r.has x := by
  cases lo : d.low with
  | none => simp [restrict,lo] at hit
  | some a =>
    cases hi : d.high with
    | none => simp [restrict,lo,hi] at hit
    | some b =>
      have l := allowed.1 a lo
      have h := allowed.2.1 b hi
      have nonneg : ¬ b < 0 := by omega
      simp [restrict,lo,hi,nonneg,guard,Option.bind_eq_some_iff] at hit
      obtain ⟨_,rfl⟩ := hit
      exact (ProjectionMeet.clip_iff ..).mpr ⟨inside,by unfold Interval.has; dsimp; omega⟩

-- Schedulers can decline an unprofitable direction. Keeping both
-- choices sound avoids a premise about how a direction was selected.
def propose (tryIt : Bool) (input scale out : Interval) : Option Interval :=
  if !tryIt || scale.hi == 0 || (scale.lo == 0 && out.lo == 0) then none else
  restrict input (ScalarBounds.inverse .mul false (bounds out) (bounds input) (bounds scale)).1

theorem zero (tryIt : Bool) (input scale out : Interval)
    (cofactor : scale.has 0) (target : out.has 0) :
    propose tryIt input scale out = none := by
  simp [propose, Nat.eq_zero_of_le_zero cofactor.1, Nat.eq_zero_of_le_zero target.1]

theorem propose_ok {input scale out : Interval} {x y : Nat} {tryIt r}
    (left : input.has x) (right : scale.has y) (result : out.has (x*y))
    (hit : propose tryIt input scale out = some r) : r.has x := by
  unfold propose at hit
  split at hit
  · contradiction
  have ok : (bounds out).allows (SignedText.Op.eval .mul x y) := by
    simpa [SignedText.Op.eval] using bounds_ok result
  have inv := ScalarBounds.inverse_ok .mul false (bounds_ok left) (bounds_ok right)
    (by simp) ok
  exact restrict_ok left inv.1 hit

-- The quotient can suggest a singleton even when the equation
-- has no solution. Neither possible multiplier gives seven.
#guard (propose true ⟨0,2^320⟩ ⟨2,3⟩ ⟨7,7⟩).map (fun i => (i.lo,i.hi)) == some (3,3)
example : ¬ ∃ y : Nat, 2 ≤ y ∧ y ≤ 3 ∧ 3*y = 7 := by omega

-- The meet already reduces the mask to survivors, so a fresh interval
-- needs no residue restriction of its own.
def interval (r : Interval) : Summary := ⟨r,[r],fun _ => True⟩

instance (r : Interval) : DecidablePred (interval r).residues := fun _ => isTrue trivial

def apply (input : Summary) [DecidablePred input.residues] (m : Nat)
    (proposal : Option Interval) : Summary :=
  match proposal with
  | none => input
  | some r => input.meet (interval r) m

theorem apply_iff {input : Summary} [DecidablePred input.residues] {m : Nat}
    (pos : 0 < m) (order : ProjectionMeet.Ordered input.spans)
    (proposal : Option Interval) (x : Nat) :
    (apply input m proposal).has m x ↔
      input.has m x ∧ ∀ r, proposal = some r → r.has x := by
  cases proposal with
  | none => simp [apply]
  | some r =>
    have single : ProjectionMeet.Ordered (interval r).spans := by
      simp [ProjectionMeet.Ordered,interval]
    rw [apply,Summary.meet_iff pos order single]
    simp [Summary.has,covered,interval]

theorem apply_ordered {input : Summary} [DecidablePred input.residues]
    (order : ProjectionMeet.Ordered input.spans) (m : Nat) (proposal : Option Interval) :
    ProjectionMeet.Ordered (apply input m proposal).spans := by
  cases proposal with
  | none => exact order
  | some r =>
    exact Summary.meet_ordered order (show ProjectionMeet.Ordered (interval r).spans from
      by simp [ProjectionMeet.Ordered,interval])

instance (input : Summary) [DecidablePred input.residues] (m : Nat)
    (proposal : Option Interval) : DecidablePred (apply input m proposal).residues := by
  cases proposal <;> unfold apply <;> infer_instance

end VariableScale

open VariableScale

-- All proposals use the same snapshots. A preceding write can already
-- have narrowed this slot when an operand and the result are aliases.
theorem Conditional.variableScale {p gs hs ts xs ys zs i j z gate m}
    {input scale out : Summary}
    (ordered : gate = .mul i j z ∨ gate = .mul j i z)
    (left : Conditional p gs xs i (input.has m))
    (right : Conditional p hs ys j (scale.has m))
    (result : Conditional p ts zs z (out.has m)) (tryIt : Bool) :
    Conditional p (gate :: (gs ++ hs ++ ts)) (xs ++ ys ++ zs) i
      (fun x => ∀ r, propose tryIt input.hull scale.hull out.hull = some r → r.has x) := by
  intro v fits ok pinned
  have x := left v fits (fun g h => ok g (by simp [h])) (fun c h => pinned c (by simp [h]))
  have y := right v fits (fun g h => ok g (by simp [h])) (fun c h => pinned c (by simp [h]))
  have t := result v fits (fun g h => ok g (by simp [h])) (fun c h => pinned c (by simp [h]))
  have product : v i * v j = v z := by
    have accepted := ok gate List.mem_cons_self
    rcases ordered with eq | eq <;> rw [eq] at accepted
    · exact accepted
    · rw [Nat.mul_comm]; exact accepted
  exact fun _ hit => propose_ok x.1 y.1 (product.symm ▸ t.1) hit

theorem Conditional.applyScale {p gs hs xs ys i m proposal}
    {current : Summary} [DecidablePred current.residues]
    (pos : 0 < m) (order : ProjectionMeet.Ordered current.spans)
    (now : Conditional p gs xs i (current.has m))
    (bound : Conditional p hs ys i (fun x => ∀ r : Interval,
      proposal = some r → r.has x)) :
    Conditional p (gs ++ hs) (xs ++ ys) i
      ((VariableScale.apply current m proposal).has m) :=
  (now.meet bound).weaken fun x => (VariableScale.apply_iff pos order proposal x).mpr

#print axioms VariableScale.absent
#print axioms VariableScale.zero
#print axioms VariableScale.propose_ok
#print axioms VariableScale.apply_iff
#print axioms VariableScale.apply_ordered
#print axioms Conditional.variableScale
#print axioms Conditional.applyScale
end No.Separator
