import GoldPaddedNativeStop

/- Cost of a padded native-weight or FRI refusal after selection and
   a successful outside draw. The outside scan is charged separately. -/

namespace No.GoldPaddedNativeCost
open GoldPaddedScope
open NativeWorld (Tape hashes pool)
open LinkedComplete (Field)
open NativeProjection (Selection)
open SingleRelease (Source)
open GoldPaddedTape (Prior)

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
  (f : (s : Selection) → List (Field s))

def Native (x : Tape) : Prop :=
  ∃ s, ∃ u : Field s, selected src words prior s x ∧ point src words prior f s x = some u ∧
    (GoldPaddedWriter.fold (ctx src prior x) P (first src words prior x)
      (late src words prior f s x) u ((late src words prior f s x).table.claim u)).ok = false

open Encoding (Bytes)
open GoldPaddedNativeInputs
open GoldPaddedNativeStop (stages)
open NativeRaw (Agree Support)
open Distance (count)

private def Path (k : Stage) (x : Tape) (s : Selection) (m : Bytes) :=
  ∃ p b t u, Fixed src words prior f x s p b t u ∧ request src words prior f k x s p b t u = some m

private theorem unique (k : Stage) {x a s m n}
    (left : Path src words prior f k x a m) (right : Path src words prior f k x s n) :
    a = s ∧ m = n := by
  obtain ⟨p,b,t,u,first,e⟩ := left
  obtain ⟨p',b',t',u',second,e'⟩ := right
  have sel := first.sel
  have sel' := second.sel
  unfold selected at sel sel'
  obtain rfl := Option.some.inj (sel.symm.trans sel')
  obtain rfl := first.pin.symm.trans second.pin
  obtain rfl := Option.some.inj (first.base.symm.trans second.base)
  obtain rfl := Option.some.inj (first.chosen.symm.trans second.chosen)
  obtain rfl := Option.some.inj (first.bound.symm.trans second.bound)
  exact ⟨rfl,Option.some.inj (e.symm.trans e')⟩

private theorem independent (k : Stage) {x s m} (hit : Path src words prior f k x s m) :
    m.length ≤ 8192 ∧
      ∀ y, Agree (hashes x) (hashes y) .blake m 0 → Path src words prior f k y s m := by
  obtain ⟨p,b,t,u,fixed,read⟩ := hit
  obtain ⟨role,long,short,keep⟩ := issued src words prior f fixed read
  exact ⟨short,fun y same => ⟨p,b,t,u,transfer src words prior f fixed role long same,keep y same⟩⟩

private def Failed (k : Stage) (x : Tape) :=
  ∃ s m, Path src words prior f k x s m ∧ ∃ e, NativeFri.challenge (hashes x) 256 s.field m = .error e

theorem bound {support : Support} {horizon : Nat} (space : GoldLocal.Space support horizon)
    (src : Source P) (fuel : src.fuel = 256) (words : List Nat) (prior : Prior)
    (f : (s : Selection) → List (Field s)) :
    2^256 * count (pool support horizon) (Native src words prior f) ≤
      41 * (pool support horizon).length := by
  let xs := pool support horizon
  have one (k : Stage) : 2^256 * count xs (Failed src words prior f k) ≤ xs.length :=
    GoldLocal.field space (Path src words prior f k) (unique src words prior f k)
      (fun h => (independent src words prior f k h).2 _) (fun h => (independent src words prior f k h).1)
  have all := GoldNativeCost.union xs _ one stages
  rw [show stages.length = 41 by decide] at all
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) all
  rintro x _ ⟨s,u,sel,draw,stop⟩
  obtain ⟨k,mem,m,p,b,t,fixed,read,err⟩ :=
    GoldPaddedNativeStop.stop src words prior f fuel x s u sel draw stop
  exact ⟨k,mem,s,m,⟨p,b,t,u,fixed,read⟩,err⟩

#print axioms bound
end No.GoldPaddedNativeCost
