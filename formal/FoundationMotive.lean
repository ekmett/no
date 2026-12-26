import FoundationTyping

/- A nullary constructor fixed by a closed function supplies a branch
   of the dependent eliminator. The branch is checked in the caller's
   signature and leaves every surrounding usage bit unchanged. -/
namespace No.Foundation
set_option autoImplicit false
open EventText.Subject.Replay (Has)
open Explicit (Raw)
open Eliminators (Signature Forward Scoped)
open Usage (run)

variable {σ : Signature} {keys : Keys} {a m k : Nat} {f : Raw}

-- Unfold the declared motive at this constructor. Closedness makes
-- substitution affect only the two occurrences of its argument.
theorem motive_at_fixed
    (defined : σ.env.body m = some (.lam (equal keys (.atom a) (.app f (.var 0)) (.var 0))))
    (closed : Scoped 0 f) (step : Forward σ.env (.app f (.atom k)) (.atom k)) :
    Forward σ.env (.app (.atom m) (.atom k)) (equal keys (.atom a) (.atom k) (.atom k)) := by
  apply Forward.trans (.app (.delta defined) .refl)
  apply Forward.trans .beta
  simpa [equal,Eliminators.apps,Eliminators.instantiate,Eliminators.read,
    closed.instantiate_fixed] using
      (Forward.app (Forward.app (Forward.refl (a := Raw.app (.atom keys.eq) (.atom a))) step)
        (Forward.refl (a := Raw.atom k)))

-- Reflexivity checks at eq A k k. For the expanded identity, expose
-- the same equality's transport type before joining the two types.
theorem Intro.motive_branch (i : Intro)
    (fuel : σ.fuel = 0) (carrier : σ.globals a = some .universe)
    (ctor : σ.globals k = some (.atom a)) (declared : σ.globals keys.refl = some (reflTy keys))
    (installed : Installed keys σ.env)
    (defined : σ.env.body m = some (.lam (equal keys (.atom a) (.app f (.var 0)) (.var 0))))
    (closed : Scoped 0 f) (step : Forward σ.env (.app f (.atom k)) (.atom k)) :
    Has σ (i.proof keys (.atom a) (.atom k)) (.app (.atom m) (.atom k)) i.proofFlow ∧
      ∀ rest, run i.proofFlow rest = some rest := by
  have proof := i.checked_proof (s := σ) (k := keys) (fun _ => ⟨carrier,ctor,declared⟩)
  rw [← fuel] at proof
  constructor
  · apply Has.convert (Has.spine proof)
    refine ⟨_,.refl,?_⟩
    have fixed := motive_at_fixed defined closed step
    unfold Intro.proofTy
    split
    · exact .trans fixed (expose_eq installed a k k)
    exact fixed
  · intro rest
    unfold Intro.proofFlow
    split <;> rfl

#print axioms motive_at_fixed
#print axioms Intro.motive_branch
end No.Foundation
