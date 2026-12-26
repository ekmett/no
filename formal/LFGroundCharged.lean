import LFGroundComplete

/- Compare traversal-order charges with those listed by site number.
   The same raw tree encodes to one pick, so this comparison applies
   to every paid derivation of the caller at the selected height. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Explicit (Raw)
open Select (Pick)
variable {rs : List Rule} {level : Heights} {g cut : Nat} {ss : Table} {p : Pick}
    {t : Raw} {xs : List Nat}

theorem charge_eq (good : Good rs level g ss) (ranks : Ranks rs level)
    (coh : Coherent ss p) (build : Build ss p 0 t)
    (paid : Paid rs cut g (height ss) t xs) : xs.Perm (used cut ss p) := by
  obtain ⟨q,valid,other,hit⟩ := realize_paid good ranks paid
  cases Option.some.inj ((build.encode good coh).symm.trans (other.encode good valid))
  exact hit

theorem charged (good : Good rs level g ss) (ranks : Ranks rs level)
    (coh : Coherent ss p) (build : Build ss p 0 t) (cut : Nat) :
    ∃ xs, Paid rs cut g (height ss) t xs ∧ xs.Perm (used cut ss p) := by
  obtain ⟨_,other,der⟩ := realized good coh
  cases Option.some.inj ((build.decode good).symm.trans (other.decode good))
  obtain ⟨xs,paid⟩ := paid_of_derives cut der
  exact ⟨xs,paid,charge_eq good ranks coh build paid⟩

#print axioms charge_eq
#print axioms charged
end No.LFRelative.Ground.Open
