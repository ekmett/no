import FoundationSound
import SubjectFlow

namespace No.OpenLaw
set_option autoImplicit false
open EventText.Subject.Replay (Has)
open Explicit (Raw)
open Eliminators (Signature Telescope Forward products)

structure Equation where
  bs : Telescope
  expanded : Telescope
  carrier : Raw
  lhs : Raw
  rhs : Raw
  witness : Raw

def Equation.locals (l : Equation) (σ : Signature) :=
  {σ with locals := l.expanded.reverse ++ σ.locals}

-- Equality uses reduction in the same installed signature. The written
-- argument of refl can itself reduce, so keep all three directed paths.
def Common (p : Eliminators.Prefix) (lhs rhs witness : Raw) :=
  ∃ z, Forward p lhs z ∧ Forward p rhs z ∧ Forward p witness z

theorem Common.direct {p : Eliminators.Prefix} {lhs rhs witness : Raw}
    (l : Forward p lhs witness) (r : Forward p rhs witness) :
    Common p lhs rhs witness := ⟨_,l,r,.refl⟩

structure Proven (σ : Signature) (k : Foundation.Keys) (l : Equation) : Prop where
  reflType : σ.globals k.refl = some (Foundation.reflTy k)
  erased : ∀ b ∈ l.expanded, b.1 = .zero
  domains : ∀ goal : Raw, Forward σ.env (products l.bs goal) (products l.expanded goal)
  length : l.expanded.length = l.bs.length
  carrier : ∃ u, (l.locals σ).check .universe l.carrier = some u
  left : ∃ u, Has (l.locals σ) l.lhs l.carrier u
  right : ∃ u, Has (l.locals σ) l.rhs l.carrier u
  proof : ∃ u, Has (l.locals σ) l.witness l.carrier u
  common : Common σ.env l.lhs l.rhs l.witness

#print axioms Common.direct
#print axioms Equation.locals
end No.OpenLaw
