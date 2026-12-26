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

structure Proven (σ : Signature) (k : Foundation.Keys) (l : Equation) : Prop where
  reflType : σ.globals k.refl = some (Foundation.reflTy k)
  erased : ∀ b ∈ l.expanded, b.1 = .zero
  domains : ∀ goal : Raw, Forward σ.env (products l.bs goal) (products l.expanded goal)
  length : l.expanded.length = l.bs.length
  carrier : ∃ u, (l.locals σ).check .universe l.carrier = some u
  left : ∃ u, Has (l.locals σ) l.lhs l.carrier u
  right : ∃ u, Has (l.locals σ) l.rhs l.carrier u
  proof : ∃ u, Has (l.locals σ) l.witness l.carrier u
  toLeft : Forward σ.env l.lhs l.witness
  toRight : Forward σ.env l.rhs l.witness

#print axioms Equation.locals
end No.OpenLaw
