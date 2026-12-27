import FoundationSound
import RawBounds

namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams)
open Eliminators (Prefix Forward instantiate apps)

variable {p : Prefix} {n key : Nat} {body : Raw}

-- Substitute precisely the original sequence of arguments. The
-- application order and the de Bruijn environment have opposite orders.
theorem call_applied {args : List Raw} (defined : p.body key = some (closeLams n body))
    (length : args.length = n) :
    Forward p (apps (.atom key) args) (instantiate args.reverse 0 body) := by
  apply Foundation.applyDefinition
  rw [defined,Option.some.injEq,length]
  clear defined length
  induction n with
  | zero => rfl
  | succ m ih => exact congrArg Raw.lam ih

#print axioms call_applied
end No.OpenLaw
