import LFRelativeSignature

/- Executable tests for a proposed set of empty families, indexed by
   zero-based user declaration slots. -/
namespace No.LFRelative.Absence
set_option autoImplicit false
open Explicit (Raw)

-- A user head cannot be replaced by a substitution or unfolded by
-- the primitive signature. An application headed by void has no
-- user head, even when followed by further arguments.
def family : Raw → Option Nat
  | .atom (i+3) => some i
  | .app f _ => family f
  | _ => none

-- Only domains which remain forbidden under arbitrary substitution
-- can be used to exclude an application.
def unavailable (mark : Nat → Bool) (a : Raw) :=
  decide (a = voidTy ∨ a = voidBody) || (family a).any mark

def safeType (mark : Nat → Bool) : Raw → Bool
  | .universe | .nat | .atom 0 => true
  | .pi _ a b => unavailable mark a || safeType mark b
  | a => (family a).any (fun i => !mark i)

-- A variable may be a forbidden target in a safe telescope.
-- It cannot by itself certify an unavailable domain.
def forbidden (mark : Nat → Bool) : Raw → Bool
  | .var _ | .atom 1 => true
  | .pi _ a b => safeType mark a && forbidden mark b
  | t => (family t).any mark

#print axioms safeType
#print axioms forbidden
end No.LFRelative.Absence
