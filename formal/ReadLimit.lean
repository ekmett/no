import Std

/- Handle acquisition shared by the source loader, graph reader and
   bounded streams. A short positive chunk is not an end marker. -/
namespace No.BoundedRead
set_option autoImplicit false

-- IO is EStateM IO.Error IO.RealWorld. This is the same loop for a
-- handle and for an instrumented cursor, including error propagation.
variable {ε σ : Type}
abbrev Pull (ε σ : Type) := USize → EStateM ε σ ByteArray

def request (left : Nat) := (min 65536 left).toUSize

def fill (read : Pull ε σ) (left : Nat) (acc : ByteArray) : EStateM ε σ ByteArray := do
  if _done : left = 0 then return acc
  else
    let chunk ← read (request left)
    if _eof : chunk.size = 0 then return acc
    else fill read (left - chunk.size) (acc ++ chunk)
termination_by left
decreasing_by omega

def readUpTo (read : Pull ε σ) (n : Nat) := fill read n ByteArray.empty

-- One byte beyond the accepted range distinguishes an exact fit
-- from a file whose unread suffix must be rejected.
def limited (read : Pull ε σ) (limit : Nat) (overflow : Unit → ε) :
    EStateM ε σ ByteArray := do
  let bytes ← readUpTo read (limit+1)
  if bytes.size > limit then throw (overflow ())
  return bytes

#print axioms limited
end No.BoundedRead
