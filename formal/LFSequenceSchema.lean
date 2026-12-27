import LFRelativeChain

/- Test a type against the declarations before its source position.
   Previous answers have fixed declared types. No answer needs to be
   selected to check formation in this fragment. -/
namespace No.LFSequencePlan.Schema
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry arrayPrefix inScope)

-- The first three global keys are primitives, outside this grammar.
def prior (rows : Array Entry) (stop i : Nat) : Option Raw :=
  if i < 3 then none else (arrayPrefix rows stop).globals i

-- Consume one domain for each operand. Only a nominal domain can be
-- consumed and its operand must be a global of exactly that type.
def residual (rows : Array Entry) (stop : Nat) : Raw → Option Raw
  | .atom i => prior rows stop i
  | .app f (.atom i) => do
    let .pi _ (.atom k) body ← residual rows stop f | failure
    guard (prior rows stop k = some .universe)
    guard (prior rows stop i = some (.atom k))
    return body
  | _ => none

def object (rows : Array Entry) (stop : Nat) : Raw → Bool
  | .pi _ a b => object rows stop a && object rows stop b
  | t => decide (residual rows stop t = some .universe)

def formed (rows : Array Entry) (stop : Nat) (ty : Raw) : Bool :=
  inScope stop ty && object rows stop ty

#print axioms formed
end No.LFSequencePlan.Schema
