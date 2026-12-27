import LFSequenceSchema
import LFRelativePattern

/- Test a concrete query instance before any binding choices are
   known. Strict formation and matching share the caller's allowance.
   Failure, including an exhausted conversion, makes no absence claim. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry arrayPrefix)
open LFRelative.Sequence (Query matchGoal)
open Explicit (Raw)

def fitsQuery (ds : Array Entry) (q : Query) (actual : Raw) (fuel : Nat) : Bool :=
  if q.arity = 0 then false
  else match Schema.classify ds ds.size actual fuel with
    | some (.object,left) => (matchGoal (arrayPrefix ds ds.size) rfl q actual left).isSome
    | _ => false

#print axioms fitsQuery
end No.LFSequencePlan
