import LFSequenceRows

namespace No.LFSequencePlan.Problem
set_option autoImplicit false
open ChoiceRelation
open Explicit (Raw)
variable {s : LFRelative.Sequence.Schedule} (p : Problem s)

-- The base selection and all its existing auxiliaries precede the
-- operand ordinals. Only selected operands enter the concrete term.
def opening (full : List Nat) : Option (List Raw × List Raw) :=
  let js := full.take p.rows.length
  let ds := Port.decode (ports p.rows) js (full.drop p.reduced.sizes.length)
  Template.draw (table p.rows) js (Port.unpack (dimensions p.rows) js ds)

def combine (js : List Nat) (ds : List (List Nat)) :=
  p.reduced.lift js ++ Port.encode (ports p.rows) js (Port.pack (dimensions p.rows) ds)

def index (gs ts : List Raw) : Option (List Nat) := do
  let (js,ds) ← Template.find (table p.rows) gs ts
  let main := p.reduced.lift js
  guard (main.length = p.reduced.sizes.length)
  return main ++ Port.encode (ports p.rows) js (Port.pack (dimensions p.rows) ds)

#print axioms opening
#print axioms index
end No.LFSequencePlan.Problem
