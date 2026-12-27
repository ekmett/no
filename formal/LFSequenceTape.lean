import ChoicePairing
import ChoiceFrame
import CompareText
import PlanText

/- Only the representation of the final logical table changes.
   Reuse its search and graph projection in the original coordinates. -/
namespace No.LFSequencePlan.Encoding
set_option autoImplicit false
open ChoiceRelation (Tape build framed inRange)
open ChoiceRelation.Pairing (View Codebook pack)

-- The codebook is total on arbitrary digits. Reject malformed input
-- before applying it and check the inverse before emitting a record.
def wrap (ns : List Nat) (c : Codebook) (b : Tape) : Tape where
  plan := b.plan
  decode := c.decode ∘ b.decode
  encode js := do
    guard (inRange ns js)
    let digits := c.encode js
    guard (c.decode digits == js)
    b.encode digits

structure Published (post : List Nat) where
  block : Tape
  text : String
  rendered : text = Compare.render (framed block post)
  decoded : TextRecord.decodePlan text = some (framed block post)

def admit (post : List Nat) (b : Tape) : Option (Published post) := do
  guard (b.plan.slots.length + post.length ≤ 4096)
  let p := framed b post
  let text := Compare.render p
  if decoded : TextRecord.decodePlan text = some p then
    return ⟨b,text,rfl,decoded⟩
  failure

def compact (v : View) (post : List Nat) : Option (Published post) := do
  let c := pack v
  -- Every successful pairing appends an auxiliary row.
  guard (v.sizes.length < c.physical.sizes.length)
  let b ← build c.physical.sizes c.physical.tests
  admit post (wrap v.sizes c b)

-- A cheaper layout can still fail the byte limit. Keep the same table
-- and original publication checks, without running the solver.
def place (v : View) (post : List Nat) : Option (Published post) :=
  compact v post <|> (build v.sizes v.tests).bind (admit post)

#print axioms place
end No.LFSequencePlan.Encoding
