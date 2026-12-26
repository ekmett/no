import LFProducerRecovery
import SourceGraph

/- Recover ordinary Core syntax in the original event header. The
   compiler, graph reader and assignment all refer to that same plan. -/
namespace No.LFProducer.CoreCaller
set_option autoImplicit false
open Explicit (Raw)
open Applications (Target Program)
variable {source path : String}

-- Inspect the source forms before erasing binder information. Both
-- named products and anonymous arrows are visible. A hidden, indexed
-- or polymorphic declaration requires its own reader, even if unused.
private def visible : EventText.Form → Bool
  | .atom _ => true
  | .arr _ .one a b | .arr _ .many a b | .both a b => visible a && visible b
  | _ => false

def visibleHeader (h : EventText.Header) : Bool :=
  h.families.isEmpty && h.data.isEmpty && visible h.target && h.objects.all (visible ∘ Prod.snd)

def decoder {h : EventText.Header} : Program source h → Option (Values → Core.Evidence)
  | .core _ _ c => if visibleHeader h then some c.evidence else none
  | .mixed _ => none

def supported (old : Target source path) : Bool := (decoder old.program).isSome

-- Walk both additive arms under one budget. Reopen the result through
-- the source graph without inferring any evidence annotations here.
def reopen (old : Target source path) (e : Core.Evidence) :
    Option (Raw × List Nat × List Nat) := do
  let (t,_) ← Recovery.walk Recovery.additive 256 32768 0 e
  let g ← EventText.sourceGraph old.header t
  let o ← old.program.openGraph g
  return (t,o.words,o.xs)

-- The graph alone does not fix every annotation in a proposal.
def project (old : Target source path) (e : Core.Evidence) : Option (List Nat) := do
  let decode ← decoder old.program
  let (_,ws,xs) ← reopen old e
  guard (decode (Record.values xs) = e)
  return ws

-- Equal words give the same prepared cells and hence the same
-- annotations. No second projection of the graph is needed.
def recover (old : Target source path) (words : List Nat) : Option Raw := do
  let decode ← decoder old.program
  let cells ← Record.checkedValues old.program.tape words
  let (t,ws,_) ← reopen old (decode fun i => cells[i]?.getD 0)
  guard (ws = words)
  return t

#print axioms supported
#print axioms project
#print axioms recover
end No.LFProducer.CoreCaller
