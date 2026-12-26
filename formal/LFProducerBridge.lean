import LFProducerRecovery
import LFGroundLink
import SourceGraph

/- Ground search supplies one proposed caller. The selected application
   program still owns the projection, assignment and evidence. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open LFRelative

variable {source path : String}

-- A supplied record needs only the source grammar. It does not need
-- a second plan, an assignment from search or a graph.
def eligible (_old : Applications.Target source path) (p : Preflight source path) : Bool :=
  (Ground.extract p.s).isSome || (Ground.Open.extract p.s).isSome

def candidate (p : Preflight source path) : Option Raw := do
  let t ← p.construct
  let ws ← t.solve.toOption
  t.read ws

def project (old : Applications.Target source path) (p : Preflight source path)
    (caller : Raw) : Option (List Nat) := do
  let n ← names old p
  let term ← n.forward caller
  let graph ← EventText.sourceGraph old.header term
  let o ← old.program.openGraph graph
  guard (recoverReady n (Record.values o.xs) = some caller)
  return o.words

-- A failed proposal says nothing about other callers in the public plan.
def solve (old : Applications.Target source path) (p : Preflight source path) :
    Option (List Nat) :=
  (candidate p).bind (project old p)

#print axioms eligible
#print axioms project
#print axioms solve
end No.LFProducer
