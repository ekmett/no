import LFProducerRecovery
import LFGroundLink
import SourceGraph
import RoutingProposal

/- Keep any successful ground proposal. Otherwise the selected Core
   rule can propose a caller for the same projector and assignment. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open LFRelative

variable {source path : String}

-- A supplied record needs only the source grammar. It does not need
-- a second plan, an assignment from search or a graph.
def eligible (old : Applications.Target source path) (p : Preflight source path) : Bool :=
  (Ground.extract p.s).isSome || (Ground.Open.extract p.s).isSome ||
    match old.program with
    | .core _ _ c => c.route.isSome
    | .mixed _ => false

namespace Direct
open Ground

-- Match the first arm of the ground forest, without building the rest.
-- A child's allowance is the height left by its parent, which can
-- exceed the child's own least height. Inspect only the needed prefix.
def choose (level : Heights) (height : Nat) : List Rule → Nat → Option (Rule × Nat)
  | [],_ => none
  | r::rs,fuel => do
    let cost := r.args.length+1
    guard (cost ≤ fuel)
    if viable level height r then return (r,fuel-cost)
    else choose level height rs (fuel-cost)

structure Budget where
  work : Nat
  nodes : Nat

-- All siblings share a budget. In a left-associated application
-- the next argument has one less enclosing application.
def arguments (build : Nat → Nat → Budget → Option (Raw × Budget)) :
    List Nat → Nat → Budget → Raw → Option (Raw × Budget)
  | [],_,left,f => some (f,left)
  | k::ks,room,left,f => do
    let (t,left) ← build k room left
    arguments build ks (room+1) left (.app f t)

def tree (idx : Forest.Index) (level : Heights) :
    Nat → Nat → Nat → Budget → Option (Raw × Budget)
  | 0,_,_,_ => none
  | h+1,g,room,left => do
    let (r,work) ← choose level (h+1) (idx.getD g {}).rules left.work
    let n := r.args.length
    guard (n < room ∧ n < left.nodes)
    arguments (tree idx level h) r.needs (room-n) ⟨work,left.nodes-(n+1)⟩ (.atom r.head)

def closed (rs : List Rule) (level : Heights) (g : Nat) : Option Raw := do
  guard (level g ≤ 256)
  return (← tree (Forest.index rs) level (level g) g 256 ⟨allowance,32768⟩).1

-- Use the open compiler's rule data, site budget and exact cover.
-- Only the pick is needed here, without encoding an arithmetic tape.
def linear (p : Open.Spec) (rs : List Rule) (level : Heights) (goal frame : Nat) :
    Option Raw := do
  let ss ← sites rs level goal frame (some p)
  let .found pick := Counts.solve (resources ss (some p)) (demands ss (some p)) allowance | none
  return Open.close p (← decode ss pick)
end Direct

def candidate (p : Preflight source path) : Option Raw := do
  let (spec,rs,g) ← Ground.problem p.s
  let level ← Ground.levels (Ground.names p.s spec) rs
  match spec with
  | none => Direct.closed rs level g
  | some a => Direct.linear a rs level g ((source.utf8ByteSize+30)/31+2)

def project (old : Applications.Target source path) (p : Preflight source path)
    (caller : Raw) : Option (List Nat) := do
  let n ← names old p
  let term ← n.forward caller
  let graph ← EventText.sourceGraph old.header term
  let o ← old.program.openGraph graph
  guard (recoverReady n (Record.values o.xs) = some caller)
  return o.words

-- The rule carries the exact tape, inverse and evidence function used
-- by this program. The checked name table maps object positions back
-- into the source signature for the ordinary projection below.
def routed (old : Applications.Target source path) (p : Preflight source path) : Option Raw :=
  match old.program with
  | .mixed _ => none
  | .core _ _ c => do
    let r ← c.route
    let e ← Routing.Proposal.propose r.val allowance
    let (raw,_) ← Recovery.walk Recovery.core 256 32768 0 e
    (← names old p).backward raw

def prior (old : Applications.Target source path) (p : Preflight source path) :=
  (candidate p).bind (project old p)

-- A failed proposal says nothing about other callers in the public plan.
def solve (old : Applications.Target source path) (p : Preflight source path) :
    Option (List Nat) :=
  prior old p <|> (routed old p).bind (project old p)

#print axioms candidate
#print axioms eligible
#print axioms project
#print axioms solve
end No.LFProducer
