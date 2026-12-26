import OpenLawPlan
import LFRelativeFrame
import BoundaryText

/- An open law proof has its own source tag. The exact module frame
   retains the entry name, syntax, prose, aliases and complete suffix. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams strip)
open EventText.ModuleSnapshot (Snapshot resolve)
open Record (Plan)

abbrev trailer (snap : Snapshot) :=
  LFRelative.Tagged.frame 7 (ModuleFrame.frame snap) snap.entry.path

def recoverSource (slots : Record.Slots) : Option Snapshot := do
  let (text,lit) ← LFRelative.Tagged.recover 7 slots
  let snap ← ModuleFrame.decode text
  guard (snap.entry.path.endsWith ".lno" = lit)
  return snap

variable {src : EventText.ModuleSource.Source} {c : Constraints src} {snap : Snapshot}

structure Target (snap : Snapshot) {src : EventText.ModuleSource.Source} {c : Constraints src}
    (p : Recipe c) where
  resolved : resolve snap = some src
  size : (ModuleFrame.frame snap).utf8ByteSize ≤ 262144
  active : p.menu.bases ≠ []
  block : ChoiceTape.Block
  built : ChoiceTape.build p.menu.bases 0 = some block
  tape : Plan
  layout : tape = ⟨256,block.slots ++ trailer snap,block.gates⟩
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

-- With only forced choices there is a direct public caller. In that
-- case the compiler never asks the arithmetic writer for a proof.
inductive Result (snap : Snapshot) {src : EventText.ModuleSource.Source} {c : Constraints src}
    (p : Recipe c) where
  | direct (body : Raw) (fixed : p.menu.bases = [])
      (selected : p.menu.consume [] = some (body,[]))
  | choices (t : Target snap p)

def emit (resolved : resolve snap = some src) (p : Recipe c) : Option (Result snap p) := do
  let bases := p.menu.bases
  if fixed : bases = [] then
    let ⟨(body,[]),selected⟩ ← (p.menu.consume []).attach | failure
    return .direct body fixed selected
  else
    let frame := ModuleFrame.frame snap
    if fits : frame.utf8ByteSize ≤ 262144 then
      guard (ChoiceTape.required bases + (frame.utf8ByteSize+30)/31 + 2 ≤ 4096)
      let ⟨b,built⟩ ← (ChoiceTape.build bases 0).attach
      let tape : Plan := ⟨256,b.slots ++ LFRelative.Tagged.frame 7 frame snap.entry.path,b.gates⟩
      let text := Compare.render tape
      if ok : TextRecord.decodePlan text = some tape then
        return .choices ⟨resolved,fits,fixed,b,built,tape,rfl,text,rfl,ok⟩
    failure

variable {p : Recipe c}

def Target.encode (t : Target snap p) (caller : Raw) : Option (List Nat) := do
  let body ← strip c.frame.binders.length caller
  t.block.inputs (← p.menu.positions body)

def Target.decode (t : Target snap p) (words : List Nat) : Option Raw := do
  let xs ← Record.checkedValues t.tape words
  let (body,[]) ← p.menu.consume (t.block.choices fun i => xs[i]?.getD 0) | failure
  return closeLams c.frame.binders.length body

def Target.first (t : Target snap p) := ChoiceTape.first t.block.slots

#print axioms emit
#print axioms Target.encode
#print axioms Target.decode
end No.OpenLaw
