import OpenLawOrbit
import OpenLawRecord
import PermutationShared

/- Publish from the original typed service and its observations. Only
   an explicit proposal request runs the permutation solver. -/
namespace No.OpenLaw.Template
set_option autoImplicit false
open Explicit (Raw)
open EventText (strip closeLams)
open EventText.ModuleSource (Source)
open EventText.ModuleSnapshot (Snapshot resolve)
open PermutationRelation
variable {snap : Snapshot} {src : Source} {p : Problem src}

abbrev trailer (snap : Snapshot) :=
  LFRelative.Tagged.frameData 11 (ModuleFrame.frame snap) snap.entry.path

structure Target (snap : Snapshot) {src : Source} (p : Problem src) where
  resolved : resolve snap = some src
  size : (ModuleFrame.frame snap).utf8ByteSize ≤ 262144
  block : Tape
  built : Shared.build p.rows p.tests = some block
  active : none ∈ block.plan.slots
  tape : Record.Plan
  layout : tape = framed block (trailer snap)
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

structure Public (p : Problem src) where
  block : Tape
  built : Shared.build p.rows p.tests = some block
  fixed : none ∉ block.plan.slots

inductive Publication (snap : Snapshot) {src : Source} (p : Problem src) where
  | direct (body : Raw) (f : Public p) (cells : List Nat)
      (ready : Record.prepare f.block.plan [] = some cells)
      (ok : Record.check f.block.plan [] = true)
      (made : p.construct (f.block.decode (Record.values cells)) = some body)
  | incompatible (f : Public p) (conflict : Record.check f.block.plan [] ≠ true)
  | choices (t : Target snap p)

def publish (resolved : resolve snap = some src) (p : Problem src) :
    Option (Publication snap p) := do
  let ⟨b,built⟩ ← (Shared.build p.rows p.tests).attach
  if active : none ∈ b.plan.slots then
    let frame := ModuleFrame.frame snap
    if small : frame.utf8ByteSize ≤ 262144 then
      let out ← RecordIO.publish b.plan 11 frame snap.entry.path
      return .choices ⟨resolved,small,b,built,active,out.tape,out.layout,out.text,out.rendered,out.decoded⟩
    failure
  else
    let fixed : Public p := ⟨b,built,active⟩
    if ok : Record.check b.plan [] then
      let ⟨cells,ready⟩ ← (Record.prepare b.plan []).attach
      let ⟨body,made⟩ ← (p.construct (b.decode (Record.values cells))).attach
      return .direct body fixed cells ready ok made
    else return .incompatible fixed ok

def Target.encode (t : Target snap p) (caller : Raw) : Option (List Nat) := do
  let body ← strip p.frame.binders.length caller
  t.block.encode (← p.choices body)

def Target.decode (t : Target snap p) :=
  RecordIO.decode t.tape p.frame.binders.length fun cells => p.construct (t.block.decode cells)

def Target.project (t : Target snap p) := RecordIO.project p.request t.encode

def inconsistent := "no caller in this plan satisfies all the equations"

inductive Failure where
  | inconsistent
  | unsupported
  | exhausted
  | inconclusive (reason : PermutationRelation.Issue)
  | encoding

def Failure.message : Failure → String
  | .inconsistent => Template.inconsistent
  | .unsupported => "unsupported source search for these permutations. Supply a checked caller."
  | .exhausted => "permutation search budget exhausted. Supply a checked caller."
  | .inconclusive .bookkeeping => "could not align the permutation rows"
  | .inconclusive .replay => "could not validate the proposed caller"
  | .encoding => "could not encode the proposed caller"

def Target.propose (t : Target snap p) : Except Failure (List Nat) :=
  match PermutationRelation.solve p.rows p.tests with
  | .found js _ =>
    match t.block.encode js with
    | some ws => .ok ws
    | none => .error .encoding
  | .impossible _ => .error .inconsistent
  | .unsupported => .error .unsupported
  | .exhausted => .error .exhausted
  | .inconclusive reason => .error (.inconclusive reason)

def Target.solve (t : Target snap p) : Except String (List Nat) :=
  t.propose.mapError Failure.message

structure Selected (snap : Snapshot) where
  modules : ModuleApplications.target snap = none
  single : snap.files = []
  src : Source
  resolved : resolve snap = some src
  different : ∃ q, parse src = some q ∧ ∃ s, service q = some s ∧ ¬s.pins
  problem : Problem src
  built : compile src = some problem
  policy : large (ModuleApplications.size snap + 2) problem.batch
  result : Publication snap problem
  issued : publish resolved problem = some result

def Selected.target (v : Selected snap) : Option (Target snap v.problem) :=
  match v.result with
  | .choices t => some t
  | _ => none

def Selected.publicCaller (v : Selected snap) : Option Raw :=
  match v.result with
  | .direct body .. => some (closeLams v.problem.frame.binders.length body)
  | _ => none

def Selected.diagnostic (v : Selected snap) : String :=
  match v.result with
  | .incompatible .. => inconsistent
  | .direct .. => OpenLawRoute.determined
  | .choices _ => "a private choice is required"

#print axioms publish
#print axioms Target.solve
end No.OpenLaw.Template
