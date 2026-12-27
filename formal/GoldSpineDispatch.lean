import GoldOpenLaw
import GoldLFSearch
import LFSequenceDispatch
import OpenLawCaller
import OpenLawComparison

/- The existing routes keep priority. Selection runs on public input
   before a graph or a packet is opened. Failures after selection are
   final for that source. -/
namespace No.GoldSpineDispatch
set_option autoImplicit false
open GoldLFAdmission (Source)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldWriterInput (Job)
open EventText.ModuleSnapshot (Snapshot)

structure Comparison (snap : Snapshot) where
  service : OpenLaw.Related.Selected snap
  target : OpenLaw.Related.Target snap service.problem
  active : service.target = some target

structure PermutationPlan (snap : Snapshot) where
  service : OpenLaw.Template.Selected snap
  target : OpenLaw.Template.Target snap service.problem
  active : service.target = some target

inductive Route where
  | invalidFile
  | inspected {source path : String} (result : LFRelativeRoute.Inspection path source)
      (chosen : LFRelativeRoute.inspect path source = result)
  | sequence {source path : String} (t : LFSequencePlan.Dispatch.Selected source path)
  | unsupportedSequence (reason : String)
  | prior {snap : Snapshot} (t : ModuleApplications.Target snap)
      (built : ModuleApplications.target snap = some t)
  | laws {snap : Snapshot} (p : GoldOpenLaw.Plan snap)
  | comparison {snap : Snapshot} (p : Comparison snap)
  | permutation {snap : Snapshot} (p : PermutationPlan snap)
  | conflict
  | direct
  | missing

def sequenceClaim :=
  "proof of simultaneous LF inhabitation in source order relative to the declared globals"

def Route.sequenceReport (r : Route) : String :=
  match r with
  | .sequence t =>
    if t.s.checks.isEmpty then sequenceClaim
    else sequenceClaim ++ ", with each fixed %check in its original scope"
  | _ => sequenceClaim

def unsupported := "unsupported or oversized LF binding sequence"

-- Retain the public inspection. A successful singleton keeps its
-- original plan without a second compiler call by either writer.
-- Failure on a recognized multi-binding sequence remains final.
def chooseFile (path : String) (bytes : ByteArray) : Route :=
  match GoldSpine.decode bytes with
  | none => .invalidFile
  | some source =>
    match LFSequencePlan.Dispatch.chooseFile source path with
    | .prior result chosen => .inspected result chosen
    | .sequence (some t) _ => .sequence t
    | f@(.sequence ..) => .unsupportedSequence (f.diagnostic unsupported)

def choose : Source → Route
  | .file path bytes => chooseFile path bytes
  | .modules snap =>
    match hit : OpenLawRoute.decide snap with
    | none => .missing
    | some (.previous (.ordinary t)) =>
      .prior t (OpenLawRoute.dispatch_ordinary_iff.mp (OpenLawRoute.decide_previous_iff.mp hit))
    | some (.previous (.laws v)) =>
      match built : v.target with
      | none => .direct
      | some t => .laws ⟨v,t,built⟩
    | some (.comparison v) =>
      match built : v.target with
      | none => if v.publicCaller.isSome then .direct else .conflict
      | some t => .comparison ⟨v,t,built⟩
    | some (.permutation v) =>
      match built : v.target with
      | none => if v.publicCaller.isSome then .direct else .conflict
      | some t => .permutation ⟨v,t,built⟩

inductive Claim where
  | existing (claim : GoldModules.Claim)
  | openLaws
  | sequence

private def invalidSource := "invalid, unsupported or oversized application source"
private def invalidProof := "invalid or unsupported LF source or proof graph"

def Route.prepare (hash : Suite) (mode : Mode) :
    Route → Except String (Claim × GoldVerifierInput.Read)
  | .invalidFile => .error invalidSource
  | .inspected result _ =>
    match result with
    | .error _ => .error invalidSource
    | .ok t => .ok (.existing .relative,GoldAdmission.prepareReader hash 256 mode t.text)
  | .sequence t => .ok (.sequence,GoldAdmission.prepareReader hash 256 mode t.text)
  | .unsupportedSequence reason => .error reason
  | .prior t _ => .ok (.existing (GoldModules.classify t),GoldAdmission.prepareReader hash 256 mode t.text)
  | .laws p => .ok (.openLaws,p.reader hash mode)
  | .comparison p => .ok (.openLaws,GoldAdmission.prepareReader hash 256 mode p.target.text)
  | .permutation p => .ok (.openLaws,GoldAdmission.prepareReader hash 256 mode p.target.text)
  | .conflict => .error OpenLaw.Related.inconsistent
  | .direct => .error OpenLawRoute.determined
  | .missing => .error "invalid, unsupported or oversized application modules"

private def invalidGraph := "invalid or unsupported LF module snapshot or proof graph"

-- The solver is consulted only on a request without a graph.
def assignment (project : String → Option (List Nat)) (solve : Unit → Except String (List Nat)) :
    Option ByteArray → Except String (List Nat)
  | none => solve ()
  | some graph =>
    match (GoldSpine.decode graph).bind project with
    | none => .error invalidGraph
    | some words => .ok words

def Comparison.assignment {snap : Snapshot} (p : Comparison snap) :=
  GoldSpineDispatch.assignment p.target.project (fun _ => p.target.solve)

def PermutationPlan.assignment {snap : Snapshot} (p : PermutationPlan snap) :=
  GoldSpineDispatch.assignment p.target.project (fun _ => p.target.solve)

def sequenceAssignment {source path : String} (t : LFSequencePlan.Dispatch.Selected source path) :=
  assignment t.project (fun _ => t.solve)

private def writeRecord (hash : Suite) (mode : Mode) (text : String) :
    Except String (List Nat) → Except String Job
  | .error reason => .error reason
  | .ok words => GoldAdmission.prepareWriter hash 256 mode text.toUTF8 (GoldValues.encode words)

def Route.writer (hash : Suite) (mode : Mode) :
    Route → Option ByteArray → Except String Job
  | .invalidFile,none => .error LFRelativeSearch.Failure.unsupported.message
  | .inspected result chosen,none =>
    match LFRelativeSearch.solveAt result chosen with
    | .error reason => .error reason.message
    | .ok s => GoldAdmission.prepareWriter hash 256 mode s.t.text.toUTF8 s.text.toUTF8
  | .invalidFile,some _ => .error invalidProof
  | .inspected result _,some graph =>
    match result,GoldSpine.decode graph with
    | .ok t,some dag =>
      match t.record dag with
      | some full => GoldAdmission.prepareWriter hash 256 mode t.text.toUTF8 full.toUTF8
      | none => .error invalidProof
    | _,_ => .error invalidProof
  | .sequence t,graph => writeRecord hash mode t.text (sequenceAssignment t graph)
  | .unsupportedSequence reason,_ => .error reason
  | .prior t built,none =>
    match ModuleSearch.solveAt t built with
    | .error reason => .error reason.message
    | .ok s => GoldAdmission.prepareWriter hash 256 mode s.t.text.toUTF8 s.text.toUTF8
  | .prior t _,some graph =>
    match (GoldSpine.decode graph).bind t.record with
    | none => .error invalidGraph
    | some full => GoldAdmission.prepareWriter hash 256 mode t.text.toUTF8 full.toUTF8
  | .laws p,graph => p.writer hash mode graph
  | .comparison p,graph => writeRecord hash mode p.target.text (p.assignment graph)
  | .permutation p,graph => writeRecord hash mode p.target.text (p.assignment graph)
  | .conflict,_ => .error OpenLaw.Related.inconsistent
  | .direct,_ => .error OpenLawRoute.determined
  | .missing,none => .error RefinedSourceSolve.Failure.unsupported.message
  | .missing,some _ => .error invalidGraph

private def noticeFor (mode : Mode) (claim : String) :=
  let label := match mode with | .plain => "plain" | .padded => "padded"
  some s!"wrote experimental {label} {claim}. Proofs can disclose witness data.\n"

def Route.notice (mode : Mode) : Route → Option String
  | .laws _ | .comparison _ | .permutation _ => noticeFor mode GoldOpenLaw.claim
  | r@(.sequence _) => noticeFor mode r.sequenceReport
  | _ => none

def Route.stop : Route → Option String
  | .unsupportedSequence reason => some reason
  | .direct => some OpenLawRoute.determined
  | .conflict => some OpenLaw.Related.inconsistent
  | _ => none

#print axioms choose
#print axioms Route.prepare
#print axioms Route.writer
end No.GoldSpineDispatch
