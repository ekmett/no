import GoldOpenLaw
import GoldLFSearch
import LFSequencePlan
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
  | file (path : String) (bytes : ByteArray)
  | sequence {source path : String} (t : LFSequencePlan.Target source path)
  | unsupportedSequence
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

def unsupported := "unsupported or oversized LF binding sequence"

-- A recognized sequence owns both outcomes. Its compilation failure
-- cannot turn into a request to solve just the last binding.
def chooseFile (path : String) (bytes : ByteArray) : Route :=
  match GoldSpine.decode bytes with
  | none => .file path bytes
  | some source =>
    match LFSequencePlan.select source path with
    | none => .file path bytes
    | some none => .unsupportedSequence
    | some (some t) => .sequence t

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

def Route.prepare (hash : Suite) (mode : Mode) :
    Route → Except String (Claim × GoldVerifierInput.Read)
  | .file path bytes =>
    (GoldLFAdmission.prepare hash 256 mode (.file path bytes)).map fun (c,r) => (.existing c,r)
  | .sequence t => .ok (.sequence,GoldAdmission.prepareReader hash 256 mode t.text)
  | .unsupportedSequence => .error unsupported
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

def sequenceAssignment {source path : String} (t : LFSequencePlan.Target source path) :=
  assignment t.project (fun _ => t.solve)

private def writeRecord (hash : Suite) (mode : Mode) (text : String) :
    Except String (List Nat) → Except String Job
  | .error reason => .error reason
  | .ok words => GoldAdmission.prepareWriter hash 256 mode text.toUTF8 (GoldValues.encode words)

def Route.writer (hash : Suite) (mode : Mode) :
    Route → Option ByteArray → Except String Job
  | .file path bytes,none => GoldLFSearch.writer hash mode (.file path bytes)
  | .file path bytes,some graph => GoldLFAdmission.writer hash 256 mode (.file path bytes) graph
  | .sequence t,graph => writeRecord hash mode t.text (sequenceAssignment t graph)
  | .unsupportedSequence,_ => .error unsupported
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
  | .sequence _ => noticeFor mode sequenceClaim
  | _ => none

def Route.stop : Route → Option String
  | .unsupportedSequence => some unsupported
  | .direct => some OpenLawRoute.determined
  | .conflict => some OpenLaw.Related.inconsistent
  | _ => none

#print axioms choose
#print axioms Route.prepare
#print axioms Route.writer
end No.GoldSpineDispatch
