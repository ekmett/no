import GoldOpenLaw
import GoldLFSearch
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

inductive Route where
  | file (path : String) (bytes : ByteArray)
  | prior {snap : Snapshot} (t : ModuleApplications.Target snap)
      (built : ModuleApplications.target snap = some t)
  | laws {snap : Snapshot} (p : GoldOpenLaw.Plan snap)
  | comparison {snap : Snapshot} (p : Comparison snap)
  | conflict
  | direct
  | missing

def choose : Source → Route
  | .file path bytes => .file path bytes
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

inductive Claim where
  | existing (claim : GoldModules.Claim)
  | openLaws

def Route.prepare (hash : Suite) (mode : Mode) :
    Route → Except String (Claim × GoldVerifierInput.Read)
  | .file path bytes =>
    (GoldLFAdmission.prepare hash 256 mode (.file path bytes)).map fun (c,r) => (.existing c,r)
  | .prior t _ => .ok (.existing (GoldModules.classify t),GoldAdmission.prepareReader hash 256 mode t.text)
  | .laws p => .ok (.openLaws,p.reader hash mode)
  | .comparison p => .ok (.openLaws,GoldAdmission.prepareReader hash 256 mode p.target.text)
  | .conflict => .error OpenLaw.Related.inconsistent
  | .direct => .error OpenLawRoute.determined
  | .missing => .error "invalid, unsupported or oversized application modules"

private def invalidGraph := "invalid or unsupported LF module snapshot or proof graph"

-- The solver is consulted only on a request without a graph.
def Comparison.assignment {snap : Snapshot} (p : Comparison snap) :
    Option ByteArray → Except String (List Nat)
  | none => p.target.solve
  | some graph =>
    match (GoldSpine.decode graph).bind p.target.project with
    | none => .error invalidGraph
    | some words => .ok words

def Route.writer (hash : Suite) (mode : Mode) :
    Route → Option ByteArray → Except String Job
  | .file path bytes,none => GoldLFSearch.writer hash mode (.file path bytes)
  | .file path bytes,some graph => GoldLFAdmission.writer hash 256 mode (.file path bytes) graph
  | .prior t built,none =>
    match ModuleSearch.solveAt t built with
    | .error reason => .error reason.message
    | .ok s => GoldAdmission.prepareWriter hash 256 mode s.t.text.toUTF8 s.text.toUTF8
  | .prior t _,some graph =>
    match (GoldSpine.decode graph).bind t.record with
    | none => .error invalidGraph
    | some full => GoldAdmission.prepareWriter hash 256 mode t.text.toUTF8 full.toUTF8
  | .laws p,graph => p.writer hash mode graph
  | .comparison p,graph =>
    match p.assignment graph with
    | .error reason => .error reason
    | .ok words => GoldAdmission.prepareWriter hash 256 mode p.target.text.toUTF8 (GoldValues.encode words)
  | .conflict,_ => .error OpenLaw.Related.inconsistent
  | .direct,_ => .error OpenLawRoute.determined
  | .missing,none => .error RefinedSourceSolve.Failure.unsupported.message
  | .missing,some _ => .error invalidGraph

def Route.notice (mode : Mode) : Route → Option String
  | .laws _ | .comparison _ =>
    let label := match mode with | .plain => "plain" | .padded => "padded"
    some s!"wrote experimental {label} {GoldOpenLaw.claim}. Proofs can disclose witness data.\n"
  | _ => none

def Route.stop : Route → Option String
  | .direct => some OpenLawRoute.determined
  | .conflict => some OpenLaw.Related.inconsistent
  | _ => none

#print axioms choose
#print axioms Route.prepare
#print axioms Route.writer
end No.GoldSpineDispatch
