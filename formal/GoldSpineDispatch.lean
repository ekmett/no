import GoldOpenLaw
import GoldLFSearch
import OpenLawCaller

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

inductive Route where
  | file (path : String) (bytes : ByteArray)
  | prior {snap : Snapshot} (t : ModuleApplications.Target snap)
      (built : ModuleApplications.target snap = some t)
  | laws {snap : Snapshot} (p : GoldOpenLaw.Plan snap)
  | direct
  | missing

def choose : Source → Route
  | .file path bytes => .file path bytes
  | .modules snap =>
    match hit : OpenLawRoute.dispatch snap with
    | none => .missing
    | some (.ordinary t) => .prior t (OpenLawRoute.dispatch_ordinary_iff.mp hit)
    | some (.laws v) =>
      match built : v.target with
      | none => .direct
      | some t => .laws ⟨v,t,built⟩

inductive Claim where
  | existing (claim : GoldModules.Claim)
  | openLaws

def Route.prepare (hash : Suite) (mode : Mode) :
    Route → Except String (Claim × GoldVerifierInput.Read)
  | .file path bytes =>
    (GoldLFAdmission.prepare hash 256 mode (.file path bytes)).map fun (c,r) => (.existing c,r)
  | .prior t _ => .ok (.existing (GoldModules.classify t),GoldAdmission.prepareReader hash 256 mode t.text)
  | .laws p => .ok (.openLaws,p.reader hash mode)
  | .direct => .error OpenLawRoute.determined
  | .missing => .error "invalid, unsupported or oversized application modules"

private def invalidGraph := "invalid or unsupported LF module snapshot or proof graph"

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
  | .direct,_ => .error OpenLawRoute.determined
  | .missing,none => .error RefinedSourceSolve.Failure.unsupported.message
  | .missing,some _ => .error invalidGraph

def Route.notice (mode : Mode) : Route → Option String
  | .laws _ =>
    let label := match mode with | .plain => "plain" | .padded => "padded"
    some s!"wrote experimental {label} {GoldOpenLaw.claim}. Proofs can disclose witness data.\n"
  | _ => none

#print axioms choose
#print axioms Route.prepare
#print axioms Route.writer
end No.GoldSpineDispatch
