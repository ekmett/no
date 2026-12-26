import OpenLawRoute
import GoldAdmission
import GoldSpine

/- An arithmetic job is available only for an open service with genuine
   alternatives. The original source fixes the catalog before any graph
   or proof bytes are examined. -/
namespace No.GoldOpenLaw
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldWriterInput (Job)
open Encoding (Bytes)

structure Plan (snap : Snapshot) where
  service : OpenLawRoute.Selected snap
  target : OpenLaw.Target snap service.recipe
  active : service.target = some target

def claim := "proof that some LF caller satisfies all supported equations"

variable {snap : Snapshot} (p : Plan snap)

def Plan.assignment : Option ByteArray → Option (List Nat)
  | none => some p.target.first
  | some graph => (GoldSpine.decode graph).bind p.service.project

def Plan.writer (hash : Suite) (mode : Mode) (graph : Option ByteArray) :
    Except String Job :=
  match p.assignment graph with
  | none => .error "invalid or unsupported LF module snapshot or proof graph"
  | some words =>
    GoldAdmission.prepareWriter hash 256 mode p.target.text.toUTF8 (GoldValues.encode words)

def Plan.reader (hash : Suite) (mode : Mode) :=
  GoldAdmission.prepareReader hash 256 mode p.target.text

def Plan.issue (hash : Suite) (mode : Mode) (graph : Option ByteArray) (tape : Bytes) :=
  (p.writer hash mode graph).toOption.bind fun job => GoldWriterInput.run job tape

def Plan.read (hash : Suite) (mode : Mode) (proof : Bytes) :=
  (p.reader hash mode).run proof

#print axioms Plan.assignment
#print axioms Plan.writer
#print axioms Plan.reader
end No.GoldOpenLaw
