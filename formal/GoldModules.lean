import ModuleApplications
import GoldVerifierInput

/- Rebuild the public plan from the entire sibling snapshot. Only a
   successful compilation can make a request for proof bytes. -/
namespace No.GoldModules
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)
open Encoding (Bytes)
open GoldVerifierInput (Read)
open NativeFri (Suite)
open GoldProtocol (Mode)

def plan (snap : Snapshot) : Option String := ModuleApplications.planText snap

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (snap : Snapshot) : Except String Read :=
  match plan snap with
  | none => .error "invalid, unsupported or oversized application modules"
  | some text => .ok (GoldVerifierInput.reader hash fuel mode text)

def verify (hash : Suite) (fuel : Nat) (mode : Mode) (snap : Snapshot) (proof : Bytes) : Bool :=
  match prepare hash fuel mode snap with
  | .error _ => false
  | .ok reader => reader.run proof

def read (snap : Snapshot) (mode : Mode) (hash : Suite) (proof : Bytes) :=
  verify hash 256 mode snap proof

variable {snap : Snapshot} {text : String} {t : Target snap}
    {mode : Mode} {hash : Suite} {fuel : Nat} {proof : Bytes}

theorem plan_iff : plan snap = some text ↔
    ∃ t : Target snap, target snap = some t ∧ text = t.text := by
  rw [plan,ModuleApplications.planText,Option.map_eq_some_iff]
  simp [eq_comm]

theorem invalid (absent : target snap = none) :
    verify hash fuel mode snap proof = false := by
  simp [verify,prepare,plan,ModuleApplications.planText,absent]

theorem verify_iff : verify hash fuel mode snap proof = true ↔
    ∃ text, plan snap = some text ∧ GoldCRTReader.verify hash fuel mode text proof = true := by
  unfold verify prepare
  cases plan snap <;> simp [GoldVerifierInput.reader_eq]

theorem verify_eq (built : target snap = some t)
    (hash : Suite) (fuel : Nat) (mode : Mode) (proof : Bytes) :
    verify hash fuel mode snap proof = GoldCRTReader.verify hash fuel mode t.text proof := by
  rw [verify,prepare,plan_iff.mpr ⟨t,built,rfl⟩]
  exact GoldVerifierInput.reader_eq ..

#print axioms plan_iff
#print axioms invalid
#print axioms verify_iff
#print axioms verify_eq
end No.GoldModules
