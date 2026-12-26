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

-- The public target establishes the scope of the claim before the
-- verifier reads any proof bytes. Keep the reader and its claim together.
inductive Claim where
  | relative
  | derived
  | classes
  | refined
  | grouped
  | mixed
  deriving DecidableEq

def classify {snap : Snapshot} (t : Target snap) : Claim :=
  match t.front with
  | .ordinary o => if o.assembly.defs.isEmpty then .relative else .derived
  | .classes _ => .classes
  | .refined _ => .refined
  | .grouped _ => .grouped
  | .mixed _ => .mixed

def prepareClaim (hash : Suite) (fuel : Nat) (mode : Mode) (snap : Snapshot) :
    Except String (Claim × Read) :=
  match target snap with
  | none => .error "invalid, unsupported or oversized application modules"
  | some t => .ok (classify t,GoldVerifierInput.reader hash fuel mode t.text)

theorem classify_ordinary {o : ModuleApplications.Ordinary snap t.src}
    (h : t.front = .ordinary o) :
    classify t = if o.assembly.defs.isEmpty then .relative else .derived := by
  simp [classify,h]

theorem classify_classes (t : Target snap) :
    classify t = .classes ↔ ∃ c, t.front = .classes c := by
  unfold classify
  cases t.front <;> simp
  split <;> simp

theorem classify_grouped (t : Target snap) :
    classify t = .grouped ↔ ∃ c, t.front = .grouped c := by
  unfold classify
  cases t.front <;> simp
  split <;> simp

theorem classify_refined (t : Target snap) :
    classify t = .refined ↔ ∃ c, t.front = .refined c := by
  unfold classify
  cases t.front <;> simp
  split <;> simp

theorem classify_mixed (t : Target snap) :
    classify t = .mixed ↔ ∃ m, t.front = .mixed m := by
  unfold classify
  cases t.front <;> simp <;> split <;> simp

theorem classify_derived (t : Target snap) :
    classify t = .derived ↔ ∃ o, t.front = .ordinary o ∧ o.assembly.defs ≠ [] := by
  unfold classify
  cases t.front <;> simp

theorem classify_relative (t : Target snap) :
    classify t = .relative ↔ ∃ o, t.front = .ordinary o ∧ o.assembly.defs = [] := by
  unfold classify
  cases t.front <;> simp

-- The public source fixes both the class fragment and its stronger
-- refinement claim before the proof reader is built.
theorem classify_source (t : Target snap) :
    (classify t = .classes ∨ classify t = .grouped ∨ classify t = .refined ∨ classify t = .mixed) ↔
      ModuleApplications.usesClasses t.src = true := by
  rw [classify_classes,classify_grouped,classify_refined,classify_mixed]
  cases t.front with
  | ordinary o => simp [o.selected]
  | classes c | grouped c => simp [c.selected]
  | refined r | mixed r => simp [r.selected]

theorem classify_refined_source (t : Target snap) :
    (classify t = .refined ∨ classify t = .mixed) ↔ ModuleApplications.usesClasses t.src = true ∧
      ModuleApplications.usesRefinement t.src = true := by
  rw [classify_refined,classify_mixed]
  cases t.front with
  | ordinary o => simp [o.selected]
  | classes c | grouped c => simp [c.plain]
  | refined r | mixed r => simp [r.selected,r.marked]

variable {claim : Claim} {reader : Read}

theorem prepareClaim_iff :
    prepareClaim hash fuel mode snap = .ok (claim,reader) ↔
    ∃ t : Target snap, target snap = some t ∧ claim = classify t ∧
      reader = GoldVerifierInput.reader hash fuel mode t.text := by
  unfold prepareClaim
  cases built : target snap <;> simp [eq_comm]

theorem prepareClaim_prepare (hash : Suite) (fuel : Nat) (mode : Mode) (snap : Snapshot) :
    (prepareClaim hash fuel mode snap).map Prod.snd = prepare hash fuel mode snap := by
  unfold prepareClaim prepare plan ModuleApplications.planText
  cases target snap <;> rfl

theorem prepareClaim_verify (ok : prepareClaim hash fuel mode snap = .ok (claim,reader))
    (proof : Bytes) : reader.run proof = verify hash fuel mode snap proof := by
  rw [verify,← prepareClaim_prepare,ok]
  rfl

#print axioms classify_ordinary
#print axioms classify_classes
#print axioms classify_grouped
#print axioms classify_source
#print axioms classify_refined
#print axioms classify_mixed
#print axioms classify_refined_source
#print axioms classify_derived
#print axioms classify_relative
#print axioms prepareClaim_iff
#print axioms prepareClaim_prepare
#print axioms prepareClaim_verify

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
