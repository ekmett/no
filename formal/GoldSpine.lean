import Applications
import GoldVerifierInput

/- The source determines the entire public tape. The verifier has
   no plan, graph or assignment input. It streams the same bounded
   Gold packets as the plan-only verifier. -/
namespace No.GoldSpine
open Applications (Target target)
open Encoding (Bytes)
open GoldVerifierInput (Read Bounded)
open NativeFri (Suite)
open GoldProtocol (Mode)

def plan (input : ByteArray) : Option String := do
  let source ← GoldVerifierInput.decode input
  Applications.planText source

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (input : ByteArray) : Except String Read :=
  match plan input with
  | none => .error "invalid, unsupported or oversized application source"
  | some text => .ok (GoldVerifierInput.reader hash fuel mode text)

def verify (hash : Suite) (fuel : Nat) (mode : Mode) (input : ByteArray) (proof : Bytes) : Bool :=
  match prepare hash fuel mode input with
  | .error _ => false
  | .ok reader => reader.run proof

def read (input : ByteArray) (mode : Mode) (hash : Suite) (proof : Bytes) :=
  verify hash 256 mode input proof

variable {input : ByteArray} {source text : String} {t : Target source}
    {mode : Mode} {hash : Suite} {fuel : Nat} {proof : Bytes}

theorem bounded_source (t : Target source) : Bounded source.toUTF8 source := by
  obtain ⟨_,hit,_⟩ := Option.map_eq_some_iff.mp t.parsed
  obtain ⟨_,size,_⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨by rw [String.size_toUTF8]; simpa [guard] using size,Utf8.roundtrip source⟩

theorem plan_iff : plan input = some text ↔
    ∃ src, Bounded input src ∧ ∃ result : Target src, target src = some result ∧ text = result.text := by
  simp [plan,Applications.planText,Option.bind_eq_some_iff,GoldVerifierInput.decode_iff]
  grind

-- A successful target already passed the source-size check. For
-- every string the bytes therefore recover exactly --spine-plan.
theorem plan_text (source : String) : plan source.toUTF8 = Applications.planText source := by
  unfold plan
  by_cases limit : source.toUTF8.size ≤ GoldWriterInput.planLimit
  · rw [GoldVerifierInput.decode_iff.mpr ⟨limit,Utf8.roundtrip source⟩]
    rfl
  · have missing : target source = none := by
      cases h : target source with
      | none => rfl
      | some t => exact False.elim (limit (bounded_source t).1)
    rw [GoldVerifierInput.decode,if_neg limit,Applications.planText,missing]
    rfl

theorem invalid (absent : plan input = none) :
    verify hash fuel mode input proof = false := by
  simp [verify,prepare,absent]

theorem verify_iff : verify hash fuel mode input proof = true ↔
    ∃ text, plan input = some text ∧ GoldCRTReader.verify hash fuel mode text proof = true := by
  unfold verify prepare
  cases plan input <;> simp [GoldVerifierInput.reader_eq]

theorem verify_eq (bounded : Bounded input source) (built : target source = some t)
    (hash : Suite) (fuel : Nat) (mode : Mode) (proof : Bytes) :
    verify hash fuel mode input proof = GoldCRTReader.verify hash fuel mode t.text proof := by
  rw [verify,prepare,plan_iff.mpr ⟨source,bounded,t,built,rfl⟩]
  exact GoldVerifierInput.reader_eq ..

#print axioms bounded_source
#print axioms plan_iff
#print axioms plan_text
#print axioms invalid
#print axioms verify_iff
#print axioms verify_eq
end No.GoldSpine
