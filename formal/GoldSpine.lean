import Applications
import GoldVerifierInput

/- The source determines the entire public tape. The verifier has
   no plan, graph or assignment input. It streams the same bounded
   Gold packets as the plan-only verifier. -/
namespace No.GoldSpine
open Applications (Target target)
open Encoding (Bytes)
open GoldVerifierInput (Read)
open NativeFri (Suite)
open GoldProtocol (Mode)

-- The public words of the plan must represent the original file,
-- including all prose, independent of which source syntax is used.
def Original (input : ByteArray) (source : String) :=
  GoldVerifierInput.Bounded input source ∧ source.toUTF8 = input

def decode (input : ByteArray) : Option String := do
  let text ← GoldVerifierInput.decode input
  guard (text.toUTF8 = input)
  return text

theorem decode_iff {input text} : decode input = some text ↔ Original input text := by
  simp [decode,guard,Option.bind_eq_some_iff,GoldVerifierInput.decode_iff,Original]

def plan (input : ByteArray) (path : String := "") : Option String := do
  Applications.planFile path (← decode input)

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (input : ByteArray)
    (path : String := "") : Except String Read :=
  match plan input path with
  | none => .error "invalid, unsupported or oversized application source"
  | some text => .ok (GoldVerifierInput.reader hash fuel mode text)

def verify (hash : Suite) (fuel : Nat) (mode : Mode) (input : ByteArray) (proof : Bytes)
    (path : String := "") : Bool :=
  match prepare hash fuel mode input path with
  | .error _ => false
  | .ok reader => reader.run proof

def read (input : ByteArray) (mode : Mode) (hash : Suite) (proof : Bytes)
    (path : String := "") :=
  verify hash 256 mode input proof path

variable {path : String} {input : ByteArray} {source text : String} {t : Target source path}
    {mode : Mode} {hash : Suite} {fuel : Nat} {proof : Bytes}

theorem bounded_source (t : Target source path) : Original source.toUTF8 source := by
  obtain ⟨_,size,_⟩ := Option.bind_eq_some_iff.mp t.parsed
  exact ⟨⟨by rw [String.size_toUTF8]; simpa [guard] using size,Utf8.roundtrip source⟩,rfl⟩

theorem plan_iff : plan input path = some text ↔
    ∃ src, Original input src ∧ ∃ result : Target src path,
      target src path = some result ∧ text = result.text := by
  simp [plan,Applications.planFile,Applications.planText,Option.bind_eq_some_iff,decode_iff]
  grind

theorem public_words (hit : plan input path = some text) :
    ∃ (src : String) (header : EventText.Header) (tape : Record.Plan) (front : Record.Slots), src.toUTF8 = input ∧
      Applications.headerAt path src = some header ∧ TextRecord.decodePlan text = some tape ∧
      tape.slots = front ++ Compare.publicWords src := by
  obtain ⟨src,bytes,t,_,rfl⟩ := plan_iff.mp hit
  obtain ⟨front,layout⟩ := t.program.bound
  exact ⟨src,t.header,t.program.tape,front,bytes.2,t.parsed,t.decoded,layout⟩

theorem plan_text (source : String) (path : String := "") :
    plan source.toUTF8 path = Applications.planText source path := by
  unfold plan decode
  by_cases limit : source.toUTF8.size ≤ GoldWriterInput.planLimit
  · rw [GoldVerifierInput.decode_iff.mpr ⟨limit,Utf8.roundtrip source⟩]
    simp [Applications.planFile,guard]
  · have missing : target source path = none := by
      cases h : target source path with
      | none => rfl
      | some t => exact False.elim (limit (bounded_source t).1.1)
    rw [GoldVerifierInput.decode,if_neg limit,Applications.planText,missing]
    rfl

theorem invalid (absent : plan input path = none) :
    verify hash fuel mode input proof path = false := by
  simp [verify,prepare,absent]

theorem verify_iff : verify hash fuel mode input proof path = true ↔
    ∃ text, plan input path = some text ∧ GoldCRTReader.verify hash fuel mode text proof = true := by
  unfold verify prepare
  cases plan input path <;> simp [GoldVerifierInput.reader_eq]

theorem verify_eq (bounded : Original input source) (built : target source path = some t)
    (hash : Suite) (fuel : Nat) (mode : Mode) (proof : Bytes) :
    verify hash fuel mode input proof path = GoldCRTReader.verify hash fuel mode t.text proof := by
  rw [verify,prepare,plan_iff.mpr ⟨source,bounded,t,built,rfl⟩]
  exact GoldVerifierInput.reader_eq ..

#print axioms bounded_source
#print axioms plan_iff
#print axioms public_words
#print axioms plan_text
#print axioms invalid
#print axioms verify_iff
#print axioms verify_eq
end No.GoldSpine
