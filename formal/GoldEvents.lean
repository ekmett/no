import LFRelativeJoint
import GoldSpine
import GoldAdmission

/- The supplied graph is public. Regenerate its own event plan. Only
   issuance receives rows, with no plan or record supplied separately. -/
namespace No.GoldEvents
set_option autoImplicit false
open GoldProtocol (Mode)
open NativeFri (Suite)
open Encoding (Bytes)

structure Files where
  graph : ByteArray
  source : ByteArray
  path : String

def rowsLimit := 4194304

def rowsText (input : ByteArray) : Option String := do
  guard (input.size ≤ rowsLimit)
  let text ← String.fromUTF8? input
  guard (text.toUTF8 = input)
  return text

def load (s : Files) : Option (String × String) := do
  let dag ← GoldSpine.decode s.graph
  let raw ← GoldSpine.decode s.source
  return (dag,← (Literate.source s.path raw).toOption)

def compile (s : Files) : Option (String × (String → Option String)) := do
  let (dag,code) ← load s
  EventRoute.stage dag code

def plan (s : Files) := (compile s).map Prod.fst

def badPlan := "invalid LF graph, source or event plan"
def badRows := "invalid LF event assignment"

def prepare (s : Files) (hash : Suite) (mode : Mode) : Except String GoldVerifierInput.Read :=
  match plan s with
  | none => .error badPlan
  | some text => .ok (GoldAdmission.prepareReader hash 256 mode text)

def read (s : Files) (mode : Mode) (hash : Suite) (proof : Bytes) : Bool :=
  match prepare s hash mode with
  | .error _ => false
  | .ok reader => reader.run proof

def assignment (s : Files) (input : ByteArray) : Except String (String × String) :=
  match compile s with
  | none => .error badPlan
  | some (text,values) =>
    match (rowsText input).bind values with
    | none => .error badRows
    | some record => .ok (text,record)

def writer (s : Files) (input : ByteArray) (hash : Suite) (mode : Mode) :
    Except String GoldWriterInput.Job := do
  let (text,record) ← assignment s input
  GoldAdmission.prepareWriter hash 256 mode text.toUTF8 record.toUTF8

#print axioms prepare
#print axioms writer
end No.GoldEvents
