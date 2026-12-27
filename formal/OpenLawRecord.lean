import OpenLawCaller

/- Both comparison backends append the exact source after their own
   slots. Only the arithmetic part knows how to interpret its cells. -/
namespace No.OpenLaw.RecordIO
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams)
open EventText.ModuleSnapshot (Snapshot)
open LFRelative

def append (plan : Record.Plan) (tag : Nat) (frame path : String) : Record.Plan :=
  {plan with slots := plan.slots ++ Tagged.frame tag frame path}

structure Published (plan : Record.Plan) (tag : Nat) (frame path : String) where
  tape : Record.Plan
  layout : tape = append plan tag frame path
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

def publish (plan : Record.Plan) (tag : Nat) (frame path : String) :
    Option (Published plan tag frame path) := do
  guard (plan.slots.length + (frame.utf8ByteSize+30)/31 + 2 ≤ 4096)
  let tape := append plan tag frame path
  let text := Compare.render tape
  if ok : TextRecord.decodePlan text = some tape then
    return ⟨tape,rfl,text,rfl,ok⟩
  failure

def recover (tag : Nat) (slots : Record.Slots) : Option Snapshot := do
  let (text,lit) ← Tagged.recover tag slots
  let snap ← ModuleFrame.decode text
  guard (snap.entry.path.endsWith ".lno" = lit)
  return snap

theorem source (snap : Snapshot) (tag : Nat) (plan : Record.Plan) :
    recover tag (append plan tag (ModuleFrame.frame snap) snap.entry.path).slots = some snap := by
  simp [recover,append,Tagged.roundtrip,ModuleFrame.roundtrip,guard]

theorem marker (plan : Record.Plan) (tag : Nat) (frame path : String) :
    ∃ j, (append plan tag frame path).slots.getLast? = some (some j) ∧
      (j = tag ∨ j = tag + 1) :=
  Tagged.marker tag (Tagged.roundtrip tag plan.slots frame path)

def decode (tape : Record.Plan) (n : Nat) (body : Values → Option Raw)
    (words : List Nat) : Option Raw := do
  let cells ← Record.checkedValues tape words
  return closeLams n (← body fun i => cells[i]?.getD 0)

def project (q : Request) (encode : Raw → Option (List Nat)) (dag : String) :
    Option (List Nat) := do
  let r ← OpenLaw.read q dag
  encode r.raw.term

variable {tape : Record.Plan} {n : Nat} {body : Values → Option Raw}
  {words cells : List Nat} {x : Raw}

theorem checked (ok : decode tape n body words = some x) :
    Record.check tape words = true := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,valid,_⟩ := Record.checkedValues_iff.mp read
  exact valid

theorem decoded (ready : Record.prepare tape words = some cells)
    (ok : Record.check tape words = true) (made : body (Record.values cells) = some x) :
    decode tape n body words = some (closeLams n x) := by
  have read := Record.checkedValues_iff.mpr ⟨_,ready,ok,rfl⟩
  simp [decode,read,Record.values] at made ⊢
  rw [made]
  rfl

theorem project_iff {q : Request} {encode : Raw → Option (List Nat)} {dag : String}
    {read : List Nat → Option Raw}
    (inverse : ∀ {caller}, encode caller = some words ↔ read words = some caller) :
    project q encode dag = some words ↔
      ∃ r : Reading q dag, OpenLaw.read q dag = some r ∧ read words = some r.raw.term := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,inverse]

#print axioms source
#print axioms marker
#print axioms decoded
#print axioms project_iff
end No.OpenLaw.RecordIO
