import LFSequenceRows
import LFRelativeFrame
import BoundaryText
import ChoiceFrame
import ChoiceSearch

/- The statement is the original public source, with the same
   literate-mode discriminator as other relative plans. Graphs
   enter only to recover an assignment to this fixed statement. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative.Sequence (Schedule Root)
open Explicit (Raw)

set_option genInjectivity false in
structure Target (source path : String) where
  sourceSize : source.utf8ByteSize ≤ 262144
  code : String
  loaded : Literate.source path source = .ok code
  s : Schedule
  parsed : LFRelative.Sequence.parse code = some s
  problem : Problem s
  compiled : compile s ((source.utf8ByteSize+30)/31 + 2) = some problem
  block : ChoiceRelation.Tape
  built : ChoiceRelation.build problem.sizes problem.tests = some block
  tape : Record.Plan
  layout : tape = ChoiceRelation.framed block (LFRelative.Tagged.frameData 13 source path)
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

variable {source path code : String} {s : Schedule}

def publish (loaded : Literate.source path source = .ok code)
    (parsed : LFRelative.Sequence.parse code = some s) : Option (Target source path) := do
  if small : source.utf8ByteSize ≤ 262144 then
    let frame := (source.utf8ByteSize+30)/31 + 2
    guard (frame ≤ 4096)
    let ⟨p,done⟩ ← (compile s frame).attach
    let ⟨b,built⟩ ← (ChoiceRelation.build p.sizes p.tests).attach
    guard (b.plan.slots.length + frame ≤ 4096)
    let tape := ChoiceRelation.framed b (LFRelative.Tagged.frameData 13 source path)
    let text := Compare.render tape
    if decoded : TextRecord.decodePlan text = some tape then
      return ⟨small,code,loaded,s,parsed,p,done,b,built,tape,rfl,text,rfl,decoded⟩
  failure

def select (source path : String) : Option (Option (Target source path)) :=
  match loaded : Literate.source path source with
  | .error _ => none
  | .ok code =>
    match parsed : LFRelative.Sequence.parse code with
    | none => none
    | some _ => some (publish loaded parsed)

def target (source path : String) := (select source path).join

theorem select_none : select source path = none ↔
    ¬∃ code s, Literate.source path source = .ok code ∧ LFRelative.Sequence.parse code = some s := by
  unfold select
  split <;> simp_all
  split <;> simp_all

def authenticate (s : Schedule) (dag : String) : Option (List Root) := do
  let roots ← LFRelative.Sequence.read s dag
  let (us,_) ← (LFRelative.Sequence.derive s roots).toOption
  guard (LFRelative.Sequence.paid us)
  return roots

namespace Target
variable (t : Target source path)

def decode (ws : List Nat) : Option (List Raw) := do
  let xs ← Record.prepare t.tape ws
  choose t.problem.rows ((t.block.decode (Record.values xs)).take t.problem.rows.length)

def actuals (ws : List Nat) : Option (List Raw) := do
  let xs ← Record.prepare t.tape ws
  goals t.problem.rows ((t.block.decode (Record.values xs)).take t.problem.rows.length)

def decodePair (ws : List Nat) : Option (List Raw × List Raw) := do
  return (← t.actuals ws, ← t.decode ws)

def project (dag : String) : Option (List Nat) := do
  let roots ← authenticate t.s dag
  let js ← positions t.problem.rows (roots.map Root.term)
  guard (goals t.problem.rows js = some (roots.map Root.actual))
  t.block.encode (t.problem.reduced.lift js)

def solve : Except String (List Nat) :=
  match ChoiceRelation.search t.problem.sizes t.problem.tests with
  | .found js _ =>
    (t.block.encode js).elim (.error "failed to encode LF sequence assignment") .ok
  | .impossible _ => .error "the finite LF sequence plan has no consistent assignment"
  | .unsupported => .error "search is unsupported for this LF sequence plan"
  | .exhausted => .error "LF sequence search exceeded its work limit"
  | .failed => .error "search found no assignment for this LF sequence plan"

def link (plan record : String) (dag : Option String) : Bool :=
  plan == t.text && (Boundary.record t.tape record).any fun ws =>
    match dag with
    | none => Record.check t.tape ws
    | some graph => t.project graph == some ws

end Target

#print axioms select_none
#print axioms Target.project
#print axioms Target.solve
#print axioms Target.link
end No.LFSequencePlan
