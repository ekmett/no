import LFRelativeRoute
import LFSequencePort
import LFSequenceBuilder
import LFRelativeFrame
import BoundaryText
import LFSequenceTape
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
  parsed : LFRelative.Sequence.parseAny code = some s
  eligible : s.multiple = true ∨ LFRelativeRoute.select path source = none
  problem : Problem s
  compiled : compile s ((source.utf8ByteSize+30)/31 + 2) = some problem
  block : ChoiceRelation.Tape
  built : (Encoding.place ⟨problem.sizes,problem.tests⟩
    (LFRelative.Tagged.frameData 13 source path)).map Encoding.Published.block = some block
  tape : Record.Plan
  layout : tape = ChoiceRelation.framed block (LFRelative.Tagged.frameData 13 source path)
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape
  active : problem.coverage ≠ .stalled

def incomplete := "incomplete LF sequence search due to unresolved fixed checks"

inductive Publication (source path : String) where
  | incomplete (owned : ∃ code sch, Literate.source path source = .ok code ∧
      LFRelative.Sequence.parse code = some sch)
  | ready (t : Target source path)

variable {source path code : String} {s : Schedule}

def publish (loaded : Literate.source path source = .ok code)
    (parsed : LFRelative.Sequence.parseAny code = some s)
    (eligible : s.multiple = true ∨ LFRelativeRoute.select path source = none) : Option (Publication source path) := do
  if small : source.utf8ByteSize ≤ 262144 then
    let frame := (source.utf8ByteSize+30)/31 + 2
    guard (frame ≤ 4096)
    let ⟨p,done⟩ ← (compile s frame).attach
    if active : p.coverage ≠ .stalled then
      let post := LFRelative.Tagged.frameData 13 source path
      let ⟨layout,built⟩ ← (Encoding.place ⟨p.sizes,p.tests⟩ post).attach
      return .ready ⟨small,code,loaded,s,parsed,eligible,p,done,layout.block,
        by rw [built]; rfl,ChoiceRelation.framed layout.block post,rfl,layout.text,
        layout.rendered,layout.decoded,active⟩
    else if many : s.multiple then
      return .incomplete ⟨code,s,loaded,Option.filter_eq_some_iff.mpr ⟨parsed,many⟩⟩
  failure

-- Keep the selected program or the exact failed preflight. A caller
-- asking for the earlier route never needs to compile it again.
inductive File (source path : String) where
  | prior (inspected : LFRelativeRoute.Inspection path source)
      (eq : LFRelativeRoute.inspect path source = inspected)
  | sequence (t : Option (Publication source path))

def File.result : File source path → Option (Option (Target source path))
  | .prior .. => none
  | .sequence t => some (t.bind fun
    | .ready target => some target
    | .incomplete _ => none)

def File.diagnostic (fallback : String) : File source path → String
  | .sequence (some (.incomplete _)) => incomplete
  | _ => fallback

-- The multi-binding and query grammar keeps priority, even when its
-- layout is too large. Only a terminal singleton can ask for a new
-- layout after the three older single-file compilers have declined.
set_option genInjectivity false in
structure Header (source path : String) where
  code : String
  s : Schedule
  loaded : Literate.source path source = .ok code
  parsed : LFRelative.Sequence.parseAny code = some s

def header (source path : String) : Option (Header source path) :=
  match loaded : Literate.source path source with
  | .error _ => none
  | .ok code =>
    match parsed : LFRelative.Sequence.parseAny code with
    | none => none
    | some s => some ⟨code,s,loaded,parsed⟩

def chooseAt : Option (Header source path) → File source path
  | none => .prior _ rfl
  | some ⟨_,s,loaded,parsed⟩ =>
    if many : s.multiple then .sequence (publish loaded parsed (.inl many))
    else
      match prior : LFRelativeRoute.inspect path source with
      | .ok a => .prior (.ok a) prior
      | .error reason =>
        have missing : LFRelativeRoute.select path source = none := by
          rw [LFRelativeRoute.select,prior]; rfl
        match publish loaded parsed (.inr missing) with
        | none => .prior (.error reason) prior
        | some t => .sequence (some t)

def chooseFile (source path : String) := chooseAt (header source path)

def select (source path : String) := (chooseFile source path).result

def target (source path : String) := (select source path).join

theorem select_none : select source path = none ↔
    (¬∃ code s, Literate.source path source = .ok code ∧ LFRelative.Sequence.parse code = some s)
      ∧ target source path = none := by
  unfold target select chooseFile header
  split
  · rename_i failed; simp [chooseAt,File.result,failed]
  rename_i code loaded
  simp only [loaded,Except.ok.injEq,LFRelative.Sequence.parse]
  split
  · rename_i bad; simp [chooseAt,File.result,bad]
  rename_i s parsed
  rw [chooseAt]
  split
  · rename_i many; simp [File.result,parsed,many]
  rename_i one
  split
  · simp [File.result,parsed,one]
  · dsimp only
    split
    · simp [File.result,parsed,one]
    · rename_i pub eq
      cases pub with
      | ready => simp [File.result,parsed,one]
      | incomplete owned => simp [loaded,LFRelative.Sequence.parse,parsed,one] at owned

theorem select_old {x : LFRelativeRoute.Selection path source}
    (single : ¬∃ code s, Literate.source path source = .ok code ∧
      LFRelative.Sequence.parse code = some s)
    (chosen : LFRelativeRoute.select path source = some x) : select source path = none := by
  unfold select chooseFile header
  split
  · rfl
  rename_i code loaded
  split
  · rfl
  rename_i s parsed
  rw [chooseAt]
  split
  · rename_i many
    exact False.elim (single ⟨_,_,loaded,Option.filter_eq_some_iff.mpr ⟨parsed,many⟩⟩)
  split
  · rfl
  · rename_i _ miss
    rw [LFRelativeRoute.select,miss] at chosen
    exact False.elim (Option.some_ne_none _ chosen.symm)

def authenticate (s : Schedule) (dag : String) : Option (List Root) := do
  let roots ← LFRelative.Sequence.read s dag
  let (us,_) ← (LFRelative.Sequence.derive s roots).toOption
  guard (LFRelative.Sequence.paid us)
  return roots

namespace Target
variable (t : Target source path)

-- The complete vector determines both components. The same visible
-- proof head can be applied to distinct original arguments.
def decodePair (ws : List Nat) : Option (List Raw × List Raw) := do
  let xs ← Record.prepare t.tape ws
  t.problem.opening (t.block.decode (Record.values xs))

def decode (ws : List Nat) := (t.decodePair ws).map Prod.snd

def actuals (ws : List Nat) := (t.decodePair ws).map Prod.fst

def project (dag : String) : Option (List Nat) := do
  let roots ← authenticate t.s dag
  let js ← t.problem.index (roots.map Root.actual) (roots.map Root.term)
  t.block.encode js

def missed (reason : String) :=
  if t.problem.coverage = .full then reason else incomplete

def solve : Except String (List Nat) :=
  match ChoiceRelation.search t.problem.sizes t.problem.tests with
  | .found js _ =>
    (t.block.encode js).elim (.error "failed to encode LF sequence assignment") .ok
  | .impossible _ => .error (t.missed "the finite LF sequence plan has no consistent assignment")
  | .unsupported => .error "search is unsupported for this LF sequence plan"
  | .exhausted => .error "LF sequence search exceeded its work limit"
  | .failed => .error (t.missed "search found no assignment for this LF sequence plan")

def link (plan record : String) (dag : Option String) : Bool :=
  plan == t.text && (Boundary.record t.tape record).any fun ws =>
    match dag with
    | none => Record.check t.tape ws
    | some graph => t.project graph == some ws

end Target

#print axioms select_none
#print axioms select_old
#print axioms Target.project
#print axioms Target.solve
#print axioms Target.link
end No.LFSequencePlan
