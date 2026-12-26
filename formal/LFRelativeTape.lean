import LFRelativeCatalog
import LFRelativeOpening
import LFRelativeSelect
import LFRelativeFrame
import BoundaryText

/- The public source fixes all head and argument rows. Every branch,
   including an inactive one, must certify before the tape is emitted.
   Opening a graph cannot change the table. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Record (Plan)

private def certifyRows (s : Source) (rows : Array Entry) (same : rows = s.decls.toArray) :
    List Branch → Nat → Option Nat
  | [],fuel => some fuel
  | b::bs,fuel => (Call.certifyWith s rows same b fuel).bind (certifyRows s rows same bs)

def certifyAll (s : Source) (bs : List Branch) (fuel : Nat) :=
  certifyRows s s.decls.toArray rfl bs fuel

set_option genInjectivity false in
structure Target (source path : String) where
  code : String
  s : Source
  left : Nat
  bs : List Branch
  block : Select.Tape
  tape : Plan
  text : String
  size : source.utf8ByteSize ≤ 262144
  loaded : Literate.source path source = .ok code
  parsed : parse code = some s
  valid : sourceMeter s = .ok left
  selected : catalog s = some bs
  certified : (certifyAll s bs allowance).isSome
  distinct : unique bs = true
  built : Select.build s.linear (layout bs) = some block
  slots : tape.slots = block.plan.slots ++ frame source path
  gates : tape.gates = block.plan.gates
  width : tape.width = 256
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

-- Parsing and formation use the same limits even when planning fails.
-- Keep the validated source available for a source-only diagnostic.
set_option genInjectivity false in
structure Preflight (source path : String) where
  code : String
  s : Source
  left : Nat
  size : source.utf8ByteSize ≤ 262144
  loaded : Literate.source path source = .ok code
  parsed : parse code = some s
  valid : sourceMeter s = .ok left

def preflight (source path : String) : Option (Preflight source path) := do
  if small : source.utf8ByteSize ≤ 262144 then
    guard ((source.utf8ByteSize+30)/31 + 2 ≤ 4096)
    match loaded : Literate.source path source with
    | .error _ => failure
    | .ok code =>
      let ⟨s,parsed⟩ ← (parse code).attach
      match valid : sourceMeter s with
      | .error _ => failure
      | .ok left => return ⟨code,s,left,small,loaded,parsed,valid⟩
  else failure

variable {source path : String}

-- Both relative layouts use the same bounded, self-decoding public
-- plan format. The layout and the source tag are fixed by the compiler.
structure Framed (base : Nat) (source path : String) (b : Select.Tape) where
  tape : Plan
  text : String
  slots : tape.slots = b.plan.slots ++ Tagged.frame base source path
  gates : tape.gates = b.plan.gates
  width : tape.width = 256
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

def framed (base : Nat) (source path : String) (b : Select.Tape) :
    Option (Framed base source path b) :=
  let p : Plan := ⟨256,b.plan.slots ++ Tagged.frame base source path,b.plan.gates⟩
  let text := Compare.render p
  if decoded : TextRecord.decodePlan text = some p then
    some ⟨p,text,rfl,rfl,rfl,rfl,decoded⟩
  else none

def Preflight.finish (v : Preflight source path) : Option (Target source path) := do
  let ⟨bs,chosen⟩ ← (catalog v.s).attach
  guard (!bs.isEmpty)
  let ⟨b,built⟩ ← (Select.build v.s.linear (layout bs)).attach
  guard (b.plan.slots.length + (source.utf8ByteSize+30)/31 + 2 ≤ 4096)
  if ok : (certifyAll v.s bs allowance).isSome ∧ unique bs = true then
    let out ← framed 3 source path b
    return ⟨v.code,v.s,v.left,bs,b,out.tape,out.text,v.size,v.loaded,v.parsed,v.valid,
      chosen,ok.1,ok.2,built,out.slots,out.gates,out.width,out.rendered,out.decoded⟩
  else failure

def target (source path : String) : Option (Target source path) :=
  (preflight source path).bind Preflight.finish

theorem Preflight.finish_nonempty {p : Preflight source path} {t : Target source path}
    (ok : p.finish = some t) : t.bs ≠ [] := by
  unfold finish at ok
  obtain ⟨⟨bs,_⟩,_,step⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,nz,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨⟨_,_⟩,_,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
  split at step
  · obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    cases step
    change bs ≠ []
    rintro rfl
    cases nz
  · cases step

#print axioms Preflight.finish_nonempty

structure Solution (t : Target source path) (e : Raw) : Prop where
  picked : ∃ p, Select.Valid t.s.linear (layout t.bs) p ∧ instantiatePick t.s t.bs p = some e
  checked : ∃ u, t.s.signature.check t.s.goal e = some u ∧ Usage.run u [] = some []

namespace Target
variable (t : Target source path)

theorem bound : ∃ front, t.tape.slots = front ++ frame source path := ⟨_,t.slots⟩

def read (ws : List Nat) : Option Raw := do
  let cells ← Record.prepare t.block.plan ws
  instantiatePick t.s t.bs (t.block.decode (Record.values cells))

def inputs (dag : String) : Option (List Nat) := do
  let p ← project dag t.s t.bs t.left
  let ws ← t.block.encode p
  guard (Record.check t.tape ws)
  return ws

def record (dag : String) : Option String := do
  let ws ← t.inputs dag
  let text := Compare.words ws ++ "\n"
  guard (Boundary.record t.tape text = some ws)
  return text

def link (plan record : String) (dag : Option String) : Bool :=
  plan == t.text && (Boundary.record t.tape record).any fun ws =>
    match dag with
    | none => Record.check t.tape ws
    | some graph => t.inputs graph == some ws

end Target

#print axioms target
#print axioms Target.bound
#print axioms Target.record
#print axioms Target.link
end No.LFRelative
