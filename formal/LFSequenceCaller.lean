import LFSequencePlan
import LFRelativeGrammar

/- Each printed equation is interpreted afresh in its original
   declaration prefix. A caller is the *whole* ordered list. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Source)
open LFRelative.Sequence (Schedule)
open Explicit (Raw)

def site (s : Schedule) (slot : Nat) : Option Source := do
  let d ← s.decls[slot]?
  return ⟨s.decls.take slot,d.name,d.ty,d.binders⟩

def interpret (s : Schedule) (out : String) : Option (List Raw) := do
  let lines := out.splitOn "\n"
  guard (lines.getLast? = some "" ∧ lines.length = s.targets.length+1)
  (s.targets.zip lines).mapM fun (slot,line) =>
    do LFRelative.Readback.readProof (← site s slot) (line ++ "\n")

namespace Target
variable {source path : String} (t : Target source path)

def display (words : List Nat) : Option String := do
  guard (Record.check t.tape words)
  let terms ← t.decode words
  guard (terms.length = t.s.targets.length)
  guard (terms.length * source.utf8ByteSize ≤ LFRelative.allowance)
  let mut rev := []
  let mut left := 262144
  for slot in t.s.targets, term in terms do
    let line ← LFRelative.Readback.render (← site t.s slot) term
    guard (line.utf8ByteSize ≤ left)
    left := left - line.utf8ByteSize
    rev := line :: rev
  let out := String.join rev.reverse
  guard (interpret t.s out = some terms)
  return out

def values (dag : Option String) : Except String String := do
  let ws ← match dag with
    | none => t.solve
    | some graph =>
      (t.project graph).elim (.error "LF sequence graph is invalid or outside this plan") .ok
  let out := Compare.words ws ++ "\n"
  unless Boundary.record t.tape out = some ws do throw "invalid LF sequence record"
  return out

def proof (record : Option String) : Except String String := do
  let ws ← match record with
    | none => t.solve
    | some text => (Boundary.record t.tape text).elim (.error "invalid LF sequence record") .ok
  t.display ws |>.elim (.error "invalid LF sequence assignment or unsupported caller display") .ok

theorem displayed {ws : List Nat} {out : String} (shown : t.display ws = some out) :
    Record.check t.tape ws = true ∧ ∃ ts, t.decode ws = some ts ∧ interpret t.s out = some ts := by
  simp [display,Option.bind_eq_some_iff,guard] at shown
  grind

#print axioms displayed
#print axioms proof
#print axioms values
end Target
end No.LFSequencePlan
