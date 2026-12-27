import LFRelativeSource
import LFRelativeGraph
import LFRelativeBounds
import Literate

/- A single declared LF judgment. Every declaration is an assumption
   whose type is checked in the strictly earlier signature. Only the
   fixed primitives have meaning independently of the source. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (refs Ref)

def InScope (stop : Nat) (t : Raw) : Prop :=
  ∀ r ∈ refs 0 t, ∃ k, r = Ref.global k ∧ k < stop+3

def inScope (stop : Nat) (t : Raw) : Bool :=
  (refs 0 t).all fun
    | .global k => decide (k < stop+3)
    | .bound _ => false

theorem inScope_iff {stop t} : inScope stop t = true ↔ InScope stop t := by
  unfold inScope InScope
  rw [List.all_eq_true]
  apply forall_congr'
  intro r
  cases r <;> simp

-- Reserve one depth budget per expanded signature node. The meter is
-- shared by all declarations, the target and the submitted proof.
def allowance : Nat := Eliminators.Signature.revealLimit

def formation (rows : Array Entry) : List Entry → Nat → Nat → Option Nat
  | [],_,fuel => some fuel
  | d::ds,i,fuel => do
    guard (inScope i d.ty)
    let (_,left) ← formed rows i d.ty fuel
    formation rows ds (i+1) left

inductive Failure where
  | source | declarations | goal | kind | graph | proof | usage
  deriving DecidableEq, Repr

def Failure.message : Failure → String
  | .source => "invalid, unsupported or oversized relative LF source"
  | .declarations => "unsupported or invalid LF declarations, or work limit exceeded"
  | .goal => "unsupported or invalid LF target, or work limit exceeded"
  | .kind => "expected an LF object type as the target"
  | .graph => "invalid, unsupported or mismatched relative LF graph"
  | .proof => "unsupported or ill-typed relative LF proof, or work limit exceeded"
  | .usage => "invalid linear usage in relative LF proof"

-- Check the public prefix once. The remaining allowance, including
-- the charge for the target, is shared with the graph checker.
def sourceMeter (s : Source) : Except Failure Nat := do
  let rows := s.decls.toArray
  let some available := formation rows s.decls 0 allowance | throw .declarations
  unless inScope rows.size s.goal do throw .goal
  let some (sort,left) := formed rows rows.size s.goal available | throw .goal
  unless sort = .object do throw .kind
  return left

-- Retain the exact graph for callers that project an assignment.
-- A failing check never supplies a graph or a fresh allowance.
def checkGraphWith (judge : Array Entry → Raw → Raw → Nat → Option (Usage.Flow × Nat))
    (s : Source) (dag : String) (left : Nat) :
    Except Failure (EventText.Subject.Graph × Nat) := do
  let rows := s.decls.toArray
  let some g := read s dag | throw .graph
  unless inScope rows.size g.term do throw .graph
  let some (u,rest) := judge rows s.goal g.term left | throw .proof
  unless Usage.run u [] = some [] do throw .usage
  return (g,rest)

def checkGraph := checkGraphWith (fun rows goal term left => check rows goal term left true)

def assess (src dag : String) : Except Failure Nat := do
  let some s := parse src | throw .source
  let left ← sourceMeter s
  let (_,rest) ← checkGraph s dag left
  return rest

def verify (src dag : String) : Bool := (assess src dag).isOk

def file (path src dag : String) : Except String Nat := do
  let code ← Literate.source path src
  (assess code dag).mapError Failure.message

variable {src dag : String} {s : Source} {left rest : Nat} {g : EventText.Subject.Graph}

theorem checkGraph_read (pass : checkGraph s dag left = .ok (g,rest)) :
    read s dag = some g := by
  unfold checkGraph checkGraphWith at pass
  simp only [List.size_toArray] at pass
  repeat' (split at pass <;> try contradiction)
  cases pass
  assumption

theorem verify_iff (parsed : parse src = some s) (available : sourceMeter s = .ok left) :
    verify src dag = true ↔ ∃ out, checkGraph s dag left = .ok out := by
  rw [verify,assess,parsed]
  simp only [available,bind,Except.bind]
  cases checkGraph s dag left <;> simp [Except.isOk] <;> rfl

#print axioms inScope_iff
#print axioms assess
#print axioms checkGraph_read
#print axioms verify_iff
end No.LFRelative
