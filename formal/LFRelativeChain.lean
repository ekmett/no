import LFRelativeConversion
import LFRelativeRoots

/- Earlier checked definitions and earlier opaque declarations are
   distinct. A prefix lookup exposes the actual body at its original
   source position, including when several goals share a graph node. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Eliminators (Signature)
open Explicit (Raw)
open Usage (Flow)

abbrev History := Array (Option Raw)

def scope (rows : Array Entry) (past : History) : Signature :=
  {arrayPrefix rows past.size with env := {primitive with body := fun
    | i+3 => past[i]?.join
    | i => primitive.body i}}

theorem scope_at (rows : Array Entry) (past : History) (i : Nat) :
    (scope rows past).globals (i+3) =
      (if i < past.size then rows[i]?.map Entry.ty else none) ∧
    (scope rows past).env.body (i+3) = past[i]?.join := ⟨rfl,rfl⟩

-- Walk the complete header once. Typing yields flows in binding
-- order. Acceptance separately checks each flow on an empty context.
def loop (rows : Array Entry) :
    List Entry → List Root → History → List Flow → Nat → Except Failure (List Flow × Nat)
  | [],[],_,rev,left => .ok (rev.reverse,left)
  | [],_::_,_,_,_ => .error .graph
  | d::ds,rs,past,rev,fuel => do
    unless inScope past.size d.ty do throw .declarations
    let σ := scope rows past
    let some (sort,left) := formedAt σ d.ty fuel | throw .declarations
    match rs with
    | [] => loop rows ds [] (past.push none) rev left
    | r::roots =>
      if r.ordinal = past.size then
        unless sort = .object do throw .kind
        unless inScope past.size r.term do throw .graph
        let some (u,more) := converted σ d.ty r.term left | throw .proof
        loop rows ds roots (past.push (some r.term)) (u::rev) more
      else
        loop rows ds rs (past.push none) rev left

def derive (s : Schedule) (roots : List Root) :=
  loop s.decls.toArray s.decls roots #[] [] allowance

def paid (us : List Flow) := us.all fun u => decide (Usage.run u [] = some [])

def assess (src dag : String) : Except Failure Nat := do
  let some s := parse src | throw .source
  let some roots := read s dag | throw .graph
  let (us,left) ← derive s roots
  unless paid us do throw .usage
  return left

def verify (src dag : String) := (assess src dag).isOk

-- The public source selects a single judgment before a graph is
-- opened. It keeps the original checker, including failure behavior.
def checkSource (src dag : String) :=
  match LFRelative.parse src with
  | none => assess src dag
  | some s => do
    let left ← sourceMeter s
    let (_,rest) ← checkGraph s dag left
    return rest

theorem single {src dag : String} {s : Source} (parsed : LFRelative.parse src = some s) :
    checkSource src dag = LFRelative.assess src dag := by
  rw [checkSource,LFRelative.assess,parsed]

#print axioms single

def file (path raw dag : String) : Except String Nat := do
  let src ← Literate.source path raw
  (checkSource src dag).mapError Failure.message

#print axioms scope_at
#print axioms assess
end No.LFRelative.Sequence
