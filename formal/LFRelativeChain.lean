import LFRelativePattern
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

-- A query is checked exactly like a binding at the completed
-- signature, but never contributes a transparent body of its own.
def inspect (rows : Array Entry) (past : History) (goal : Raw) (r : Root) (fuel : Nat) :
    Except Failure (Flow × Nat) := do
  unless inScope past.size goal do throw .declarations
  let σ := scope rows past
  let some (sort,left) := formedAt σ goal fuel | throw .declarations
  unless sort = .object do throw .kind
  unless inScope past.size r.term do throw .graph
  let some (u,more) := converted σ goal r.term left | throw .proof
  return (u,more)

def replies (rows : Array Entry) (past : History) :
    Nat → List Query → List Root → List Flow → Nat → Except Failure (List Flow × Nat)
  | _,[],[],rev,left => .ok (rev.reverse,left)
  | i,q::qs,r::rs,rev,fuel => do
    unless r.ordinal = past.size+i do throw .graph
    let some ⟨n,_⟩ := matchGoal (scope rows past) rfl q r.actual fuel | throw .graph
    let (u,left) ← inspect rows past (q.selected r.actual) r n
    replies rows past (i+1) qs rs (u::rev) left
  | _,_,_,_,_ => .error .graph

def loop (rows : Array Entry) (queries : List Query) :
    List Entry → List Root → History → List Flow → Nat → Except Failure (List Flow × Nat)
  | [],rs,past,rev,left => replies rows past 0 queries rs rev left
  | d::ds,rs,past,rev,fuel => do
    if let r::roots := rs then
      if r.ordinal = past.size then
        let (u,left) ← inspect rows past d.ty r fuel
        return ← loop rows queries ds roots (past.push (some r.term)) (u::rev) left
    unless inScope past.size d.ty do throw .declarations
    let some (_,left) := formedAt (scope rows past) d.ty fuel | throw .declarations
    loop rows queries ds rs (past.push none) rev left

def derive (s : Schedule) (roots : List Root) :=
  loop s.decls.toArray s.queries s.decls roots #[] [] allowance

def paid (us : List Flow) := us.all fun u => decide (Usage.run u [] = some [])

def assess (src dag : String) : Except Failure Nat := do
  let some s := parseAny src | throw .source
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
