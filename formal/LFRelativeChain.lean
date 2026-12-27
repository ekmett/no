import LFRelativePattern
import LFRelativeObject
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

-- The sequence reader always permits checked conversion. The strict
-- case lets us compare whole replays with the earlier sort checker.
inductive Formation where
  | strict
  | extended

def Formation.classify (mode : Formation) (rows : Array Entry) (past : History) :=
  match mode with
  | .strict => formedAt (scope rows past)
  | .extended => Object.classify (scope rows past) rfl rfl

-- A query is checked exactly like a binding at the completed
-- signature, but never contributes a transparent body of its own.
def inspectTerm (mode : Formation) (rows : Array Entry) (past : History) (goal term : Raw) (fuel : Nat) :
    Except Failure (Flow × Nat) := do
  unless inScope past.size goal do throw .declarations
  let σ := scope rows past
  let some (sort,left) := mode.classify rows past goal fuel | throw .declarations
  unless sort = .object do throw .kind
  unless inScope past.size term do throw .graph
  let some (u,more) := converted σ goal term left | throw .proof
  return (u,more)

def inspect (mode : Formation) (rows : Array Entry) (past : History) (goal : Raw) (r : Root) (fuel : Nat) :=
  inspectTerm mode rows past goal r.term fuel

-- A fixed assertion has a source term and a lexical stop, never a
-- selectable graph root. Close its own usage before leaving this scope.
def checkFixed (mode : Formation) (rows : Array Entry) (past : History) (c : Check) (fuel : Nat) :
    Except Failure Nat := do
  unless c.stop = past.size do throw .declarations
  let (u,left) ← inspectTerm mode rows past c.goal c.term fuel
  unless Usage.run u [] = some [] do throw .usage
  return left

def fixedAt := checkFixed .extended

def checksAt (mode : Formation) (rows : Array Entry) (past : History) :
    List Check → Nat → Except Failure (List Check × Nat)
  | [],fuel => .ok ([],fuel)
  | c::cs,fuel => do
    if c.stop = past.size then
      checksAt mode rows past cs (← checkFixed mode rows past c fuel)
    else return (c::cs,fuel)

def replies (mode : Formation) (rows : Array Entry) (past : History) :
    Nat → List Query → List Root → List Flow → Nat → Except Failure (List Flow × Nat)
  | _,[],[],rev,left => .ok (rev.reverse,left)
  | i,q::qs,r::rs,rev,fuel => do
    unless r.ordinal = past.size+i do throw .graph
    let some ⟨n,_⟩ := matchGoal (scope rows past) rfl q r.actual fuel | throw .graph
    let (u,left) ← inspect mode rows past (q.selected r.actual) r n
    replies mode rows past (i+1) qs rs (u::rev) left
  | _,_,_,_,_ => .error .graph

-- Consume checks before extending the prefix. The final guard also
-- rejects an out-of-order or out-of-range stop in a supplied schedule.
def loop (defs : Definitions) (mode : Formation) (rows : Array Entry) (queries : List Query) :
    List Entry → List Root → History → List Flow → List Check → Nat →
      Except Failure (List Flow × Nat)
  | ds,rs,past,rev,pending,fuel => do
    let (later,n) ← checksAt mode rows past pending fuel
    match ds with
    | [] =>
      unless later.isEmpty do throw .declarations
      replies mode rows past 0 queries rs rev n
    | d::ds =>
      -- A source definition pays for a closed check at the written
      -- prefix. It installs its own body without consuming a root.
      if let some t := defs[past.size]? then
        let left ← checkFixed mode rows past ⟨past.size,t,d.ty⟩ n
        return ← loop defs mode rows queries ds rs (past.push (some t)) rev later left
      if let r::roots := rs then
        if r.ordinal = past.size then
          let (u,left) ← inspect mode rows past d.ty r n
          return ← loop defs mode rows queries ds roots (past.push (some r.term)) (u::rev) later left
      unless inScope past.size d.ty do throw .declarations
      let some (_,left) := mode.classify rows past d.ty n | throw .declarations
      loop defs mode rows queries ds rs (past.push none) rev later left

def derive (s : Schedule) (roots : List Root) :=
  loop s.definitions .extended s.decls.toArray s.queries s.decls roots #[] [] s.checks allowance

def paid (us : List Flow) := us.all fun u => decide (Usage.run u [] = some [])

def assess (src dag : String) : Except Failure Nat := do
  let some s := parseAny src | throw .source
  let some roots := read s dag | throw .graph
  let (us,left) ← derive s roots
  unless paid us do throw .usage
  return left

def verify (src dag : String) := (assess src dag).isOk

-- A strict success keeps its original cost. Only a completed mismatch
-- may spend the remainder checking a graph with internal additives.
def usesAdditive : Raw → Bool
  | .pair .. | .proj .. => true
  | .app f x => usesAdditive f || usesAdditive x
  | .lam b => usesAdditive b
  | _ => false

def singleTerm (rows : Array Entry) (a t : Raw) (fuel : Nat) : Option (Flow × Nat) := do
  let σ := arrayPrefix rows rows.size
  let ⟨(out,left),attempt⟩ ← (attemptAt σ a t fuel).attach
  match out with
  | some u => return (u,left)
  | none =>
    let ⟨n,_⟩ ← Meter.reserve t left
    guard (usesAdditive t)
    return (← Conversion.check σ (attemptAt_ok attempt).1 a t n).val

theorem singleTerm_exact {rows : Array Entry} {a t : Raw} {fuel left : Nat} {u : Flow}
    (ok : check rows a t fuel true = some (u,left)) : singleTerm rows a t fuel = some (u,left) := by
  rw [← checkAt_array,← attemptAt_exact] at ok
  simp [singleTerm,ok,Option.attach]

theorem singleTerm_unchanged {rows : Array Entry} {a t : Raw} {fuel : Nat}
    (plain : usesAdditive t = false) : singleTerm rows a t fuel = check rows a t fuel true := by
  rw [← checkAt_array]
  cases hit : attemptAt (arrayPrefix rows rows.size) a t fuel with
  | none => simp [singleTerm,checkAt,Option.attach,hit]
  | some result =>
    obtain ⟨out,n⟩ := result
    cases out <;> simp [singleTerm,checkAt,Option.attach,hit,plain,guard]
    cases Meter.reserve t n <;> rfl

#print axioms singleTerm_unchanged

-- Source selection, declaration formation and graph decoding are fixed
-- before any term is checked. Never retry with another source reader.
def checkSource (src dag : String) :=
  match LFRelative.parse src with
  | none => assess src dag
  | some s => do
    let left ← sourceMeter s
    let (_,rest) ← checkGraphWith singleTerm s dag left
    return rest

theorem single {src dag : String} {s : Source} {left : Nat}
    (parsed : LFRelative.parse src = some s)
    (ok : LFRelative.assess src dag = .ok left) :
    checkSource src dag = .ok left := by
  simp only [checkSource,LFRelative.assess,parsed,bind,Except.bind] at ok ⊢
  split at ok <;> try contradiction
  rename_i m _
  split at ok <;> try contradiction
  rename_i out old
  obtain ⟨g,n⟩ := out
  cases ok
  have keep : checkGraphWith singleTerm s dag m = .ok (g,n) := by
    unfold checkGraph checkGraphWith at old
    unfold checkGraphWith
    simp only [List.size_toArray] at old ⊢
    split at old <;> try contradiction
    rename_i graph found
    split at old <;> try contradiction
    rename_i references
    split at old <;> try contradiction
    rename_i u rest checked
    simpa only [found,references,singleTerm_exact checked] using old
  rw [keep]
  rfl

#print axioms single

def file (path raw dag : String) : Except String Nat := do
  let src ← Literate.source path raw
  (checkSource src dag).mapError Failure.message

#print axioms scope_at
#print axioms assess
end No.LFRelative.Sequence
