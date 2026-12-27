import LFSequencePlan
import LFRelativeGrammar

/- An assignment sees its original declaration prefix. Every %check
   sees the completed declarations, never another query as a name. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Source)
open LFRelative.Sequence (Schedule Query)
open Explicit (Raw)

def site (s : Schedule) (slot : Nat) : Option Source := do
  let d ← s.decls[slot]?
  return ⟨s.decls.take slot,d.name,d.ty,d.binders⟩

-- The label is not a declaration. A ground query is a saturated
-- application of globals, with no product binders of its own.
def querySite (s : Schedule) (q : Query) : Source :=
  ⟨s.decls,"%check",q.goal,[]⟩

private def requests (s : Schedule) : List (Sum Nat Query) :=
  s.targets.map .inl ++ s.queries.map .inr

private theorem request_count (s : Schedule) : (requests s).length = s.slots.length := by
  simp [requests, Schedule.slots]

section
open LFRelative.Readback

private def operand (e : Surface) : List String :=
  if e.atomic then e.tokens else "(" :: e.emit [")"]

private def readOperand (s : Source) (want : Option Shape) (ts : List String) :
    Option Raw := do
  let body := if ts.head? == some "(" then ts.tail.dropLast else ts
  let e ← Surface.parse body
  guard (operand e = ts)
  return (← e.interpret s [] want).1

def readJudgment (scope : Source) (line : String) : Option (Raw × Raw) := do
  let "%check" :: rest := LFSyntax.tokens line | failure
  let (body,":" :: target) := rest.span (· != ":") | failure
  guard (target.getLast? = some ";" ∧ text ("%check" :: rest.dropLast) ++ "\n" = line)
  let goal ← readOperand scope none target.dropLast
  return (goal,← readOperand scope (some (← goalShape scope)) body)

def readCheck (s : Schedule) (q : Query) (line : String) : Option Raw := do
  let (goal,term) ← readJudgment (querySite s q) line
  guard (goal = q.goal)
  return term

def renderCheck (s : Schedule) (q : Query) (term : Raw) : Option String := do
  let scope := querySite s q
  let rows ← globals scope
  let proof ← spell rows 256 32768 [] (some (← goalShape scope)) term
  let target ← spell rows 256 proof.left [] none q.goal
  let ts := "%check" :: (operand proof.expr ++ ":" :: operand target.expr)
  guard ((ts.map String.utf8ByteSize).sum + ts.length + 1 ≤ 262144)
  return text ts ++ "\n"

end

private def readLine (s : Schedule) : Sum Nat Query × String → Option Raw
  | (.inl slot,line) => do LFRelative.Readback.readProof (← site s slot) (line ++ "\n")
  | (.inr q,line) => readCheck s q (line ++ "\n")

def interpret (s : Schedule) (out : String) : Option (List Raw) := do
  guard (out.utf8ByteSize ≤ 262144)
  let lines := out.splitOn "\n"
  guard (lines.getLast? = some "" ∧ lines.length = s.slots.length+1)
  ((requests s).zip lines).mapM (readLine s)

private def emit (s : Schedule) (term : Raw) : Sum Nat Query → Option String
  | .inl slot => do LFRelative.Readback.render (← site s slot) term
  | .inr q => renderCheck s q term

private theorem at_line {s : Schedule} {xs : List (Sum Nat Query)} {ls : List String}
    {terms : List Raw} {i : Nat} {row : Sum Nat Query}
    (enough : xs.length < ls.length)
    (ok : (xs.zip ls).mapM (readLine s) = some terms) (hit : xs[i]? = some row) :
    ∃ line t, ls[i]? = some line ∧ terms[i]? = some t ∧ readLine s (row,line) = some t := by
  induction xs generalizing i ls terms with
  | nil => simp at hit
  | cons x xs ih =>
    cases ls with
    | nil => simp at enough
    | cons line ls =>
      simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
      obtain ⟨t,h,u,f,rfl⟩ := ok
      cases i with
      | zero =>
        simp at hit
        subst row
        exact ⟨line,t,rfl,rfl,h⟩
      | succ i => exact ih (ls:=ls) (terms:=u) (i:=i) (by simpa using enough) f hit

-- Unlike terminal queries, a binding cannot see its own declaration
-- or one introduced later in the source.
theorem binding_at {s : Schedule} {out : String} {terms : List Raw} {i slot : Nat}
    (ok : interpret s out = some terms) (hit : s.targets[i]? = some slot) :
    ∃ line t d, (out.splitOn "\n")[i]? = some line ∧ terms[i]? = some t ∧
      s.decls[slot]? = some d ∧ LFRelative.Readback.readProof
        ⟨s.decls.take slot,d.name,d.ty,d.binders⟩ (line ++ "\n") = some t := by
  simp [interpret,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨_,size⟩,read⟩ := ok
  have pos : (requests s)[i]? = some (.inl slot) := by
    rw [requests,List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hit).choose)]
    simp [hit]
  obtain ⟨line,t,h,g,f⟩ := at_line (by rw [request_count,size]; omega) read pos
  simp [readLine,site,Option.bind_eq_some_iff] at f
  obtain ⟨scope,⟨d,ds,eq⟩,r⟩ := f
  subst scope
  exact ⟨line,t,d,h,g,ds,r⟩

#print axioms binding_at

-- At the i-th terminal obligation both raw operands come from the
-- same line. The goal retains the original references even when two
-- earlier names have definitionally equal bodies.
theorem query_at {s : Schedule} {out : String} {terms : List Raw} {i : Nat} {q : Query}
    (ok : interpret s out = some terms) (hit : s.queries[i]? = some q) :
    ∃ line t, (out.splitOn "\n")[s.targets.length+i]? = some line ∧
      terms[s.targets.length+i]? = some t ∧
      readJudgment (querySite s q) (line ++ "\n") = some (q.goal,t) := by
  simp [interpret,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨_,size⟩,read⟩ := ok
  have pos : (requests s)[s.targets.length+i]? = some (.inr q) := by
    rw [requests,List.getElem?_append_right (by simp)]
    simp [hit]
  obtain ⟨line,t,h,g,f⟩ := at_line (by rw [request_count,size]; omega) read pos
  refine ⟨line,t,h,g,?_⟩
  simp [readLine,readCheck,guard,Option.bind_eq_some_iff] at f
  grind

#print axioms query_at

-- A later declaration can answer the second query, but it cannot
-- fill the earlier binding. The first query must keep the name pick.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "a : type\nx : a\n%synth pick : a\np : a -> type\n%query p pick\n%query a\npy : p pick\nlate : a"
    | return false
  let checks := "%check py : (p pick)\n%check late : a\n"
  let some [_,_,_] := interpret s ("pick = x\n" ++ checks) | return false
  return (interpret s ("pick = late\n" ++ checks)).isNone &&
    (interpret s "pick = x\n%check py : (p x)\n%check late : a\n").isNone &&
    (interpret s "pick = x\n%check late : a\n%check py : (p pick)\n").isNone

namespace Target
variable {source path : String} (t : Target source path)

def display (words : List Nat) : Option String := do
  guard (Record.check t.tape words)
  let terms ← t.decode words
  guard (terms.length = t.s.slots.length)
  guard (terms.length * source.utf8ByteSize ≤ LFRelative.allowance)
  let mut rev := []
  let mut left := 262144
  for row in requests t.s, term in terms do
    let line ← emit t.s term row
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
