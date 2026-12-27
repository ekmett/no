import LFSequencePlan
import LFRelativeGrammar
import LFSequenceScalar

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

-- A query label never enters the symbol table. Each concrete goal
-- uses the completed declarations and has no product tags of its own.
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

-- Limit the value before allocating decimal text.
private def decimal (value : Nat) : Option String := do
  guard (value < 2^256)
  let token := toString value
  guard (token.length ≤ 78)
  return token

-- Check the written domain only. For named inputs the checked
-- selection supplies the earlier bodies and the truth of the claim.
-- A literal pair can also be checked without opening any definition.
private def decisionSite (decls : Array LFRelative.Entry) (a : Raw) : Bool :=
  LFRelative.comparison a && LFRelative.Syntax.closedComparisons decls decls.size a &&
    (!LFRelative.closedComparison a || LFRelative.affirmative a)

-- Store each declared domain beside its exact operand, newest first.
-- Read only the two fields of a comparison. No earlier term is reduced.
private def decisionField (args : List (Raw × Raw)) : Raw → Option Raw
  | .var i => do
    let (.nat,x) ← args[i]? | failure
    return x
  | .atom i => some (.atom i)
  | .num n => some (.num n)
  | _ => none

private def decisionDomain (args : List (Raw × Raw)) : Raw → Option Raw
  | .app (.app .lt a) b => return .app (.app .lt (← decisionField args a)) (← decisionField args b)
  | .app (.app .ne a) b => return .app (.app .ne (← decisionField args a)) (← decisionField args b)
  | _ => none

-- The lexical operation agrees with the ordinary LF substitution.
private theorem decisionField_ok {args a x} (ok : decisionField args a = some x) :
    Eliminators.instantiate (args.map Prod.snd) 0 a = x := by
  cases a <;> try contradiction
  case var i =>
    rw [decisionField] at ok
    obtain ⟨pair,found,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    cases ok
    simp [Eliminators.instantiate,Eliminators.read,found]
  all_goals cases ok; rfl

private theorem decisionDomain_ok {args a x} (ok : decisionDomain args a = some x) :
    Eliminators.instantiate (args.map Prod.snd) 0 a = x := by
  unfold decisionDomain at ok
  split at ok <;> try contradiction
  all_goals
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,first,_,second,rfl⟩ := ok
    simp [Eliminators.instantiate,decisionField_ok first,decisionField_ok second]

#print axioms decisionDomain_ok

-- A binder contributes its domain and visibility tree together.
-- The newest binder has index zero, including under nested callbacks.
private def spellSpine (arithmetic : Bool) (rows : Array Global) (decls : Array LFRelative.Entry)
    (ctx : List (Shape × Raw)) (outer : Bool) :
    Nat → Nat → Option (Shape × Raw) → Raw → Option (Part × Raw × List (Raw × Raw))
  | 0,_,_,_ | _,0,_,_ => none
  | _+1,n+1,some (.rigid,.nat),.num value => do
    return (⟨.name (← decimal value),.rigid,n⟩,.nat,[])
  | _+1,n+1,some (.rigid,a),.decide => do
    guard (decisionSite decls a)
    return (⟨.name "decide",.rigid,n⟩,a,[])
  | d+1,n+1,some (form,ty),.lam body => do
    if outer then
      let .pi _ a b := ty | failure
      let .pi _ dom cod := form | failure
      let (p,_) ← spellSpine arithmetic rows decls ((dom,a)::ctx) true d n (some (cod,b)) body
      return (⟨.lam (binder ctx.length) p.expr,form,p.left⟩,ty,[])
    -- Callback arguments keep the ordinary grammar. Lexical depths
    -- include the outer binders even when a callback is closed.
    let p ← spell rows (d+1) (n+1) (ctx.map Prod.fst) (some form) (.lam body)
    return (p,ty,[])
  | _+1,n+1,want,.var i => do
    let (form,a) ← ctx[i]?
    let name := binder (ctx.length-1-i)
    return (← finish (want.map Prod.fst) (.name name) form n,a,[])
  | d+1,n+1,want,.app f x => do
    let (a,.pi _ domain body,args) ← spellSpine arithmetic rows decls ctx false d n none f | failure
    let .pi hidden dom cod := a.form | failure
    let expected ← if x == .decide then decisionDomain args domain else some domain
    let (b,_) ← spellSpine arithmetic rows decls ctx false d a.left (some (dom,expected)) x
    return (← finish (want.map Prod.fst) (.app hidden a.expr b.expr) cod b.left,body,(domain,x)::args)
  | _+1,n+1,none,op@(.add) | _+1,n+1,none,op@(.mul) => do
    guard arithmetic
    let (name,sym) ← LFRelative.arithmeticSymbols.find? fun p => p.2.head == op
    return (⟨.name name,← shape sym.ty sym.binders,n⟩,sym.ty,[])
  | _+1,n+1,want,.atom (i+3) => do
    let (name,form) ← reference rows [] (.atom (i+3))
    return (← finish (want.map Prod.fst) (.name name) form n,(← decls[i]?).ty,[])
  | _,_,_,_ => none

-- Primitive heads are reserved for saturated query goals. Their two
-- explicit fields retain the original names, even for known naturals.
private def spellGoal (rows : Array Global) (ds : Array LFRelative.Entry)
    (fuel : Nat) (goal : Raw) : Option Part := do
  unless LFRelative.comparison goal do
    return (← spellSpine false rows ds [] false 256 fuel none goal).1
  -- Pay for the head and its two applications before spelling the fields.
  guard (3 ≤ fuel && LFRelative.Syntax.closedComparisons ds ds.size goal)
  let .app (.app op x) y := goal | failure
  let name ← match op with
    | .lt => some "lt"
    | .ne => some "ne"
    | _ => none
  let (a,_) ← spellSpine false rows ds [] false 254 (fuel-3) (some (.rigid,.nat)) x
  let (b,_) ← spellSpine false rows ds [] false 255 a.left (some (.rigid,.nat)) y
  return ⟨.app false (.app false (.name name) a.expr) b.expr,.rigid,b.left⟩

-- A numeral or decision can occur inside an application beneath
-- one or more lambdas. Never erase a binder to recover a prefix.
def applicationBody (t : Raw) : Bool := go 256 t where
  go : Nat → Raw → Bool
    | d+1,.lam b => go d b
    | _+1,.app .. => true
    | _,_ => false

-- A constant function has no application node, but still needs
-- the decimal-aware parser. A bare numeral uses its own line format.
def indexedBody (t : Raw) : Bool :=
  applicationBody t || (t matches .lam (.num _))

-- Preserve the ordinary proof grammar before the checked spine pass.
private def spellProof (s : Source) (rows : Array Global) (term : Raw) : Option Part := do
  let goal ← goalShape s
  if let some p := spell rows 256 32768 [] (some goal) term then return p
  let arithmetic := Scalar.accepts s.goal term
  guard (applicationBody term || arithmetic || term == .decide)
  return (← spellSpine arithmetic rows s.decls.toArray [] true 256 32768 (some (goal,s.goal)) term).1

-- Read syntax only. The enclosing call reprints the result using
-- the actual declared domains and compares every token, including
-- the hidden argument braces and the names of callback binders.
private def recover (names : LFRelative.Syntax.Globals) :
    Nat → LFRelative.Syntax.Locals → Surface → Option Raw
  | 0,_,_ => none
  | _+1,locals,.name n => do
    if n == "decide" then return .decide
    if n.front.isDigit then return .num (← LFRelative.Syntax.natural n)
    if let some entry := LFRelative.Syntax.lookup names locals n then return entry.raw
    -- As in the source grammar, resolve lexical names before primitives.
    match n with
    | "lt" => return .lt
    | "ne" => return .ne
    | _ => return (← LFRelative.arithmeticSymbols.lookup n).head
  | d+1,locals,.lam n b => do
    guard (n = binder locals.length)
    return .lam (← recover names d ((n,[])::locals) b)
  | d+1,locals,.app _ f x => do
    return .app (← recover names d locals f) (← recover names d locals x)

-- Use the same application grammar for names, numerals, decisions and
-- callbacks. The caller checks visibility by reprinting the recovered
-- term at the actual domains, including the braces on hidden arguments.
private def parseSpine (rows : Array Global) (ts : List String) :
    Option {t : Raw // indexedBody t} := do
  let mut names : LFRelative.Syntax.Globals := ∅
  for g in rows do
    if let .atom (i+3) := g.head then
      names := names.insert g.name (i,[])
  let body := if ts.head? == some "(" then ts.tail.dropLast else ts
  let t ← recover names 256 [] (← Surface.sequenceTree body)
  if h : indexedBody t then return ⟨t,h⟩
  failure

private def readPart (s : Source) (want : Option Shape) (ts : List String) : Option Raw := do
  let special := ts.contains "decide"
  if ts = ["decide"] then
    guard (want = some .rigid && decisionSite s.decls.toArray s.goal)
    return .decide
  if !special && !ts.any (·.front.isDigit) && !(want.isNone && LFRelative.comparison s.goal) then
    return ← readOperand s want ts
  guard (want.isSome || !special)
  let rows ← globals s
  let ⟨term,_⟩ ← parseSpine rows ts
  let part ← match want with
    | none => spellGoal rows s.decls.toArray 32768 term
    | some form => (spellSpine false rows s.decls.toArray [] true 256 32768 (some (form,s.goal)) term).map Prod.fst
  guard (operand part.expr = ts)
  return term

def readJudgment (scope : Source) (line : String) : Option (Raw × Raw) := do
  let "%check" :: rest := LFSyntax.tokens line | failure
  let (body,":" :: target) := rest.span (· != ":") | failure
  guard (target.getLast? = some ";" ∧ text ("%check" :: rest.dropLast) ++ "\n" = line)
  let goal ← readPart scope none target.dropLast
  -- Only the exact ground query can introduce a comparison. An open
  -- user family cannot acquire one by changing the printed target.
  if LFRelative.comparison goal then guard (goal = scope.goal)
  let actual := {scope with goal}
  return (goal,← readPart actual (some (← goalShape actual)) body)

-- Keep the concrete goal even when several applications of the same
-- rule share a proof term. The graph and the caller check the same
-- positions for evaluated literals. The record fixes their values.
def readCheck (s : Schedule) (q : Query) (line : String) : Option (Raw × Raw) := do
  let (goal,term) ← readJudgment (querySite s q) line
  guard (q.accepts goal)
  return (goal,term)

private def formatted (ts : List String) : Option String := do
  guard ((ts.map String.utf8ByteSize).sum + ts.length + 1 ≤ 262144)
  return text ts ++ "\n"

def renderCheck (s : Schedule) (q : Query) (goal term : Raw) : Option String := do
  let scope := {querySite s q with goal}
  let rows ← globals scope
  let proof ← spellProof scope rows term
  let target ← spellGoal rows s.decls.toArray proof.left goal
  formatted ("%check" :: (operand proof.expr ++ ":" :: operand target.expr))

-- A bare numeral is evidence only at a direct nat binding.
private def literalLine (s : Source) (n : Nat) : Option String := do
  guard (s.goal = .nat ∧ s.binders = [])
  let token ← decimal n
  let ts := [s.name,"=",token]
  guard ((ts.map String.utf8ByteSize).sum + ts.length + 1 ≤ 262144)
  return s.name ++ " = " ++ token ++ "\n"

def renderBinding (s : Source) (term : Raw) : Option String :=
  match term with
  | .num n => literalLine s n
  | .decide => do
    guard (s.binders.isEmpty && decisionSite s.decls.toArray s.goal)
    formatted [s.name,"=","decide"]
  | _ => do
    let p ← spellProof s (← globals s) term
    formatted (s.name :: "=" :: p.expr.tokens)

private def readLiteral (s : Source) (line : String) : Option Nat := do
  guard (s.goal = .nat ∧ line.utf8ByteSize ≤ 262144)
  let [_, "=", token, ";"] := LFSyntax.tokens line | failure
  let n ← LFRelative.Syntax.natural token
  guard (literalLine s n = some line)
  return n

private def readApplication (s : Source) (line : String) :
    Option {t : Raw // indexedBody t} := do
  guard (line.utf8ByteSize ≤ 262144)
  let _ :: "=" :: body := LFSyntax.tokens line | failure
  guard (body.any fun t => t.front.isDigit || t == "decide" ||
    (LFRelative.arithmeticSymbols.lookup t).isSome)
  parseSpine (← globals s) body.dropLast

def readBinding (s : Source) (line : String) : Option Raw :=
  if LFRelative.comparison s.goal ∧ renderBinding s .decide = some line then some .decide else
  match readLiteral s line with
  | some n => some (.num n)
  | none =>
    match readApplication s line with
    | some t => if renderBinding s t.val = some line then some t.val else none
    | none => readProof s line

theorem readBinding_cases {s : Source} {line : String} {t : Raw}
    (ok : readBinding s line = some t) :
    (t = .decide ∧ renderBinding s t = some line) ∨
    LFRelative.Readback.readProof s line = some t ∨
    (indexedBody t ∧ renderBinding s t = some line) ∨
    ∃ n, t = .num n ∧ s.goal = .nat ∧ s.binders = [] ∧ n < 2^256 ∧
      (toString n).length ≤ 78 ∧ line = s.name ++ " = " ++ toString n ++ "\n" := by
  unfold readBinding at ok
  split at ok
  · rename_i good
    cases ok
    exact .inl ⟨rfl,good.2⟩
  right
  cases hit : readLiteral s line with
  | none =>
    rw [hit] at ok
    cases app : readApplication s line with
    | none => rw [app] at ok; exact .inl ok
    | some pair =>
      simp [app] at ok
      obtain ⟨rendered,rfl⟩ := ok
      exact .inr (.inl ⟨pair.property,rendered⟩)
  | some n =>
    rw [hit] at ok
    cases ok
    right; right
    refine ⟨n,rfl,?_⟩
    unfold readLiteral at hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    split at hit <;> try contradiction
    simp [guard,literalLine,decimal,Option.bind_eq_some_iff] at hit
    grind

#print axioms readBinding_cases
end

private def readLine (s : Schedule) : Sum Nat Query × String → Option (Raw × Raw)
  | (.inl slot,line) => do
    let scope ← site s slot
    return (scope.goal,← readBinding scope (line ++ "\n"))
  | (.inr q,line) => readCheck s q (line ++ "\n")

-- The reader recovers both operands independently of the record.
-- Target.display compares both lists with the checked selection.
def interpretPair (s : Schedule) (out : String) : Option (List Raw × List Raw) := do
  guard (out.utf8ByteSize ≤ 262144)
  let lines := out.splitOn "\n"
  guard (lines.getLast? = some "" ∧ lines.length = s.slots.length+1)
  let pairs ← ((requests s).zip lines).mapM (readLine s)
  return pairs.unzip

private def emit (s : Schedule) (goal term : Raw) : Sum Nat Query → Option String
  | .inl slot => do renderBinding (← site s slot) term
  | .inr q => renderCheck s q goal term

private theorem at_line {s : Schedule} {xs : List (Sum Nat Query)} {ls : List String}
    {terms : List (Raw × Raw)} {i : Nat} {row : Sum Nat Query}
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
      obtain ⟨goal,t,h,u,f,rfl⟩ := ok
      cases i with
      | zero =>
        simp at hit
        subst row
        exact ⟨line,(goal,t),rfl,rfl,h⟩
      | succ i => exact ih (ls:=ls) (terms:=u) (i:=i) (by simpa using enough) f hit

-- Unlike terminal queries, a binding cannot see its own declaration
-- or one introduced later in the source.
theorem binding_at {s : Schedule} {out : String} {goals terms : List Raw} {i slot : Nat}
    (ok : interpretPair s out = some (goals,terms)) (hit : s.targets[i]? = some slot) :
    ∃ line t d, (out.splitOn "\n")[i]? = some line ∧ terms[i]? = some t ∧
      s.decls[slot]? = some d ∧ goals[i]? = some d.ty ∧ readBinding
        ⟨s.decls.take slot,d.name,d.ty,d.binders⟩ (line ++ "\n") = some t := by
  simp [interpretPair,guard,Option.bind_eq_some_iff,List.unzip_eq_map] at ok
  obtain ⟨_,⟨_,size⟩,pairs,read,rfl,rfl⟩ := ok
  have pos : (requests s)[i]? = some (.inl slot) := by
    rw [requests,List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hit).choose)]
    simp [hit]
  obtain ⟨line,⟨goal,t⟩,h,g,f⟩ := at_line (by rw [request_count,size]; omega) read pos
  simp [readLine,site,Option.bind_eq_some_iff] at f
  obtain ⟨scope,⟨d,ds,eq⟩,z,r,rfl,rfl⟩ := f
  subst scope
  exact ⟨line,t,d,h,by simp [g],ds,by simp [g],z⟩

#print axioms binding_at

-- At the i-th terminal obligation both raw operands come from the
-- same line. A written name outside a computed operand keeps its
-- original identity even when two definitions have equal bodies.
theorem query_at {s : Schedule} {out : String} {goals terms : List Raw} {i : Nat} {q : Query}
    (ok : interpretPair s out = some (goals,terms)) (hit : s.queries[i]? = some q) :
    ∃ line goal t, (out.splitOn "\n")[s.targets.length+i]? = some line ∧
      goals[s.targets.length+i]? = some goal ∧ terms[s.targets.length+i]? = some t ∧
      q.accepts goal ∧
      readJudgment (querySite s q) (line ++ "\n") = some (goal,t) := by
  simp [interpretPair,guard,Option.bind_eq_some_iff,List.unzip_eq_map] at ok
  obtain ⟨_,⟨_,size⟩,pairs,read,rfl,rfl⟩ := ok
  have pos : (requests s)[s.targets.length+i]? = some (.inr q) := by
    rw [requests,List.getElem?_append_right (by simp)]
    simp [hit]
  obtain ⟨line,⟨goal,t⟩,h,g,f⟩ := at_line (by rw [request_count,size]; omega) read pos
  refine ⟨line,goal,t,h,by simp [g],by simp [g],?_⟩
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
  let some ([_,_,_],[_,_,_]) := interpretPair s ("pick = x\n" ++ checks) | return false
  return (interpretPair s ("pick = late\n" ++ checks)).isNone &&
    (interpretPair s "pick = x\n%check py : (p x)\n%check late : a\n").isNone &&
    (interpretPair s "pick = x\n%check late : a\n%check py : (p pick)\n").isNone

-- Two spellings can give the same proof term but distinct concrete
-- goals. Comparing the proof list alone would lose the selected input.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "a : type\nx : a\ny : a\nf : a -> a\np : {0 i : a}. a -> type\n\
     yes : p {x} (f y)\n%synth pick : a\n%query p {X} (f _)"
    | return false
  let answer := fun name => interpretPair s ("pick = x\n%check yes : (p " ++ name ++ " (f y))\n")
  let some (gs,ts) := answer "{pick}" | return false
  let some (hs,us) := answer "{x}" | return false
  return gs != hs && ts == us && (answer "x").isNone && (answer "{X}").isNone

def renderPair (s : Schedule) (sourceBytes : Nat) (goals terms : List Raw) : Option String := do
  guard (terms.length = s.slots.length ∧ goals.length = terms.length)
  guard (terms.length * sourceBytes ≤ LFRelative.allowance)
  let mut rev := []
  let mut left := 262144
  for row in requests s, goal in goals, term in terms do
    let line ← emit s goal term row
    guard (line.utf8ByteSize ≤ left)
    left := left - line.utf8ByteSize
    rev := line :: rev
  let out := String.join rev.reverse
  guard (interpretPair s out = some (goals,terms))
  return out

theorem renderPair_ok {s : Schedule} {n : Nat} {gs ts : List Raw} {out : String}
    (ok : renderPair s n gs ts = some out) : interpretPair s out = some (gs,ts) := by
  simp [renderPair,guard,Option.bind_eq_some_iff] at ok
  grind

#print axioms renderPair_ok

def writeValues (tape : Record.Plan) (solve : Unit → Except String (List Nat))
    (project : String → Option (List Nat)) (dag : Option String) : Except String String := do
  let ws ← match dag with
    | none => solve ()
    | some graph =>
      (project graph).elim (.error "LF sequence graph is invalid or outside this plan") .ok
  let out := Compare.words ws ++ "\n"
  unless Boundary.record tape out = some ws do throw "invalid LF sequence record"
  return out

def writeProof (tape : Record.Plan) (solve : Unit → Except String (List Nat))
    (display : List Nat → Option String) (record : Option String) : Except String String := do
  let ws ← match record with
    | none => solve ()
    | some text => (Boundary.record tape text).elim (.error "invalid LF sequence record") .ok
  display ws |>.elim (.error "invalid LF sequence assignment or unsupported caller display") .ok

namespace Target
variable {source path : String} (t : Target source path)

def display (words : List Nat) : Option String := do
  guard (Record.check t.tape words)
  let (goals,terms) ← t.decodePair words
  renderPair t.s source.utf8ByteSize goals terms

def values := writeValues t.tape (fun _ => t.solve) t.project
def proof := writeProof t.tape (fun _ => t.solve) t.display

theorem displayed {ws : List Nat} {out : String} (shown : t.display ws = some out) :
    Record.check t.tape ws = true ∧ ∃ gs ts,
      t.decodePair ws = some (gs,ts) ∧ interpretPair t.s out = some (gs,ts) := by
  simp [display,Option.bind_eq_some_iff,guard] at shown
  obtain ⟨checked,gs,ts,decoded,shown⟩ := shown
  exact ⟨checked,gs,ts,decoded,renderPair_ok shown⟩

#print axioms displayed
#print axioms proof
#print axioms values
end Target
end No.LFSequencePlan
