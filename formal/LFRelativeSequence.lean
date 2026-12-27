import LFRelativeAnf

/- A query checks a judgment at the completed signature. Its event
   ordinal follows the declaration slots, but it never adds a name. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)

structure Query where
  goal : Raw
  pattern : String
  arity : Nat

def computedArgument : Raw → Bool
  | .app (.app .add _) _ | .app (.app .mul _) _ => true
  | _ => false

def Query.arithmetic (q : Query) : Bool :=
  (Eliminators.spine q.goal).2.any computedArgument

-- Only a complete arithmetic operand changes spelling in the answer.
-- This checks positions, not the numerical result. The typed judgment
-- evaluates the original expression against the selected definitions.
private def computedFields : Raw → Raw → Bool
  | .atom i,.atom j => i == j
  | .app f x,.app g y =>
    computedFields f g && if computedArgument x then
      match y with
      | .num n => decide (n < 2^256)
      | _ => false
    else x == y
  | _,_ => false

def Query.accepts (q : Query) (actual : Raw) : Bool :=
  if q.arithmetic then q.arity == 0 && computedFields q.goal actual
  else q.arity != 0 || actual == q.goal

theorem Query.accepts_ground {q : Query} {actual : Raw} (hit : q.accepts actual = true)
    (closed : q.arity = 0) (ordinary : q.arithmetic = false) : actual = q.goal := by
  simpa [Query.accepts,closed,ordinary] using hit

#print axioms Query.accepts_ground

-- A source assertion has no graph slot. Its stop counts all earlier
-- declarations, opaque or synthesized, when its names are resolved.
structure Check where
  stop : Nat
  term : Raw
  goal : Raw

structure Schedule where
  decls : List Entry
  targets : List Nat
  queries : List Query
  checks : List Check := []
  definitions : Std.HashMap Nat Raw := ∅

def Schedule.slots (s : Schedule) :=
  s.targets ++ List.range' s.decls.length s.queries.length

#print axioms Schedule.slots

-- Logical variables can occupy argument positions but never head
-- an application. The lexical table is local to this one query.
def variables (fields : List String) : Option (List String) := do
  let mut names := []
  for token in fields do
    if LFSyntax.variableName token && !names.contains token then
      guard (names.length < 256)
      names := token::names
  return names

structure Numbering where
  next : Nat := 0
  assigned : List (String × Nat) := []

def Numbering.use (state : Numbering) (name : String) : Nat × Numbering :=
  if name = "_" then (state.next,{state with next := state.next+1})
  else match state.assigned.lookup name with
    | some i => (i,state)
    | none => (state.next,⟨state.next+1,(name,state.next)::state.assigned⟩)

-- ANF assigns the source's free positions first. Visit the head
-- before the operand so that a curried spine runs left to right.
def allocate (names : List String) : Raw → Numbering → Option (Raw × Numbering)
  | .var i,st => do
    let (j,next) := st.use (← names[i]?)
    return (.var j,next)
  | .atom i,st => some (.atom i,st)
  | .num n,st => some (.num n,st)
  | .app f x,st => do
    let (g,st) ← allocate names f st
    let (y,st) ← allocate names x st
    return (.app g y,st)
  | _,_ => none

-- The ANF pattern has a pair of parentheses at every
-- global call, including nullary names. Resolve all spellings in
-- the same checked source table as the explicit application.
-- The outer head states a judgment. A named operand can have
-- products left to consume, provided its type fits the actual domain.
private def render (c : Context) : Raw → List String → Bool → Option String
  | .atom (i+3),args,root => do
    let name := (← c.decls[i]?).name
    let (j,params) ← c.names[name]?
    guard (j = i ∧ if root then args.length = params.length else args.length ≤ params.length)
    return "(" ++ String.intercalate " " (name :: args) ++ ")"
  | .num n,[],false => if n < 2^256 then some (toString n) else none
  | .var i,[],false => some s!"%{i}"
  | .app f x,args,root => do render c f ((← render c x [] false)::args) root
  | _,_,_ => none

-- Generate the entire sequence of temporary definitions from the
-- source. A graph supplies neither operand identities nor numbering.
def computedPattern (c : Context) (t : Raw) : Option String := do
  let .atom (i+3) := (Eliminators.spine t).1 | failure
  let d ← c.decls[i]?
  let (j,ps) ← c.names[d.name]?
  guard (j = i ∧ (Eliminators.spine t).2.length = ps.length ∧ true ∉ ps)
  Anf.render c d.name (Eliminators.spine t).2

def pattern (c : Context) (t : Raw) (args : List String) :=
  if args.isEmpty && (Eliminators.spine t).2.any computedArgument then computedPattern c t
  else render c t args true

theorem pattern_arity {c : Context} {t : Raw} {args : List String} {row : String}
    (written : pattern c t args = some row) :
    ∃ i d ps, (Eliminators.spine t).1 = .atom (i+3) ∧ c.decls[i]? = some d ∧
      c.names[d.name]? = some (i,ps) ∧
      (Eliminators.spine t).2.length + args.length = ps.length := by
  unfold pattern at written
  split at written
  · rename_i active
    obtain ⟨rfl,_⟩ := by simpa using active
    unfold computedPattern at written
    split at written <;> try contradiction
    rename_i i head
    simp [guard,Option.bind_eq_some_iff] at written
    obtain ⟨d,decl,j,ps,found,⟨rfl,len,_⟩,_⟩ := written
    exact ⟨_,d,ps,head,decl,found,len⟩
  rename_i inactive
  clear inactive
  induction t generalizing args with
  | atom i =>
    rcases i with _|_|_|i <;> try contradiction
    simp [render,guard,Option.bind_eq_some_iff] at written
    obtain ⟨d,decl,_,ps,found,⟨rfl,same⟩,_⟩ := written
    exact ⟨_,_,_,rfl,decl,found,by simpa [Eliminators.spine] using same⟩
  | app f x ih _ =>
    rw [render] at written
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨i,d,ps,head,decl,found,len⟩ := ih rest
    exact ⟨i,d,ps,head,decl,found,by simp [Eliminators.spine] at *; omega⟩
  | var | num => cases args <;> contradiction
  | _ => contradiction

#print axioms pattern_arity

-- Only a complete ground comparison can replace the registered
-- family head. Spell each name in the same completed context as
-- an ordinary query, without unfolding definitions.
private def comparisonRow (c : Context) (arity : Nat) (name : String) (x y : Raw) :
    Option String := do
  guard (arity = 0 ∧ Syntax.comparisonInput c.decls c.decls.size x ∧
    Syntax.comparisonInput c.decls c.decls.size y)
  let left ← render c x [] false
  let right ← render c y [] false
  return "(" ++ name ++ " " ++ left ++ " " ++ right ++ ")"

def registration (c : Context) (arity : Nat) : Raw → Option String
  | .app (.app .lt x) y => comparisonRow c arity "lt" x y
  | .app (.app .ne x) y => comparisonRow c arity "ne" x y
  | goal => pattern c goal []

theorem registration_cases {c : Context} {arity : Nat} {goal : Raw} {row : String}
    (ok : registration c arity goal = some row) :
    pattern c goal [] = some row ∨
    arity = 0 ∧ ∃ op x y, (op = .lt ∨ op = .ne) ∧ goal = .app (.app op x) y ∧
      Syntax.comparisonInput c.decls c.decls.size x ∧ Syntax.comparisonInput c.decls c.decls.size y := by
  unfold registration at ok
  split at ok
  · rename_i x y
    simp [comparisonRow,guard,Option.bind_eq_some_iff] at ok
    exact .inr ⟨ok.1.1,.lt,x,y,.inl rfl,rfl,ok.1.2⟩
  · rename_i x y
    simp [comparisonRow,guard,Option.bind_eq_some_iff] at ok
    exact .inr ⟨ok.1.1,.ne,x,y,.inr rfl,rfl,ok.1.2⟩
  · exact .inl ok

def rigidHead (t : Raw) : Bool := !(t matches .var _)

def instantiateSlots (names : List String) (t : Raw) : Option (Raw × Numbering) :=
  if names.isEmpty then some (t,{}) else allocate names t {}

def requests (c : Context) : List (List String) → Nat → Option (List Query)
  | [],_ => some []
  | fields::more,left => do
    guard (fields.head? ≠ some "all" ∧ "public" ∉ fields)
    let names ← variables fields
    let (t,[";"]) ← Syntax.query c.names (names.map (·,[])) 257 (fields ++ [";"]) | failure
    guard (t.nodes ≤ left)
    let (goal,slots) ← instantiateSlots names t.raw
    guard (rigidHead goal && decide (slots.next ≤ t.nodes))
    let row ← registration c slots.next goal
    return ⟨goal,"query " ++ row,slots.next⟩ :: (← requests c more (left-t.nodes))

def splitQuery (fields : List String) : Option (List String × List String) := do
  let (body,";"::tail) := fields.span (· != ";") | failure
  return (body,tail)

private def fixedName (c : Context) (name : String) : Option Raw :=
  if name = "decide" then some .decide else do
    let (i,_) ← c.names[name]?
    return .atom (i+3)

-- A fixed proof names a previous declaration or uses the decision
-- primitive. Its goal shares the bounded grammar of declaration types.
def readCheck (c : Context) (fields : List String) : Option (Check × Nat × List String) := do
  let name::":"::more := fields | failure
  let term ← fixedName c name
  let (body,tail) ← splitQuery more
  let (t,[";"]) ← Syntax.expression c.decls c.names [] 257 (body ++ [";"]) true | failure
  guard (1 + t.nodes ≤ c.budget)
  return (⟨c.decls.size,term,t.raw⟩,c.budget-(1+t.nodes),tail)

theorem readCheck_ok {c : Context} {fields check left tail}
    (hit : readCheck c fields = some (check,left,tail)) :
    check.stop = c.decls.size ∧
    ∃ name rest body, ∃ t : Syntax.Term,
      fields = name::":"::rest ∧ splitQuery rest = some (body,tail) ∧
      ((name = "decide" ∧ check.term = .decide) ∨
        (∃ i ps, c.names[name]? = some (i,ps) ∧ check.term = .atom (i+3))) ∧
      Syntax.expression c.decls c.names [] 257 (body ++ [";"]) true = some (t,[";"]) ∧
      check.goal = t.raw ∧ 1 + t.nodes + left = c.budget := by
  unfold readCheck at hit
  split at hit <;> try contradiction
  rename_i _ name _
  obtain ⟨term,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨body,more⟩,split,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,parse,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at hit
  obtain ⟨small,rfl,rfl,rfl⟩ := hit
  refine ⟨rfl,name,_,body,_,rfl,split,?_,parse,rfl,by omega⟩
  unfold fixedName at read
  split at read
  · cases read; exact .inl ⟨by assumption,rfl⟩
  · simp [Option.bind_eq_some_iff] at read
    obtain ⟨i,⟨ps,found⟩,rfl⟩ := read
    exact .inr ⟨i,ps,found,rfl⟩

#print axioms readCheck_ok

abbrev Definitions := Std.HashMap Nat Raw

-- One source declaration consumes its ordinary slot. The two nodes
-- are the written type and the body, even if no root mentions it.
def naturalEntry : Syntax.Term := { raw := .nat, nodes := 2 }

def naturalBody (c : Context) (token : String) : Option Raw := do
  if token.front.isDigit then return .num (← Syntax.natural token)
  let (i,_) ← c.names[token]?
  let e ← c.decls[i]?
  guard (e.ty = .nat)
  return .atom (i+3)

theorem naturalBody_ok {c : Context} {token : String} {t : Raw}
    (hit : naturalBody c token = some t) :
    (∃ n, t = .num n ∧ token = toString n ∧ n < 2^256) ∨
    ∃ i args e, c.names[token]? = some (i,args) ∧ c.decls[i]? = some e ∧ e.ty = .nat ∧
      t = .atom (i+3) := by
  unfold naturalBody at hit
  split at hit
  · simp [Option.bind_eq_some_iff,Syntax.natural_iff] at hit
    obtain ⟨n,⟨_,_,tok,lt⟩,rfl⟩ := hit
    exact .inl ⟨n,rfl,tok,lt⟩
  · simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨i,⟨args,here⟩,e,atRow,ty,rfl⟩ := hit
    exact .inr ⟨i,args,e,here,atRow,ty,rfl⟩

#print axioms naturalBody_ok

-- Buffer query fields, not judgments. A query can precede names
-- that it uses. A declaration or binding still sees only its prefix.
private def steps :
    Definitions → Nat → Context → List Nat → List (List String) → List Check → List String → Option Schedule
  | defs,_,c,ids,pending,checks,[] => do
    guard (pending ≠ [] ∨ checks.head?.map Check.stop = some c.decls.size ∨
        (1 ≤ ids.length ∧ ids.head? = some (c.decls.size - 1)))
    return ⟨c.decls.toList,ids.reverse,← requests c pending.reverse c.budget,checks.reverse,defs⟩
  | defs,n+1,c,ids,pending,checks,command::fields =>
    if command = "%query" then do
      let (body,tail) ← splitQuery fields
      steps defs n c ids (body::pending) checks tail
    else if command = "%synth" then do
      let name::":"::body := fields | failure
      let (t,rest) ← c.row name body true
      steps defs n (c.add name t) (c.decls.size::ids) pending checks rest
    else if command = "%check" then do
      guard (ids ≠ [])
      let (check,left,tail) ← readCheck c fields
      steps defs n {c with budget := left} ids pending (check::checks) tail
    else do
      let ":"::body := fields | failure
      if body.take 2 = ["nat","="] then
        let _::_::token::";"::rest := body | failure
        guard (ids = [] ∧ LFSyntax.constantName command ∧ c.names[command]?.isNone ∧ 2 ≤ c.budget)
        let value ← naturalBody c token
        steps (defs.insert c.decls.size value) n (c.add command naturalEntry) ids pending checks rest
      else
        let (t,tail) ← c.row command body true
        steps defs n (c.add command t) ids pending checks tail
  | _,_,_,_,_,_,_ => failure

def parseAny (src : String) : Option Schedule := do
  guard (src.utf8ByteSize ≤ 262144)
  steps ∅ 4097 {} [] [] [] (LFSyntax.tokens src)

-- Fixed assertions need the sequence route even for one binding.
-- The ordinary singleton retains its separate routing.
def Schedule.multiple (s : Schedule) : Bool :=
  !s.definitions.isEmpty || !s.checks.isEmpty || !s.queries.isEmpty || decide (2 ≤ s.targets.length)

def parse (src : String) := (parseAny src).filter Schedule.multiple

def bindings (src : String) := (parse src).filter (·.queries.isEmpty)

theorem bindings_iff {src s} : bindings src = some s ↔ parse src = some s ∧ s.queries = [] := by
  unfold bindings
  cases parse src <;> simp [Option.filter]
  grind

#print axioms bindings_iff

inductive Requested (c : Context) : List (List String) → Nat → List Query → Prop where
  | done {left} : Requested c [] left []
  | ask {fields : List String} {more left names} {t : Syntax.Term}
      {goal : Raw} {slots : Numbering} {row qs}
      (single : fields.head? ≠ some "all" ∧ "public" ∉ fields)
      (localNames : variables fields = some names)
      (written : Syntax.query c.names (names.map (·,[])) 257 (fields ++ [";"]) = some (t,[";"]))
      (small : t.nodes ≤ left)
      (positions : instantiateSlots names t.raw = some (goal,slots))
      (rigid : (rigidHead goal && decide (slots.next ≤ t.nodes)) = true)
      (raw : registration c slots.next goal = some row)
      (tail : Requested c more (left-t.nodes) qs) :
      Requested c (fields::more) left (⟨goal,"query " ++ row,slots.next⟩::qs)

theorem Requested.root_arity {c : Context} {xs : List (List String)} {left j : Nat}
    {qs : List Query} {q : Query} (h : Requested c xs left qs) (atQuery : qs[j]? = some q) :
    (∃ i d ps, (Eliminators.spine q.goal).1 = .atom (i+3) ∧ c.decls[i]? = some d ∧
      c.names[d.name]? = some (i,ps) ∧ (Eliminators.spine q.goal).2.length = ps.length) ∨
    q.arity = 0 ∧ ∃ op x y, (op = .lt ∨ op = .ne) ∧ q.goal = .app (.app op x) y ∧
      Syntax.comparisonInput c.decls c.decls.size x ∧ Syntax.comparisonInput c.decls c.decls.size y := by
  induction h generalizing j with
  | done => contradiction
  | ask _ _ _ _ _ _ raw _ ih =>
    cases j with
    | succ k => exact ih (j:=k) atQuery
    | zero =>
      cases atQuery
      exact (registration_cases raw).imp_left pattern_arity

#print axioms Requested.root_arity

theorem requested_iff {c : Context} {xs : List (List String)} {left : Nat} {qs : List Query} :
    requests c xs left = some qs ↔ Requested c xs left qs := by
  constructor
  · intro h
    induction xs generalizing left qs with
    | nil => cases h; exact .done
    | cons fields rest ih =>
      rw [requests] at h
      obtain ⟨_,single,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨names,loc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,term,more⟩ := Option.bind_eq_some_iff.mp h
      split at more <;> try contradiction
      simp [guard,Option.bind_eq_some_iff] at more
      obtain ⟨small,g,n,positions,rigid,row,hit,tail,suffix,rfl⟩ := more
      exact .ask (by simpa [guard] using single) loc term small positions (by simpa using rigid) hit (ih suffix)
  · intro h
    induction h with
    | done => rfl
    | ask legal names written small positions rigid raw _ ih =>
      simp at rigid
      simp [requests,guard,legal,names,written,small,positions,rigid,raw,ih]

inductive Ordered :
    Definitions → Nat → Context → List Nat → List (List String) → List Check → List String → Schedule → Prop where
  | done {defs n} {c : Context} {ids : List Nat} {pending : List (List String)} {checks : List Check} {qs}
      (last : pending ≠ [] ∨ checks.head?.map Check.stop = some c.decls.size ∨
        (1 ≤ ids.length ∧ ids.head? = some (c.decls.size - 1)))
      (answers : Requested c pending.reverse c.budget qs) :
      Ordered defs n c ids pending checks [] ⟨c.decls.toList,ids.reverse,qs,checks.reverse,defs⟩
  | query {defs n c ids pending checks fields body tail s} (split : splitQuery fields = some (body,tail))
      (next : Ordered defs n c ids (body::pending) checks tail s) :
      Ordered defs (n+1) c ids pending checks ("%query"::fields) s
  | goal {defs n c ids pending checks name body t tail s} (w : Written c name body t true)
      (next : Ordered defs n (c.add name t) (c.decls.size::ids) pending checks tail s) :
      Ordered defs (n+1) c ids pending checks ("%synth"::name::":"::(body ++ ";"::tail)) s
  | fixed {defs n c ids pending checks fields check left tail s} (bound : ids ≠ [])
      (read : readCheck c fields = some (check,left,tail))
      (next : Ordered defs n {c with budget := left} ids pending (check::checks) tail s) :
      Ordered defs (n+1) c ids pending checks ("%check"::fields) s
  | defined {defs : Definitions} {n} {c : Context} {pending checks name token value tail s}
      (legal : LFSyntax.constantName name) (fresh : c.names[name]?.isNone) (paid : 2 ≤ c.budget)
      (raw : naturalBody c token = some value)
      (next : Ordered (defs.insert c.decls.size value) n (c.add name naturalEntry) [] pending checks tail s) :
      Ordered defs (n+1) c [] pending checks (name::":"::"nat"::"="::token::";"::tail) s
  | decl {defs n c ids pending checks name body t tail s}
      (plain : (body ++ ";"::tail).take 2 ≠ ["nat","="]) (w : Written c name body t true)
      (next : Ordered defs n (c.add name t) ids pending checks tail s) :
      Ordered defs (n+1) c ids pending checks (name::":"::(body ++ ";"::tail)) s

structure Parsed (src : String) (s : Schedule) : Prop where
  bounded : src.utf8ByteSize ≤ 262144
  rows : Ordered ∅ 4097 {} [] [] [] (LFSyntax.tokens src) s

variable {n : Nat} {c : Context} {ids : List Nat} {pending : List (List String)} {checks : List Check}
  {tokens : List String} {s : Schedule}

private theorem ordered_iff {defs : Definitions} :
    steps defs n c ids pending checks tokens = some s ↔ Ordered defs n c ids pending checks tokens s := by
  constructor
  · intro ok
    induction defs,n,c,ids,pending,checks,tokens using steps.induct with
    | case1 _ _ _ _ _ _ =>
      rw [steps.eq_def] at ok
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨good,_,asked,rfl⟩ := ok
      exact .done (by grind) (requested_iff.mp asked)
    | case2 _ _ _ _ _ _ _ ih =>
      rw [steps.eq_def] at ok
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨body,tail,split,more⟩ := ok
      exact .query split (ih body tail more)
    | case3 _ _ _ _ _ _ _ _ _ ih =>
      rw [steps.eq_def] at ok
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨t,rest,got,more⟩ := ok
      obtain ⟨_,rfl,w⟩ := row_iff.mp got
      exact .goal w (ih t rest more)
    | case4 _ _ _ _ _ _ _ bad _ =>
      rw [steps.eq_def] at ok
      simp at ok
    | case5 _ _ _ _ _ _ _ _ _ ih =>
      rw [steps.eq_def] at ok
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨bound,check,left,tail,read,more⟩ := ok
      exact .fixed bound read (ih check left tail more)
    | case6 _ _ _ _ _ _ _ no1 no2 no3 _ _ _ _ first ih =>
      simp at first
      obtain ⟨rfl,rfl⟩ := first
      rw [steps.eq_def] at ok
      simp [no1,no2,no3,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨rfl,legal,fresh,paid⟩,_,read,more⟩ := ok
      exact .defined legal (by simpa using fresh) paid read (ih _ more)
    | case7 _ _ _ _ _ _ _ no1 no2 no3 _ first bad =>
      rw [steps.eq_def] at ok
      simp [no1,no2,no3,first] at ok
    | case8 _ _ _ _ _ _ _ no1 no2 no3 _ plain ih =>
      rw [steps.eq_def] at ok
      simp [no1,no2,no3,plain,Option.bind_eq_some_iff] at ok
      obtain ⟨t,rest,got,more⟩ := ok
      obtain ⟨_,rfl,w⟩ := row_iff.mp got
      exact .decl plain w (ih t rest more)
    | case9 _ _ _ _ _ _ _ _ no1 no2 no3 bad =>
      rw [steps.eq_def] at ok
      simp [no1,no2,no3] at ok
    | case10 _ _ _ _ _ _ _ empty command =>
      rw [steps.eq_def] at ok
      split at ok <;> first | contradiction | grind
  · intro h
    induction h with
    | done last asked =>
      rw [steps.eq_def]
      simp only [last,guard,if_true,requested_iff.mpr asked]
      rfl
    | query split _ ih =>
      rw [steps.eq_def]
      simp [split,ih]
    | goal w _ ih =>
      rw [steps.eq_def]
      simp [row_iff.mpr ⟨_,rfl,w⟩,ih]
    | fixed bound read _ ih =>
      rw [steps.eq_def]
      simp [bound,guard,read,ih]
    | @defined _ _ _ _ _ name _ _ _ _ legal fresh paid raw _ ih =>
      have a : name ≠ "%query" := by rintro rfl; contradiction
      have b : name ≠ "%synth" := by rintro rfl; contradiction
      have d : name ≠ "%check" := by rintro rfl; contradiction
      rw [steps.eq_def]
      simp [a,b,d,guard,legal,fresh,paid,raw,ih]
    | @decl _ _ _ _ _ _ name _ _ _ _ plain w _ ih =>
      have legal := w.legal
      have a : name ≠ "%query" := by rintro rfl; contradiction
      have b : name ≠ "%synth" := by rintro rfl; contradiction
      have d : name ≠ "%check" := by rintro rfl; contradiction
      rw [steps.eq_def]
      simp [a,b,d,plain,row_iff.mpr ⟨_,rfl,w⟩,ih]

-- Each installed declaration has a slot in the source, before every
-- synthesized value. No assumption about map enumeration is needed.
theorem Parsed.prior {src : String} (p : Parsed src s) {i : Nat} {t : Raw}
    (written : s.definitions[i]? = some t) :
    i < s.decls.length ∧ ∀ k ∈ s.targets, i < k := by
  have all {defs n ctx ids pending checks fields}
      (ordered : Ordered defs n ctx ids pending checks fields s)
      (earlier : defs[i]? = some t → i < ctx.decls.size ∧ ∀ k ∈ ids, i < k) :
      i < s.decls.length ∧ ∀ k ∈ s.targets, i < k := by
    clear p
    induction ordered with
    | done => simpa using earlier written
    | query _ _ ih | fixed _ _ _ ih => exact ih written earlier
    | decl _ _ _ ih =>
      apply ih written
      intro hit
      obtain ⟨lt,all⟩ := earlier hit
      exact ⟨by simpa [Context.add] using Nat.lt_succ_of_lt lt,all⟩
    | goal _ _ ih =>
      apply ih written
      intro hit
      obtain ⟨lt,all⟩ := earlier hit
      exact ⟨by simpa [Context.add] using Nat.lt_succ_of_lt lt,by simpa using And.intro lt all⟩
    | defined _ _ _ _ _ ih =>
      apply ih written
      intro hit
      rw [Std.HashMap.getElem?_insert] at hit
      refine ⟨?_,by simp⟩
      simp only [Context.add,Array.size_push]
      split at hit
      · rename_i same; simp at same; omega
      · exact Nat.lt_succ_of_lt (earlier hit).1
  exact all p.rows (by simp)

#print axioms Parsed.prior

theorem defined_multiple {src : String} {i : Nat} {t : Raw}
    (p : parseAny src = some s) (body : s.definitions[i]? = some t) :
    parse src = some s := by
  have present : s.definitions.isEmpty = false :=
    Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr
      ⟨i,by simpa using (show (s.definitions[i]?).isSome from by simp [body])⟩
  exact Option.filter_eq_some_iff.mpr ⟨p,by simp [Schedule.multiple,present]⟩

#print axioms defined_multiple

theorem parseAny_iff {src} : parseAny src = some s ↔ Parsed src s := by
  simp [parseAny,guard,Option.bind_eq_some_iff,ordered_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.bounded,h.rows⟩⟩

theorem parse_iff {src} : parse src = some s ↔ Parsed src s ∧ s.multiple := by
  rw [parse,Option.filter_eq_some_iff,parseAny_iff]

#print axioms parseAny_iff

-- A comparison in a declaration has no declaration key of its own.
-- The two erased operands remain explicit in the written type.
#guard Id.run do
  let high := toString (2^256-1 : Nat)
  let source := "a : type\njoin : lt 0 " ++ high ++ " -> ne 1 0 -o a\n%query a"
  let some s := parse source | return false
  let [_,join] := s.decls | return false
  let [q] := s.queries | return false
  let .pi .many (.app (.app .lt (.num 0)) (.num n))
      (.pi .one (.app (.app .ne (.num 1)) (.num 0)) (.atom 3)) := join.ty | return false
  return n == 2^256-1 && join.binders == ["arrow","arrow"] && q.goal == .atom 3 &&
    ["lt","ne 1","lt 0 a","ne {0} 1","lt 01 2","lt 0 " ++ toString (2^256 : Nat)].all
      (fun bad => (parse ("n : nat\na : type\njoin : " ++ bad ++ " -> a\n%query a")).isNone)

-- The comparison retains both earlier names, including a synthesized
-- one. A local binder with the same spelling cannot select the global.
#guard Id.run do
  let start := "n : nat\n%synth k : nat\n%synth goal : "
  let some s := parse (start ++ "lt n k") | return false
  let [_,_,goal] := s.decls | return false
  return goal.ty == .app (.app .lt (.atom 3)) (.atom 4) &&
    (parse (start ++ "ne 0 n")).isSome &&
    (parse (start ++ "(0 n : int) -> lt n k")).isNone &&
    (parse (start ++ "lt n later\nlater : nat\n%query result\nresult : type")).isNone

-- A direct comparison names the completed declaration, even when
-- the query comes first. The annotation never replaces it by a value.
#guard Id.run do
  let later := "\n%synth n : nat"
  let some s := parse ("%query lt 1 n" ++ later ++ "\n%query ne n 0") | return false
  let [a,b] := s.queries | return false
  return a.arity == 0 && b.arity == 0 && a.pattern == "query (lt 1 (n))" &&
    b.pattern == "query (ne (n) 0)" &&
    ["lt","ne 1","lt 1 n 3","ne {n} 0","lt 1 _","lt N n","lt 1 (of_nat n)"].all
      (fun bad => (parse ("%query " ++ bad ++ later)).isNone)

-- Repeated occurrences keep their exact slot across the anonymous
-- arrow. Renaming a binder does not change that reference.
#guard Id.run do
  let goal := fun name => do
    let src := "%synth seed : nat\n%synth test : (0 " ++ name ++
      " : nat) -> ne " ++ name ++ " 0 -> lt " ++ name ++ " " ++ name
    let [_,d] := (← parse src).decls | failure
    return d.ty
  let some ty := goal "seed" | return false
  return ty == .pi .zero .nat (.pi .many (.app (.app .ne (.var 0)) (.num 0))
    (.app (.app .lt (.var 1)) (.var 1))) && goal "fresh" == some ty

#print axioms parse_iff
end No.LFRelative.Sequence
