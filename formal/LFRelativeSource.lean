import LFRelativeSignature

/- Read explicit LF signatures from the public source alone. Resolve
   names in one mixed telescope and preserve product visibility before
   passing the resulting terms to the independent sort checker. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)

namespace Syntax

-- Keep the outer parameter visibility of each name. Written applications
-- must match it, even when the argument is erased. The sort checker
-- separately verifies domains, saturation and the final result.
abbrev Parameters := List Bool
abbrev Globals := Std.HashMap String (Nat × Parameters)
abbrev Locals := List (String × Parameters)

structure Term where
  raw : Raw
  binders : List String := []
  params : Parameters := []
  pending : Parameters := []
  depth : Nat := 1
  nodes : Nat := 1

def lookup (g : Globals) (locals : Locals) (name : String) : Option Term := do
  if let some i := (locals.map Prod.fst).idxOf? name then
    return {raw := .var i, pending := (← locals[i]?).2}
  if name = "type" then return {raw := .universe}
  if let some b := builtinSymbols.lookup name then
    return {raw := b.head, pending := b.binders.map (· == "implicit")}
  let (i,args) ← g[name]?
  return {raw := .atom (i+3), pending := args}

private def applyArg (f x : Term) (hidden : Bool) : Option Term := do
  let expected :: tail := f.pending | failure
  guard (expected = hidden)
  let depth := max f.depth x.depth + 1
  let nodes := f.nodes + x.nodes + 1
  guard (depth ≤ 256 ∧ nodes ≤ 32768)
  return {raw := .app f.raw x.raw,binders := f.binders ++ x.binders,pending := tail,depth,nodes}

private def product (kind : String) (q : Grade) (n : Nat) (a b : Term) : Option Term := do
  let depth := max a.depth b.depth + n
  let nodes := n*(1+a.nodes) + b.nodes
  guard (depth ≤ 256 ∧ nodes ≤ 32768)
  if let .universe := a.raw then guard (q = .zero)
  let raw := (List.range n).foldr (fun i t =>
    Raw.pi q (if i = 0 then a.raw else Eliminators.lift i 0 a.raw) t) b.raw
  let binders := (List.replicate n (kind :: a.binders)).flatten ++ b.binders
  return {raw,binders,params := List.replicate n (kind == "implicit") ++ b.params,depth,nodes}

-- Use the public graph's exact numeral spelling and value bound.
-- Test length before parsing an arbitrary-precision natural.
def natural (token : String) : Option Nat := do
  guard (token.length ≤ 78)
  let n ← token.toNat?
  guard (token = toString n ∧ n < 2^256)
  return n

theorem natural_iff {token : String} {n : Nat} :
    natural token = some n ↔
      token.length ≤ 78 ∧ token.toNat? = some n ∧ token = toString n ∧ n < 2^256 := by
  simp [natural,guard,Option.bind_eq_some_iff]

#print axioms natural_iff

-- Sequence declarations allow lambda operands. Queries share their
-- bounded literal syntax. The original single-goal mode admits neither.
private inductive Position where
  | plain
  | sequence
  | query
  | operand (lambdas : Bool)

private def Position.argument : Position → Position
  | .plain => .plain
  | .sequence => .operand true
  | .query => .operand false
  | .operand b => .operand b

private def Position.numeric : Position → Bool
  | .operand _ => true
  | _ => false

private def Position.comparisons : Position → Bool
  | .sequence | .query | .operand true => true
  | _ => false

private def atom (pos : Position) (g : Globals) (locals : Locals)
    (nested : List String → Option (Term × List String)) :
    List String → Option (Term × List String)
  | "(" :: more => do
    let (t,")" :: tail) ← nested more | failure
    return (t,tail)
  | name :: tail => do
    if pos.numeric && name.front.isDigit then return ({raw := .num (← natural name)},tail)
    if let some t := lookup g locals name then return (t,tail)
    -- Only a query operand admits written arithmetic. Registration
    -- below the family head checks saturation and the scalar leaves.
    if let .operand false := pos then
      if name = "add" then return ({raw := .add, pending := [false,false]},tail)
      if name = "mul" then return ({raw := .mul, pending := [false,false]},tail)
    -- Resolve shadowing first. Comparison heads consume exactly two
    -- explicit slots and never enter the user declaration array.
    guard pos.comparisons
    let op ← match name with
      | "lt" => some Raw.lt
      | "ne" => some Raw.ne
      | _ => none
    return ({raw := op,pending := [false,false]},tail)
  | [] => none

private def application (pos : Position) (g : Globals) (locals : Locals)
    (nested arg : List String → Option (Term × List String)) (ts : List String) :
    Option (Term × List String) := do
  let (first,tail) ← atom pos g locals nested ts
  let mut current := first
  let mut rest := tail
  for _ in [:256] do
    match rest with
    | "{" :: more =>
      let (x,"}" :: after) ← arg more | failure
      current ← applyArg current x true
      rest := after
    | t :: _ =>
      if t != "(" && !LFSyntax.identifier t && !(pos.argument.numeric && t.front.isDigit) then break
      let (x,after) ← atom pos.argument g locals arg rest
      current ← applyArg current x false
      rest := after
    | [] => break
  return (current,rest)

private def implicitEnd : List String → Option (List String)
  | "," :: q :: tokens => some ("{" :: q :: tokens)
  | tail => LFSyntax.implicitTail tail

private def abstraction (names : List String) (body : Term) : Option Term := do
  let depth := body.depth + names.length
  let nodes := body.nodes + names.length
  guard (depth ≤ 256 ∧ nodes ≤ 32768)
  return {raw := names.foldr (fun _ b => Raw.lam b) body.raw,binders := body.binders,depth,nodes}

private def readExpr (g : Globals) (locals : Locals) : Nat → Position → List String → Option (Term × List String)
  | 0,_,_ => failure
  | n+1,pos,tokens => do
    if let .operand true := pos then
      let fields ← LFSyntax.lambdaBody tokens
      if let (names,"=>" :: rest) := fields.span LFSyntax.identifier then
        guard (!names.isEmpty && locals.length + names.length ≤ 256)
        -- Formation gets each grade from the expected product. The
        -- parameter itself has no written type, so it may be passed
        -- as a value but cannot head a further application.
        let scope := names.reverse.map (·,[])
        let (body,tail) ← readExpr g (scope ++ locals) n (.operand true) rest
        return (← abstraction names body,tail)
    let bind (tag : String) (q : Grade) (names fields : List String)
        (finish : List String → Option (List String)) := do
      guard (!names.isEmpty && locals.length + names.length ≤ 256 && names.all LFSyntax.identifier)
      let (domain,after) ← readExpr g locals n pos fields
      let tail ← finish after
      let scope := names.reverse.map (·,domain.params)
      let (body,rest) ← readExpr g (scope ++ locals) n pos tail
      return (← product tag q names.length domain body,rest)
    let tokens ← LFSyntax.telescope tokens
    if let "{" :: rest := tokens then
      let (q,slots) := LFSyntax.binderGrade rest
      let (names,":" :: fields) := slots.span LFSyntax.identifier | failure
      return ← bind "implicit" q names fields implicitEnd
    if let some (stop,q,names,fields) := LFSyntax.namedBinder tokens then
      return ← bind "pi" q names fields (LFSyntax.binderTail stop)
    let (dom,tail) ← application pos g locals (readExpr g locals n pos)
      (readExpr g locals n pos.argument) tokens
    let op :: more := tail | failure
    if op != "->" && op != "-o" then return (dom,tail)
    let q := if op == "-o" then Grade.one else
      match dom.raw with | .universe => .zero | _ => .many
    let (body,rest) ← readExpr g (("",dom.params)::locals) n pos more
    return (← product "arrow" q 1 dom body,rest)

-- The source scope fixes the name and its declared type. It does
-- not imply that the name has a known value for a decision.
def comparisonInput (rows : Array Entry) (stop : Nat) : Raw → Bool
  | .num n => decide (n < 2^256)
  | .atom (i+3) => decide (i < stop) && rows[i]?.map Entry.ty == some .nat
  | _ => false

theorem comparisonInput_iff {rows stop x} :
    comparisonInput rows stop x ↔ (∃ n, x = .num n ∧ n < 2^256) ∨
      ∃ i, x = .atom (i+3) ∧ i < stop ∧ rows[i]?.map Entry.ty = some .nat := by
  cases x with
  | atom i => rcases i with _|_|_|i <;> simp [comparisonInput]
  | _ => simp [comparisonInput]

#print axioms comparisonInput_iff

-- Each product binds one mixed de Bruijn slot, even when anonymous.
-- A lambda also shifts the scope but gives no written domain.
private def inputAt (rows : Array Entry) (stop : Nat) (locals : List Bool) : Raw → Bool
  | .var i => locals[i]?.getD false
  | x => comparisonInput rows stop x

private def scopedComparisons (rows : Array Entry) (stop : Nat) : List Bool → Raw → Bool
  | _,.lt | _,.ne => false
  | _,.app (.app (.app .lt _) _) _ | _,.app (.app (.app .ne _) _) _ => false
  | ls,.app (.app .lt a) b | ls,.app (.app .ne a) b =>
    inputAt rows stop ls a && inputAt rows stop ls b
  | ls,.pi _ a b =>
    scopedComparisons rows stop ls a && scopedComparisons rows stop ((a == .nat)::ls) b
  | ls,.lam t => scopedComparisons rows stop (false::ls) t
  | ls,.neg t | ls,.inj _ t | ls,.proj _ t => scopedComparisons rows stop ls t
  | ls,.app a b | ls,.both a b | ls,.pair a b | ls,.ann a b
  | ls,.cut a b | ls,.counter a b | ls,.unpack a b =>
    scopedComparisons rows stop ls a && scopedComparisons rows stop ls b
  | ls,.cases t a b =>
    scopedComparisons rows stop ls t && scopedComparisons rows stop ls a &&
      scopedComparisons rows stop ls b
  | _,_ => true

-- Check complete written types and graph roots. A comparison at
-- the root can still contain only declared naturals and literals.
def closedComparisons (rows : Array Entry) (stop : Nat) : Raw → Bool :=
  scopedComparisons rows stop []

def expression (rows : Array Entry) (g : Globals) (locals : Locals) (depth : Nat) (tokens : List String)
    (lambdas : Bool := false) : Option (Term × List String) := do
  let (t,rest) ← readExpr g locals depth (if lambdas then .sequence else .plain) tokens
  if lambdas then guard (closedComparisons rows rows.size t.raw)
  return (t,rest)

def query (g : Globals) (locals : Locals) (depth : Nat) (tokens : List String) :=
  readExpr g locals depth .query tokens

end Syntax

structure Context where
  decls : Array Entry := #[]
  names : Syntax.Globals := ∅
  budget : Nat := 32768

def Context.add (c : Context) (name : String) (t : Syntax.Term) : Context :=
  ⟨c.decls.push ⟨name,t.raw,t.binders⟩,
    c.names.insert name (c.decls.size,t.params),c.budget-t.nodes⟩

-- Check one complete statement at a time. The terminal goal uses the
-- same prefix checks as a declaration but never extends the signature.
def Context.row (c : Context) (name : String) (tokens : List String) (lambdas : Bool := false) :
    Option (Syntax.Term × List String) := do
  guard (LFSyntax.constantName name && c.names[name]?.isNone)
  let (fields,";" :: tail) := tokens.span (· != ";") | failure
  let (t,[";"]) ← Syntax.expression c.decls c.names [] 257 (fields ++ [";"]) lambdas | failure
  guard (t.nodes ≤ c.budget)
  return (t,tail)

def declarations : Nat → Context → List String → Option Source
  | _+1,c,"%synth" :: name :: ":" :: fields => do
    let (t,[]) ← c.row name fields | failure
    return ⟨c.decls.toList,name,t.raw,t.binders⟩
  | n+1,c,name :: ":" :: fields => do
    let (t,tail) ← c.row name fields
    declarations n (c.add name t) tail
  | _,_,_ => none

def parse (src : String) : Option Source := do
  guard (src.utf8ByteSize ≤ 262144)
  declarations 4097 {} (LFSyntax.tokens src)

-- The row records the lexical context at its own colon. In particular
-- a later declaration cannot fill a forward reference.
structure Written (c : Context) (name : String) (fields : List String) (t : Syntax.Term)
    (lambdas : Bool := false) : Prop where
  legal : LFSyntax.constantName name = true
  fresh : c.names[name]? = none
  line : ";" ∉ fields
  syntaxRead : Syntax.expression c.decls c.names [] 257 (fields ++ [";"]) lambdas = some (t,[";"])
  budget : t.nodes ≤ c.budget

theorem Written.closed {c name fields t} (h : Written c name fields t true) :
    Syntax.closedComparisons c.decls c.decls.size t.raw := by
  have hit := h.syntaxRead
  simp [Syntax.expression,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,closed,rfl,_⟩ := hit
  exact closed

#print axioms Written.closed

private theorem split_line (ts : List String) :
    let pair := ts.span (· != ";")
    ts = pair.1 ++ pair.2 ∧ ";" ∉ pair.1 := by
  suffices ∀ acc : List String, ";" ∉ acc →
      let pair := List.span.loop (· != ";") ts acc
      acc.reverse ++ ts = pair.1 ++ pair.2 ∧ ";" ∉ pair.1 by
    simpa [List.span] using this [] (by simp)
  induction ts with
  | nil => intro acc h; simp [List.span.loop,h]
  | cons x ts ih =>
    intro acc h
    by_cases eq : x = ";"
    · simp [List.span.loop,eq,h]
    · simpa [List.span.loop,show (x != ";") = true by simp [eq]] using ih (x::acc) (by simp [h,Ne.symm eq])

private theorem split_prefix (xs tail : List String) (h : ";" ∉ xs) :
    (xs ++ ";" :: tail).span (· != ";") = (xs,";" :: tail) := by
  suffices ∀ acc, List.span.loop (· != ";") (xs ++ ";" :: tail) acc =
      (acc.reverse ++ xs,";" :: tail) by
    simpa [List.span] using this []
  induction xs with
  | nil => simp [List.span.loop]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    intro acc
    simp [List.span.loop,show (x != ";") = true by simp [Ne.symm h.1],ih h.2]

variable {c : Context} {name : String} {fields tail : List String} {t : Syntax.Term}

theorem row_iff {lambdas : Bool} : c.row name fields lambdas = some (t,tail) ↔
    ∃ body, fields = body ++ ";" :: tail ∧ Written c name body t lambdas := by
  constructor
  · intro ok
    unfold Context.row at ok
    obtain ⟨_,fresh,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp [guard] at fresh
    split at ok
    · rename_i body rest atRow
      have spec := split_line fields
      rw [atRow] at spec
      obtain ⟨⟨term,more⟩,found,ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · simp [guard,Option.bind_eq_some_iff] at ok
        rename_i _ _ pair
        cases pair
        obtain ⟨budget,rfl,rfl⟩ := ok
        exact ⟨body,spec.1,fresh.1,Std.HashMap.getElem?_eq_none fresh.2,spec.2,found,budget⟩
      contradiction
    contradiction
  · rintro ⟨body,rfl,legal,fresh,line,read,budget⟩
    simp [Context.row,legal,fresh,split_prefix _ _ line,read,budget,guard]

inductive Ordered : Nat → Context → List String → Source → Prop where
  | goal {n c name body t} (row : Written c name body t) :
      Ordered (n+1) c ("%synth" :: name :: ":" :: (body ++ [";"]))
        ⟨c.decls.toList,name,t.raw,t.binders⟩
  | decl {n c name body t tail s} (row : Written c name body t)
      (next : Ordered n (c.add name t) tail s) :
      Ordered (n+1) c (name :: ":" :: (body ++ ";" :: tail)) s

variable {n : Nat} {s : Source}

theorem ordered_iff : declarations n c fields = some s ↔ Ordered n c fields s := by
  constructor
  · intro ok
    induction n,c,fields using declarations.induct with
    | case1 n c name fields =>
      rw [declarations.eq_1] at ok
      obtain ⟨⟨t,tail⟩,read,done⟩ := Option.bind_eq_some_iff.mp ok
      cases tail with
      | nil =>
        obtain ⟨_,rfl,row⟩ := row_iff.mp read
        cases done
        exact .goal row
      | cons => contradiction
    | case2 n c name fields notGoal ih =>
      rw [declarations.eq_2 _ _ _ _ notGoal] at ok
      obtain ⟨⟨t,tail⟩,read,next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,rfl,row⟩ := row_iff.mp read
      exact .decl row (ih _ _ next)
    | case3 _ _ _ notGoal notDecl =>
      rw [declarations.eq_3 _ _ _ notGoal notDecl] at ok
      contradiction
  · intro ok
    induction ok with
    | goal row =>
      rw [declarations.eq_1,row_iff.mpr ⟨_,rfl,row⟩]
      rfl
    | decl row _ ih =>
      have legal := row.legal
      rw [declarations.eq_2 _ _ _ _ (by rintro _ rfl _; contradiction),
        row_iff.mpr ⟨_,rfl,row⟩]
      exact ih

structure Parsed (src : String) (s : Source) : Prop where
  bounded : src.utf8ByteSize ≤ 262144
  ordered : Ordered 4097 {} (LFSyntax.tokens src) s

theorem parse_iff {src : String} : parse src = some s ↔ Parsed src s := by
  simp [parse,guard,Option.bind_eq_some_iff,ordered_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.bounded,h.ordered⟩⟩

#print axioms row_iff
#print axioms ordered_iff
#print axioms parse_iff

-- Relate the lookup index to physical declaration order in both
-- directions. A source name never denotes a graph position.
def Context.Indexed (c : Context) :=
  ∀ i x, c.names[x]?.map Prod.fst = some i ↔ c.decls[i]?.map Entry.name = some x

private theorem initial : Context.Indexed {} := by simp [Context.Indexed]

theorem Context.Indexed.add (ok : c.Indexed) (row : Written c name fields t) :
    (c.add name t).Indexed := by
  intro i x
  simp only [Context.add,Std.HashMap.getElem?_insert,beq_iff_eq,Array.getElem?_push]
  by_cases fresh : name = x
  · subst x
    have missing : c.decls[i]?.map Entry.name ≠ some name := by
      intro hit
      have prev := (ok i name).mpr hit
      rw [row.fresh] at prev
      contradiction
    by_cases h : i = c.decls.size <;> simp [h,missing,Ne.symm]
  · by_cases h : i = c.decls.size
    · subst i
      simpa [fresh] using ok c.decls.size x
    · simpa [h,fresh] using ok i x

theorem Ordered.target (ok : Ordered n c fields s) (indexed : c.Indexed) :
    ∃ before body last t, fields = before ++ "%synth" :: s.name :: ":" :: (body ++ [";"]) ∧
      last.decls.toList = s.decls ∧ last.Indexed ∧ Written last s.name body t ∧
      t.raw = s.goal ∧ t.binders = s.binders ∧ s.decls.length < c.decls.size+n := by
  induction ok with
  | goal row => exact ⟨[],_,_,_,rfl,rfl,indexed,row,rfl,rfl,by simp⟩
  | @decl n c x xs t ts s row _ ih =>
    obtain ⟨before,body,last,a,eq,decls,scope,found,raw,tags,lt⟩ := ih (indexed.add row)
    refine ⟨x :: ":" :: (xs ++ ";" :: before),body,last,a,by simp [eq],
      decls,scope,found,raw,tags,?_⟩
    simp only [Context.add,Array.size_push] at lt
    omega

variable {src : String}

theorem Parsed.goal (ok : Parsed src s) :
    ∃ before body last t, LFSyntax.tokens src =
        before ++ "%synth" :: s.name :: ":" :: (body ++ [";"]) ∧
      last.decls.toList = s.decls ∧ last.Indexed ∧ Written last s.name body t ∧
      t.raw = s.goal ∧ t.binders = s.binders ∧ s.decls.length ≤ 4096 :=
  by simpa [Nat.lt_succ_iff] using ok.ordered.target initial

theorem Parsed.names (ok : Parsed src s) :
    (s.name :: s.decls.map Entry.name).Nodup := by
  obtain ⟨_,_,last,_,_,decls,scope,row,_⟩ := ok.goal
  rw [← decls,List.nodup_cons]
  have hit {i : Nat} {x : String} (mem : (last.decls.toList.map Entry.name)[i]? = some x) :
      last.names[x]?.map Prod.fst = some i := by
    rw [List.getElem?_map,Array.getElem?_toList] at mem
    exact (scope i x).mpr mem
  constructor
  · intro present
    obtain ⟨_,h⟩ := List.mem_iff_getElem?.mp present
    have found := hit h
    rw [row.fresh] at found
    contradiction
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have x := hit (List.getElem?_eq_getElem hi)
    have y := hit (List.getElem?_eq_getElem hj)
    rw [eq] at x
    exact (Nat.ne_of_lt lt) (Option.some.inj (x.symm.trans y))

private theorem extends_decls (ok : Ordered n c fields s) :
    ∃ rest, s.decls = c.decls.toList ++ rest := by
  induction ok with
  | goal => exact ⟨[],by simp⟩
  | decl _ _ ih =>
    obtain ⟨rest,eq⟩ := ih
    simp only [Context.add,Array.toList_push,List.append_assoc,List.singleton_append] at eq
    exact ⟨_,eq⟩

-- Each object type and its visibility trace are read under exactly
-- the earlier entries, including declarations unused by the proof.
private theorem locate (ok : Ordered n c fields s) (indexed : c.Indexed)
    {i : Nat} {d : Entry} (entry : s.decls[i]? = some d) (before : c.decls.size ≤ i) :
    ∃ prior body tail scope t, fields = prior ++ d.name :: ":" :: (body ++ ";" :: tail) ∧
      scope.decls.toList = s.decls.take i ∧ scope.Indexed ∧ Written scope d.name body t ∧
      t.raw = d.ty ∧ t.binders = d.binders := by
  induction ok with
  | @goal n c name body t row =>
    simp [Array.getElem?_eq_none before] at entry
  | @decl n c name body t tail s row next ih =>
    by_cases here : i = c.decls.size
    · subst i
      obtain ⟨rest,eq⟩ := extends_decls next
      simp only [Context.add,Array.toList_push,List.append_assoc,List.singleton_append] at eq
      rw [eq,← Array.length_toList,List.getElem?_append_right (Nat.le_refl _)] at entry
      simp at entry
      subst d
      exact ⟨[],body,tail,c,t,rfl,by rw [eq,← Array.length_toList,List.take_left],
        indexed,row,rfl,rfl⟩
    have lt : (c.add name t).decls.size ≤ i := by simp [Context.add]; omega
    obtain ⟨p,b,ts,a,w,eq,exact⟩ := ih (indexed.add row) entry lt
    exact ⟨name :: ":" :: (body ++ ";" :: p),b,ts,a,w,by simp [eq],exact⟩

theorem Parsed.declaration (ok : Parsed src s) {i : Nat} {d : Entry} (entry : s.decls[i]? = some d) :
    ∃ prior body tail scope t, LFSyntax.tokens src = prior ++ d.name :: ":" :: (body ++ ";" :: tail) ∧
      scope.decls.toList = s.decls.take i ∧ scope.Indexed ∧ Written scope d.name body t ∧
      t.raw = d.ty ∧ t.binders = d.binders :=
  locate ok.ordered initial entry (Nat.zero_le _)

#print axioms Context.Indexed.add
#print axioms Parsed.goal
#print axioms Parsed.names
#print axioms Parsed.declaration

open Syntax

-- A nearer binder wins even over a primitive. Anonymous arrows add
-- unnamed positions to this same telescope.
theorem Syntax.nearest (g : Globals) (left right : Locals) (params : Parameters)
    (clear : name ∉ left.map Prod.fst) :
    lookup g (left ++ (name,params)::right) name =
      some {raw := .var left.length,pending := params} := by
  have index : ((left ++ (name,params)::right).map Prod.fst).idxOf? name = some left.length := by
    induction left with
    | nil => simp [List.idxOf?_cons]
    | cons p left ih =>
      rw [List.map_cons,List.mem_cons,not_or] at clear
      rw [List.cons_append,List.map_cons,List.idxOf?_cons,if_neg (by simpa using Ne.symm clear.1),
        ih clear.2]
      rfl
  rw [lookup,index]
  simp

theorem Context.Indexed.global (ok : c.Indexed) (locals : Locals)
    (free : name ∉ locals.map Prod.fst) (legal : LFSyntax.constantName name) (i : Nat) :
    (lookup c.names locals name).map Term.raw = some (.atom (i+3)) ↔
      c.decls[i]?.map Entry.name = some name := by
  have primitive : builtinSymbols.lookup name = none := by
    have diff (x : String) (bad : LFSyntax.constantName x = false) : (name == x) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      rw [bad] at legal; contradiction
    simp [builtinSymbols,List.lookup,diff "nat" (by decide),diff "int" (by decide),
      diff "void" (by decide),diff "of_nat" (by decide)]
  have key : name ≠ "type" := by rintro rfl; contradiction
  rw [← ok,Syntax.lookup,List.idxOf?_eq_none_iff.mpr free]
  cases entry : c.names[name]? <;> simp [key,primitive]

#print axioms Syntax.nearest
#print axioms Context.Indexed.global

-- The second shared domain shifts past its first sibling. Both of
-- those fields also shift the index in the codomain.
#guard Id.run do
  let some s := parse "a : type\np : a -> type\n%synth use : {0 x : a} -> (1 u v : p x) -> p x"
    | return false
  let p := fun i => Raw.app (.atom 4) (.var i)
  return s.name == "use" && s.binders == ["implicit","pi","pi"] &&
    s.goal == .pi .zero (.atom 3) (.pi .one (p 0) (.pi .one (p 1) (p 2)))

-- A braced group has the same grades and names as a named product.
-- The comma inside the braces starts a new implicit group.
#guard Id.run do
  let head := "a : type\np : a -> a -> type\n%synth go : "
  let some s := parse (head ++ "{0 f : a, w d : a, 1 x : a}. p w d") | return false
  let some e := parse (head ++ "0 f : a, w d : a, 1 x : a. p w d") | return false
  let some t := parse (head ++ "{w : a} -> {y : a} -> p w y") | return false
  return s.goal == e.goal && s.binders == List.replicate 4 "implicit" &&
    t.goal == .pi .many (.atom 3) (.pi .many (.atom 3)
      (.app (.app (.atom 4) (.var 1)) (.var 0))) &&
    (parse (head ++ "{2 x : a}. a")).isNone

-- A local can shadow a primitive. An anonymous arrow still occupies
-- a lexical slot even though no source name can select it.
#guard Id.run do
  let some s := parse "a : type\np : a -> type\n%synth use : 0 int : a. a -o p int"
    | return false
  return s.binders == ["pi","arrow"] &&
    s.goal == .pi .zero (.atom 3) (.pi .one (.atom 3) (.app (.atom 4) (.var 1)))

#guard Id.run do
  let header := "a : type\np : {0 x : a} -> type\n"
  return (parse (header ++ "%synth use : (0 x : a) -> p {x}")).isSome &&
    (parse (header ++ "%synth use : (0 x : a) -> p x")).isNone &&
    (parse (header ++ "%synth use : (0 x : a) -> p {missing}")).isNone

#guard ["x : y\ny : type\n%synth go : y", "x : x\n%synth go : nat",
  "a : type\na : type\n%synth go : a", "a : type\n%synth a : a",
  "%synth go : nat\nx : type", "%synth go : nat\n%synth next : nat",
  "of_nat : type\n%synth go : nat", "%synth go : (1 p : type) -> p",
  "x : type = nat\n%synth go : x", "%synth go : Missing"].all fun src => (parse src).isNone

end No.LFRelative
