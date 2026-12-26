import ScalarNames

/- Layout for the single transparent natural family. The ordinary
   scanner remains the source of physical tokens. Only this reader
   introduces virtual boundaries for arithmetic helper definitions. -/
namespace No.LocalLayout
structure Binding where
  name : String
  args : List String
  body : List String
  typed : Bool := false
  published : Bool := false
  deriving DecidableEq, Repr

structure Body where
  bindings : List Binding
  main : List String
  goal : List String
  deriving DecidableEq, Repr

open LFSyntax (identifier)
open LFSyntax.Layout (lines space indent)

-- One aligned list per local group. Delimiters shield a continuation
-- from the outer column. A let may itself start inside parentheses.
private structure Frame where
  column : Nat
  depth : Nat
  trailing : Bool

private structure State where
  top : Nat
  depth : Nat := 0
  pending : Option Bool := none
  stack : List Frame := []
  out : Array String := #[]

private def State.column (s : State) :=
  (s.stack.head?.map Frame.column).getD s.top

private def State.close (s : State) : State :=
  {s with stack := s.stack.tail, out := (s.out.push ";").push "<close>"}

private def before (s : State) (word : String) (col : Nat) (newline : Bool) :
    Option State := do
  if let some trailing := s.pending then
    guard (s.column < col && identifier word && word.front.isLower)
    return {s with pending := none, stack := ⟨col,s.depth,trailing⟩ :: s.stack}
  if word == "in" then
    let f :: _ := s.stack | failure
    guard (!f.trailing && f.depth == s.depth)
    return s.close
  if !newline || s.out.isEmpty then return s
  if let f :: _ := s.stack then
    if f.depth < s.depth then return s
    if col < f.column then
      -- A trailing where must finish the entire family equation.
      guard (f.trailing && col == s.top)
      return {s.close with out := s.close.out.push ";"}
  else if s.depth > 0 then return s
  guard (s.column ≤ col)
  return if col = s.column then {s with out := s.out.push ";"} else s

private def token (s : State) (word : String) (col : Nat) (newline : Bool) :
    Option State := do
  let s ← before s word col newline
  let s := {s with out := s.out.push word}
  match word with
  | "(" => return {s with depth := s.depth+1}
  | ")" =>
    guard ((s.stack.head?.map Frame.depth).getD 0 < s.depth)
    return {s with depth := s.depth-1}
  | "let" => return {s with pending := some false}
  | "where" =>
    guard (s.stack.isEmpty && s.depth == 0)
    return {s with pending := some true}
  | _ => return s

-- Use the same LF words, comments and tab stops as LFSyntax.tokens.
-- Retain columns within a line for an inline first local declaration.
private def line (prior : Option State) (chars : List Char) : Option (Option State) := do
  let mut tail := chars.dropWhile space
  if tail.isEmpty || tail.head? == some '#' then return prior
  let words := LFSyntax.Lexer.scan tail "" [] false
  guard (!words.isEmpty)
  let mut col := indent chars
  let mut st := prior.getD {top := col}
  let mut newline := true
  for word in words do
    let written := LFSyntax.Lexer.spelling word tail
    guard (written.data.isPrefixOf tail)
    st ← token st word col newline
    let rest := tail.drop written.length
    col := indent rest (col + written.length)
    tail := rest.dropWhile space
    newline := false
  guard (tail.isEmpty || tail.head? == some '#')
  return some st

private def localTokens (src : String) : Option (List String) := do
  let some s ← (lines src.data).foldlM line none | failure
  guard (s.depth == 0 && s.pending.isNone)
  match s.stack with
  | [] => return (s.out.push ";").toList
  | [f] => guard f.trailing; return (s.close.out.push ";").toList
  | _ => failure

def tokens (src : String) : List String :=
  let ordinary := LFSyntax.tokens src
  if ordinary.contains "let" || ordinary.contains "where" || ordinary.contains "in" then
    (localTokens src).getD ["<invalid>"]
  else ordinary

#guard tokens "f : A⊸A = let x = y in x" ==
  ["f",":","A","-o","A","=","let","x","=","y",";","<close>","in","x",";"]

theorem unchanged {src : String} (noLet : "let" ∉ LFSyntax.tokens src)
    (noWhere : "where" ∉ LFSyntax.tokens src) (noIn : "in" ∉ LFSyntax.tokens src) :
    tokens src = LFSyntax.tokens src := by
  simp [tokens,noLet,noWhere,noIn]

-- Keep the whole token slice of each RHS. Separators inside a nested
-- let belong to that let and must reach its own declaration reader.
private def boundary (xs : List String) : Option Nat := do
  let mut n := 0
  let mut level := 0
  for t in xs do
    if level == 0 then
      if t == ";" || t == "where" then break
      guard (t != "=" && t != "=>" && t != "<close>")
    if t == "let" then level := level+1
    if t == "<close>" then level := level-1
    n := n+1
  guard (0 < n && level == 0)
  return n

private def sectionOf (xs : List String) : Option (List String × List String) := do
  let n ← boundary xs
  return (xs.take n,xs.drop n)

private theorem section_exact {xs front rest}
    (ok : sectionOf xs = some (front,rest)) : xs = front ++ rest := by
  obtain ⟨n,_,result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
  exact (List.take_append_drop ..).symm

-- A typed helper has a telescope nat -> ... -> nat. For arity zero,
-- either adjacent or inline syntax binds the value with no lambda.
private def typedBody (name : String) (xs : List String) :
    Option (List String × List String) := do
  let mut arity := 0
  let mut rest := xs
  for _ in xs do
    let "nat" :: "->" :: more := rest | break
    arity := arity+1
    rest := more
  let "nat" :: tail := rest | failure
  if arity > 0 then return ← LFSyntax.familyBody name arity tail
  match tail with
  | "=" :: rhs => return ([],rhs)
  | ";" :: other :: "=" :: rhs => guard (other = name); return ([],rhs)
  | _ => failure

-- Called immediately after either keyword. Leave the 'in' on the
-- input for the let reader. The semantic pass processes every binding,
-- including unused definitions and forward references.
def group (xs : List String) (trailing := false) : Option (List Binding × List String) := do
  let mut rest := xs
  let mut names : Std.HashSet String := {}
  let mut defs := #[]
  for _ in xs do
    -- The modifier applies only to the leading declaration. A local
    -- actually named public can still be written as public = rhs.
    let marked := match rest with
      | "public" :: name :: _ => identifier name
      | _ => false
    guard (!marked || trailing)
    let name :: sep :: tail := (if marked then rest.tail else rest) | failure
    guard (identifier name && name.front.isLower && !names.contains name)
    names := names.insert name
    let (args,rhs) ← match sep with
      | ":" => typedBody name tail
      | "=" => some ([],tail)
      | _ => none
    guard (!marked || args.isEmpty)
    let (value,";" :: more) ← sectionOf rhs | failure
    defs := defs.push {name,args,body := value,typed := sep == ":",published := marked : Binding}
    if let "<close>" :: after := more then return (defs.toList,after)
    rest := more
  failure

-- Called on the body left by familyBody. The sole trailing where
-- belongs to the equation, outside any explicit RHS lambdas.
private def trailing (tail : List String) : Option (List Binding × List String) :=
  match tail with
  | "where" :: more => group more true
  | _ => some ([],tail)

def body (xs : List String) : Option Body := do
  let (main,tail) ← sectionOf xs
  let (bindings,endOfBody) ← trailing tail
  let ";" :: goal := endOfBody | failure
  guard (goal.head? == some "%query" && goal.getLast? == some ";")
  return {bindings,main,goal}

-- A successful read consumes the whole main expression and, when
-- present, one complete trailing group before the original query.
theorem body_exact {xs b} (ok : body xs = some b) :
    b.goal.head? = some "%query" ∧ b.goal.getLast? = some ";" ∧
    ((b.bindings = [] ∧ xs = b.main ++ ";" :: b.goal) ∨
      ∃ tail, xs = b.main ++ "where" :: tail ∧
        group tail true = some (b.bindings,";" :: b.goal)) := by
  obtain ⟨⟨main,tail⟩,seg,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨defs,rest⟩,decls,more⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at more
  split at more <;> try contradiction
  obtain ⟨_,check,yes⟩ := Option.bind_eq_some_iff.mp more
  simp [guard] at check
  obtain rfl := Option.some.inj yes
  refine ⟨check.1,check.2,?_⟩
  unfold trailing at decls
  split at decls
  · exact .inr ⟨_,section_exact seg,decls⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj decls)
    exact .inl ⟨rfl,section_exact seg⟩

-- Group delimiters are virtual. Tabs align at eight columns and a
-- continuation inside parentheses may start left of the local name.
#guard tokens "let\n\tx = add (mul a\n1) b # first\n        y = x\nin y" ==
  ["let","x","=","add","(","mul","a","1",")","b",";",
    "y","=","x",";","<close>","in","y",";"]

#guard Id.run do
  let src := "p : nat -> type
p x = let t = f x 1 in lt t maximum
  where
    maximum : nat
    maximum = let n = 2 in add n n
    f : nat -> nat -> nat
    f a b = add a b
    offset = 1
%query p _"
  let some parts := body ((tokens src).drop 9) | return false
  return parts.main == ["let","t","=","f","x","1",";","<close>","in","lt","t","maximum"] &&
    parts.goal == ["%query","p","_",";"] &&
    parts.bindings == [
      ⟨"maximum",[],["let","n","=","2",";","<close>","in","add","n","n"],true,false⟩,
      ⟨"f",["a","b"],["add","a","b"],true,false⟩,
      ⟨"offset",[],["1"],false,false⟩]

#guard ["let x = 1", "let\nx = 1 in x", "let x = 1\n  y = 2 in y",
        "let (x = 1 in x)", "let x = (1 in x)", "let x = 1; in x",
        "let x = 1 <close> in x"].all fun src => (tokens src).contains "<invalid>"

#guard ["x =", "X = 1", "x : int = 1", "x : nat", "x a = a", "x = a => a",
        "x : nat\n  y = 1", "x = 1\n  x = 2", "x : nat -> nat -> nat\n  x a a = a"].all
  fun entry => (group ((tokens ("let\n  " ++ entry ++ "\nin x")).drop 1)).isNone

#print axioms unchanged
#print axioms body_exact
end No.LocalLayout
