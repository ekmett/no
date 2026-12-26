import Kernel

/- Shared layout for the LF fragments. The parsers consume virtual
   entry boundaries after aligned declarations and constructors, and
   at end of input. -/
namespace No.LFSyntax

namespace Lexer

def part (c : Char) := c.isAlphanum || c == '_' || c == '\''

def flush (word : String) (out : List String) :=
  if word.isEmpty then out else word :: out

abbrev marks := "(){}:=&+-*,.Πλ[]"

-- Punctuation terminates a word even without whitespace. Each arrow is
-- one token. A space or comment inside it must not join its two halves.
def scan : List Char → String → List String → Bool → optParam String marks → List String
  | [],word,out,_,_ => (flush word out).reverse
  | c::cs,_,out,true,allowed => scan cs "" out (c != '\n') allowed
  | c::cs,word,out,false,allowed =>
    if part c then scan cs (word.push c) out false allowed
    else
      let done := flush word out
      match c, _h : cs with
      | '#',_ => scan cs "" done true allowed
      | '-', '>'::rest => scan rest "" ("->"::done) false allowed
      | '-', 'o'::rest => scan rest "" ("-o"::done) false allowed
      | '⊸', _ => scan cs "" ("-o"::done) false allowed
      | '=', '>'::rest => scan rest "" ("=>"::done) false allowed
      | '%',_ =>
        if done.isEmpty || done.head? == some "where" then
          scan cs "%" done false allowed
        else []
      | _,_ =>
        if c.isWhitespace || c.toNat == 12 then scan cs "" done false allowed
        else if allowed.contains c then scan cs "" (String.singleton c::done) false allowed
        else []

termination_by xs _ _ _ _ => xs.length
decreasing_by all_goals subst_vars; simp_wf <;> omega

-- Readers that track physical columns or adjacent names must advance
-- over the spelling in the source, even for a normalized token.
def spelling (token : String) (chars : List Char) :=
  if token == "-o" && chars.head? == some '⊸' then "⊸" else token

theorem linear_arrow (cs : List Char) (word : String) (out : List String) (allowed : String) :
    scan ('⊸' :: cs) word out false allowed =
      scan ('-' :: 'o' :: cs) word out false allowed := by
  rw [scan,scan]
  rfl

#print axioms linear_arrow
end Lexer
open Lexer

def identifier (s : String) : Bool :=
  !s.isEmpty && (s.front.isAlpha || s.front == '_') && s.toList.all part &&
    !["type","not","inl","inr","case","cases","cut","fst","snd",
      "counter","unpack","decide","let","in","where"].contains s

-- At a lambda position the optional marker commits to a nonempty
-- binder group. Case arms have their own pattern grammar.
def lambdaBody : List String → Option (List String)
  | "λ" :: ts => do
    let (xs,"=>" :: _ :: _) := ts.span identifier | failure
    guard (!xs.isEmpty)
    return ts
  | ts => some ts

theorem lambdaBody_eq {ts body : List String} (ok : lambdaBody ts = some body) :
    ts = body ∨ ts = "λ" :: body := by
  unfold lambdaBody at ok
  split at ok
  · split at ok <;> try contradiction
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp ok
    cases hit
    exact .inr rfl
  · cases ok
    exact .inl rfl

#print axioms lambdaBody_eq

-- Kernel.primitives and units.no occupy the initial global scope.
def constantName (s : String) : Bool :=
  identifier s && s.front.isLower &&
    !["nat","int","void","add","mul","ne","lt","of_nat","int_add","int_mul",
      "sub","int_ne","int_lt","top","bot","unit","absurd","contradict","toTop",
      "runBot"].contains s

def variableName (s : String) : Bool := s == "_" || (s.front.isUpper && identifier s)

-- Adjacent names share their grade and domain.
private def names : Nat → List String → Option (List String × List String)
  | n+1, x :: rest => do
    guard (identifier x)
    if let ":" :: tail := rest then return ([x],tail)
    let (xs,tail) ← names n rest
    return (x::xs,tail)
  | _, _ => none

-- Count open telescopes in each delimiter frame. A comma marks a
-- sibling group in the same telescope. Nested function domains must
-- consume their own periods first. An arrow never ends an open group.
private def period (tail : List String) : Bool := Id.run do
  let mut frames := []
  let mut pending := 1
  let mut sibling := false
  let mut rest := tail
  for t in tail do
    rest := rest.tail
    match t with
    | ";" | "<dedent>" | "=" => return false
    | "(" | "{" | "[" | "<" =>
      frames := (pending,sibling) :: frames
      pending := 0
      sibling := false
    | ")" | "}" | "]" | ">" =>
      let (outer,group) :: stack := frames | return false
      frames := stack
      -- A braced annotation can start an open telescope. A braced
      -- argument like f {x} cannot absorb the outer period.
      if t == "}" && pending > 0 && rest.head?.any (fun u => u == "." || u == ",") then
        pending := if group then outer else outer+1
        sibling := false
      else
        pending := outer
        sibling := group
    | ":" =>
      if !sibling then pending := pending+1
      sibling := false
    | "," => sibling := pending > 0
    | "." =>
      if pending > 0 then
        pending := pending-1
        if pending == 0 && frames.isEmpty then return true
      sibling := false
    | _ => pure ()
  return false

inductive BinderEnd where
  | period
  | arrow
  deriving DecidableEq, Repr

-- Named and typed implicit groups share this prefix. In particular,
-- an initial w belongs to the names, just like any other identifier.
def binderGrade : List String → Kernel.Grade × List String
  | "0" :: xs => (.zero,xs)
  | "1" :: xs => (.one,xs)
  | xs => (.many,xs)

-- A parenthesized open product (x : A. B) is an ordinary grouped
-- expression. Only (x : A) -> B consumes its opening parenthesis here.
def namedBinder (input : List String) :
    Option (BinderEnd × Kernel.Grade × List String × List String) := do
  let (stop,rest) := match input with
    | "(" :: xs => (BinderEnd.arrow,xs)
    | xs => (.period,xs)
  let (q,fields) := binderGrade rest
  let (slots,tail) ← names 256 fields
  guard (period tail = decide (stop = .period))
  return (stop,q,slots,tail)

def BinderEnd.close : BinderEnd → List String → Option (List String)
  | .arrow, ")" :: "->" :: body => some body
  | .period, "." :: body => some body
  | _, _ => none

-- The standalone implicit arrow {0 x : A} -> B may start a new
-- product. After a comma only another group of the same telescope
-- is legal, so a braced sibling must lead to a comma or a period.
private def implicitGroup (xs : List String) : Bool := Id.run do
  let mut rest := xs
  let mut depth := 0
  for t in xs do
    rest := rest.tail
    if t == ";" then return false
    if t == "{" then depth := depth+1
    if t == "}" then
      depth := depth-1
      if depth == 0 then return rest.head?.any (fun u => u == "." || u == ",")
  return false

-- Only the start of a dotted telescope admits Π. The normal binder
-- readers still check every name, sibling group, domain and delimiter.
def telescope : List String → Option (List String)
  | "Π" :: fields => do
    if fields.head? == some "{" then guard (implicitGroup fields)
    else
      let (.period,_,_,_) ← namedBinder fields | failure
      pure ()
    return fields
  | fields => some fields

def binderTail (stop : BinderEnd) : List String → Option (List String)
  | "," :: fields => do
    if fields.head? == some "{" then
      guard (stop = .period && implicitGroup fields)
      return fields
    let next := if stop = .arrow then "(" :: fields else fields
    let (ending,_,_,_) ← namedBinder next
    guard (ending = stop)
    return next
  | tail => stop.close tail

-- A comma before the closing brace keeps the next group implicit.
-- Resume at the same binder reader to check the next grade and domain
-- in the extended scope. A comma after the brace stays outside.
def implicitTail : List String → Option (List String)
  | "," :: "0" :: fields => some ("{" :: "0" :: fields)
  | "}" :: "->" :: tail => some tail
  | "}" :: rest => binderTail .period rest
  | _ => none

-- A restricted domain reader can still accept ordinary grouping.
def grouped {A : Type} (read : List String → Option (A × List String)) :
    Nat → List String → Option (A × List String)
  | 0,_ => none
  | n+1,"(" :: xs => do
    let (a,")" :: rest) ← grouped read n xs | failure
    return (a,rest)
  | _+1,xs => read xs

def natDomain (xs : List String) : Option (List String) := do
  let (_,tail) ← grouped (fun
    | "nat" :: rest => some ((),rest)
    | _ => none) 256 xs
  return tail

-- The virtual delimiters cannot come from the ordinary scanner.
namespace Layout

inductive Piece where
  | line (text : List Char)
  | stop
  | close
  | arms
  | arm
  | endCase

def read (allowed : String) : Piece → List String
  | .stop => [";"]
  | .close => ["<dedent>"]
  | .arms => ["<arms>"]
  | .arm => ["<arm>"]
  | .endCase => ["<endcase>"]
  | .line cs =>
    match scan cs "" [] false allowed with
    | [] => ["<invalid>"]
    | ts => ts

def lines (cs : List Char) : List (List Char) :=
  cs.foldr (fun c tail => if c = '\n' then [] :: tail
    else (c :: tail.headD []) :: tail.tail) [[]]

def space (c : Char) := c.isWhitespace || c.toNat == 12

def advance (column : Nat) (c : Char) :=
  if c == '\t' then (column / 8 + 1) * 8 else column + 1

def indent (cs : List Char) (start := 0) :=
  (cs.takeWhile space).foldl advance start

-- Recognize only a terminal case over one name in an equation.
-- The head can span continued lines. In particular, "case of of" uses
-- the first "of" as the subject and the second as a layout keyword.
inductive FieldHead where
  | lhs | rhs | subject | keyword | pending | other
  | lambda | binders | motive | motiveEnd | colon | item | qualifiedEnd

private def fieldToken : FieldHead → String → FieldHead
  | .lhs, "=" => .rhs
  | .lhs, _ => .lhs
  | .rhs, "case" => .subject
  | .subject, x => if identifier x then .keyword else .other
  | .keyword, "of" => .pending
  | _, _ => .other

-- Ordinary equations may start with a lambda group and may name
-- a return family. Look for contextual keywords only after their
-- operands. ModuleSource checks the adjacency of qualified names.
private def declarationToken : FieldHead → String → FieldHead
  | .rhs, "case" => .subject
  | .rhs, "λ" => .lambda
  | .binders, "=>" => .rhs
  | .rhs, x | .lambda, x | .binders, x => if identifier x then .binders else .other
  | .keyword, "return" => .motive
  | .motive, x => if identifier x then .motiveEnd else .other
  | .motiveEnd, ":" => .colon
  | .colon, ":" => .item
  | .item, x => if identifier x then .qualifiedEnd else .other
  | .motiveEnd, "of" | .qualifiedEnd, "of" => .pending
  | head, token => fieldToken head token

inductive Block where
  | plain
  | header (typed instances : Bool)
  | waiting (instances : Bool)
  | ctors (column : Nat)
  | field (column : Nat) (head : FieldHead)
  | branches (member arm : Nat)

structure State where
  top : Nat
  block : Block
  rev : List Piece
  depth : Nat := 0

-- Only whole punctuation tokens affect grouping. An arrow ends in a
-- greater-than sign but cannot close an additive bundle.
private def groupDepth (n : Nat) (ts : List String) :=
  ts.foldl (fun k t =>
    match t with
    | "(" | "{" | "[" | "<" => k+1
    | ")" | "}" | "]" | ">" => k-1
    | _ => k) n

private def depth (n : Nat) (cs : List Char) :=
  groupDepth n (scan cs "" [] false (marks ++ "<>"))

private def field (st : State) (col : Nat) (head : FieldHead) (cs : List Char) : State :=
  let ts := scan cs "" [] false (marks ++ "<>")
  -- Instance fields always start to the right of the top column.
  let consume := if col == st.top then declarationToken else fieldToken
  { st with
    block := .field col (ts.foldl consume head), rev := .line cs :: st.rev,
    depth := groupDepth st.depth ts }

def finish (st : State) : List Piece :=
  match st.block with
  | .field _ .pending => [.line []]
  | .branches k _ =>
    let done := .stop :: .endCase :: st.rev
    if k == st.top then done else .stop :: .close :: done
  | .field k _ => if k == st.top then .stop :: st.rev else .stop :: .close :: .stop :: st.rev
  | .ctors _ => .stop :: .close :: .stop :: st.rev
  | _ => .stop :: st.rev

-- Constructors and methods share the layout introduced by "where".
-- The first member can follow the keyword on the same line.
private def first (st : State) (instances : Bool) (col : Nat) (cs : List Char) : Option State := do
  guard (st.top < col)
  if instances then return field st col .lhs cs
  return { st with block := .ctors col, rev := .line cs :: st.rev, depth := depth 0 cs }

private def header (st : State) (typed instances : Bool) (col : Nat) (cs : List Char) : Option State := do
  let mut seenColon := typed
  let mut column := col
  let mut prev := false
  let mut before := []
  let mut tail := cs
  for c in cs do
    if c == '#' then break
    if c == ':' then seenColon := true
    if seenColon && !prev && "where".data.isPrefixOf tail && !(tail[5]?.any part) then
      let more := tail.drop 5
      let line := before.reverse ++ "where".data
      let pending := { st with block := .waiting instances, rev := .line line :: st.rev }
      let body := more.dropWhile space
      if body.isEmpty || body.head? == some '#' then return pending
      return ← first pending instances (indent more (column+5)) body
    column := advance column c
    prev := part c
    before := c :: before
    tail := tail.tail
  return { st with block := .header seenColon instances, rev := .line cs :: st.rev, depth := depth st.depth cs }

def start (col : Nat) (cs : List Char) (rev : List Piece) (ordinary := false) : Option State :=
  if "%data".data.isPrefixOf cs then header ⟨col,.header false false,rev,0⟩ false false col cs
  else if "%class".data.isPrefixOf cs || "%instance".data.isPrefixOf cs then
    let instances := "%instance".data.isPrefixOf cs
    header ⟨col,.header true instances,rev,0⟩ true instances col cs
  else if ordinary && cs.head? != some '%' then some (field ⟨col,.plain,rev,0⟩ col .lhs cs)
  else some ⟨col,.plain,.line cs :: rev,depth 0 cs⟩

def step (prior : Option State) (cs : List Char) (ordinary := false) : Option (Option State) := do
  let body := cs.dropWhile space
  if body.isEmpty || body.head? == some '#' then return prior
  let col := indent cs
  let some st := prior | return some (← start col body [] ordinary)
  -- A new directive cannot be an operand inside a group.
  if body.head? != some '%' && st.depth > 0 then
    -- A continued signature can end and introduce its body here.
    if let .field k head := st.block then
      if k == st.top then return some (field st k head body)
    return some { st with rev := .line body :: st.rev, depth := depth st.depth body }
  guard (st.top ≤ col)
  if st.top = col then return some (← start col body (finish st) ordinary)
  match st.block with
  | .plain => return some { st with rev := .line body :: st.rev, depth := depth 0 body }
  | .header typed instances => return some (← header st typed instances col body)
  | .waiting instances => return some (← first st instances col body)
  -- As in Rust, the opening arm must start to the right of the member.
  -- Its column need not exceed the column of a continued case head.
  | .field k .pending =>
    guard (k < col)
    return some { st with
      block := .branches k col, rev := .line body :: .arms :: st.rev,
      depth := depth 0 body }
  | .field k head =>
    guard (k ≤ col)
    if col = k then return some (field {st with rev := .stop :: st.rev} k .lhs body)
    return some (field st k head body)
  -- A terminal case can dedent to the next field or declaration.
  -- A more deeply indented line continues the current arm.
  | .branches k arm =>
    if col = k then
      return some (field {st with rev := .stop :: .endCase :: st.rev} k .lhs body)
    guard (arm ≤ col)
    let rev := if col = arm then .arm :: st.rev else st.rev
    return some {st with rev := .line body :: rev, depth := depth 0 body}
  | .ctors k =>
    guard (k ≤ col)
    let rev := if k = col then .stop :: st.rev else st.rev
    return some { st with rev := .line body :: rev, depth := depth 0 body }

-- Module declarations opt into terminal case layout. Plain LF text,
-- including single-line rendered answers, retains its line boundaries.
def pieces (cs : List Char) (ordinary := false) : List Piece :=
  match (lines cs).foldlM (fun st line => step st line ordinary) none with
  | some (some st) => (finish st).reverse
  | some none => []
  | none => [.line []]

end Layout

def tokensWith (allowed : String) (src : String) :=
  (Layout.pieces src.data).flatMap (Layout.read allowed)

def tokens (src : String) := tokensWith marks src

#guard tokens "f : Π{0 a : type}, [action a,
show a]. a⊸a" ==
  ["f",":","Π","{","0","a",":","type","}",",","[","action","a",",","show","a","]",
   ".","a","-o","a",";"]
#guard tokens "f : Πx : a. a = λx y=>x" ==
  ["f",":","Π","x",":","a",".","a","=","λ","x","y","=>","x",";"]
#guard tokens "f : A⊸A ⊸ B" == ["f",":","A","-o","A","-o","B",";"]
#guard tokens "x : (nat
-> nat)
y : nat" == ["x",":","(","nat","->","nat",")",";","y",":","nat",";"]
#guard tokens "x : nat; y : nat" == ["<invalid>",";"]
#guard ["let","in","where"].all fun s => !identifier s && !constantName s
#guard ["of","inside","letter","wherever"].all constantName
#guard tokens "%data of : type where
  w : of
z : nat" ==
  ["%data","of",":","type","where","w",":","of",";","<dedent>",";","z",":","nat",";"]

-- The first arm establishes its own column. The same column is inert
-- inside a group. The next member and the next declaration close one
-- and two blocks respectively. Comments do not affect alignment.
#guard tokens "%instance action shade where
  step of =
    case of of # subject named of
    red => blend (dark (
    red)) # untouched grouping
    blue =>
      red
  start = of
  back c = case c of
    red => blue
# ignored
    blue => red
%synth use : shade" ==
  ["%instance","action","shade","where","step","of","=","case","of","of","<arms>",
    "red","=>","blend","(","dark","(","red",")",")","<arm>","blue","=>","red","<endcase>",";",
    "start","=","of",";","back","c","=","case","c","of","<arms>","red","=>","blue",
    "<arm>","blue","=>","red","<endcase>",";","<dedent>",";","%synth","use",":","shade",";"]

#guard Id.run do
  let head := "%instance action shade where\n  step x = case x of\n"
  let left := "    red => blue"
  let right := "blue => red"
  let good := tokens (head ++ left ++ "\n    " ++ right)
  return good.contains "<arm>" &&
    tokens (head ++ "\tred => blue\n        " ++ right) == good &&
    [" ", "\n     ", "\n   ", "\n  ", " <arm> "].all
      (fun gap => tokens (head ++ left ++ gap ++ right) != good) &&
    (tokens (head ++ "  red => blue")).contains "<invalid>" &&
    (tokens head).contains "<invalid>"

#print axioms namedBinder
#print axioms binderTail
#print axioms tokens
#print axioms identifier

end No.LFSyntax
