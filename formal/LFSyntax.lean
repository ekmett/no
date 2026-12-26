import Std

/- Shared layout for the LF fragments. A physical dot separates a pi
   binder from its body. The parsers consume virtual entry boundaries
   after aligned declarations and constructors, and at end of input. -/
namespace No.LFSyntax

namespace Lexer

def part (c : Char) := c.isAlphanum || c == '_' || c == '\''

def flush (word : String) (out : List String) :=
  if word.isEmpty then out else word :: out

abbrev marks := "(){}:.=&+-*"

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
      | '=', '>'::rest => scan rest "" ("=>"::done) false allowed
      | '%',_ =>
        if done.isEmpty || done.head? == some "." || done.head? == some "where" then
          scan cs "%" done false allowed
        else []
      | _,_ =>
        if c.isWhitespace || c.toNat == 12 then scan cs "" done false allowed
        else if allowed.contains c then scan cs "" (String.singleton c::done) false allowed
        else []

termination_by xs _ _ _ _ => xs.length
decreasing_by all_goals subst_vars; simp_wf <;> omega

end Lexer
open Lexer

def identifier (s : String) : Bool :=
  !s.isEmpty && (s.front.isAlpha || s.front == '_') && s.toList.all part &&
    !["type","pi","not","inl","inr","case","cases","cut","fst","snd",
      "counter","unpack","decide","let","in","where"].contains s

-- Kernel.primitives and units.no occupy the initial global scope.
def constantName (s : String) : Bool :=
  identifier s && s.front.isLower &&
    !["nat","int","void","add","mul","ne","lt","of_nat","int_add","int_mul",
      "sub","int_ne","int_lt","top","bot","unit","absurd","contradict","toTop",
      "runBot"].contains s

def variableName (s : String) : Bool := s == "_" || (s.front.isUpper && identifier s)

-- A physical dot belongs to a binder. The two virtual delimiters
-- below cannot be produced by the ordinary scanner.
namespace Layout

inductive Piece where
  | line (text : List Char)
  | stop
  | close

def read (allowed : String) : Piece → List String
  | .stop => [";"]
  | .close => ["<dedent>"]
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

inductive Block where
  | plain
  | header (typed : Bool)
  | waiting
  | ctors (column : Nat)

structure State where
  top : Nat
  block : Block
  rev : List Piece
  depth : Nat := 0

-- Only whole punctuation tokens affect grouping. An arrow ends in a
-- greater-than sign but cannot close an additive bundle.
private def depth (n : Nat) (cs : List Char) :=
  (scan cs "" [] false (marks ++ "<>,")).foldl (fun k t =>
    match t with
    | "(" | "{" | "<" => k+1
    | ")" | "}" | ">" => k-1
    | _ => k) n

def finish (st : State) : List Piece :=
  match st.block with
  | .ctors _ => .stop :: .close :: .stop :: st.rev
  | _ => .stop :: st.rev

-- Only %data opens a nested layout in these typed source readers.
-- The first constructor can also follow "where" on the same line.
private def first (st : State) (col : Nat) (cs : List Char) : Option State := do
  guard (st.top < col)
  return { st with block := .ctors col, rev := .line cs :: st.rev, depth := depth 0 cs }

private def header (st : State) (typed : Bool) (col : Nat) (cs : List Char) : Option State := do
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
      let pending := { st with block := .waiting, rev := .line line :: st.rev }
      let body := more.dropWhile space
      if body.isEmpty || body.head? == some '#' then return pending
      return ← first pending (indent more (column+5)) body
    column := advance column c
    prev := part c
    before := c :: before
    tail := tail.tail
  return { st with block := .header seenColon, rev := .line cs :: st.rev, depth := depth st.depth cs }

def start (col : Nat) (cs : List Char) (rev : List Piece) : Option State :=
  if "%data".data.isPrefixOf cs then header ⟨col,.header false,rev,0⟩ false col cs
  else some ⟨col,.plain,.line cs :: rev,depth 0 cs⟩

def step (prior : Option State) (cs : List Char) : Option (Option State) := do
  let body := cs.dropWhile space
  if body.isEmpty || body.head? == some '#' then return prior
  let col := indent cs
  let some st := prior | return some (← start col body [])
  -- A new directive cannot be an operand inside a group.
  if body.head? != some '%' && st.depth > 0 then
    return some { st with rev := .line body :: st.rev, depth := depth st.depth body }
  guard (st.top ≤ col)
  if st.top = col then return some (← start col body (finish st))
  match st.block with
  | .plain => return some { st with rev := .line body :: st.rev, depth := depth 0 body }
  | .header typed => return some (← header st typed col body)
  | .waiting => return some (← first st col body)
  | .ctors k =>
    guard (k ≤ col)
    let rev := if k = col then .stop :: st.rev else st.rev
    return some { st with rev := .line body :: rev, depth := depth 0 body }

def pieces (cs : List Char) : List Piece :=
  match (lines cs).foldlM step none with
  | some (some st) => (finish st).reverse
  | some none => []
  | none => [.line []]

end Layout

def tokensWith (allowed : String) (src : String) :=
  (Layout.pieces src.data).flatMap (Layout.read allowed)

def tokens (src : String) := tokensWith marks src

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

#print axioms tokens
#print axioms identifier

end No.LFSyntax
