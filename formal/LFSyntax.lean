import Std

/- Lexical conventions shared by the LF source readers. A local may
   shadow a predeclared constant. Contextual delimiters such as "end"
   and "of" reserve their spelling only in the enclosing production. -/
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
      "counter","unpack","decide"].contains s

-- Kernel.primitives and units.no occupy the initial global scope.
def constantName (s : String) : Bool :=
  identifier s && s.front.isLower &&
    !["nat","int","void","add","mul","ne","lt","of_nat","int_add","int_mul",
      "sub","int_ne","int_lt","top","bot","unit","absurd","contradict","toTop",
      "runBot"].contains s

def variableName (s : String) : Bool := s == "_" || (s.front.isUpper && identifier s)

def tokens (src : String) := scan src.toList "" [] false

#print axioms tokens
#print axioms identifier

end No.LFSyntax
