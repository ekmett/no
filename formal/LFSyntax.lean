import Std

/- Lexical conventions shared by the LF source readers. A local may
   shadow a predeclared constant. Contextual delimiters such as "end"
   and "of" reserve their spelling only in the enclosing production. -/
namespace No.LFSyntax

private def part (c : Char) := c.isAlphanum || c == '_' || c == '\''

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

private def flush (word : String) (out : List String) :=
  if word.isEmpty then out else word :: out

-- Punctuation terminates a word even without whitespace. Each arrow is
-- one token. A space or comment inside it must not join its two halves.
private def scan : List Char → String → List String → Bool → List String
  | [],word,out,_ => (flush word out).reverse
  | c::cs,_,out,true => scan cs "" out (c != '\n')
  | c::cs,word,out,false =>
    if part c then scan cs (word.push c) out false
    else
      let done := flush word out
      match c, _h : cs with
      | '#',_ => scan cs "" done true
      | '-', '>'::rest => scan rest "" ("->"::done) false
      | '-', 'o'::rest => scan rest "" ("-o"::done) false
      | '=', '>'::rest => scan rest "" ("=>"::done) false
      | '%',_ =>
        if done.isEmpty || done.head? == some "." || done.head? == some "where" then
          scan cs "%" done false
        else []
      | _,_ =>
        if c.isWhitespace || c.toNat == 12 then scan cs "" done false
        else if "(){}:.=&+-*".contains c then scan cs "" (String.singleton c::done) false
        else []

termination_by xs _ _ _ => xs.length
decreasing_by all_goals subst_vars; simp_wf <;> omega

def tokens (src : String) := scan src.toList "" [] false

private theorem word {xs : List Char} (valid : xs.all part) (stem : String) :
    scan xs stem [] false = flush (stem ++ String.mk xs) [] := by
  induction xs generalizing stem with
  | nil => simp [scan,flush]; split <;> rfl
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ valid)
    rw [scan,if_pos yes,ih rest]
    congr 1
    apply String.ext
    simp

theorem tokens_name {s} (ok : identifier s) : tokens s = [s] := by
  simp only [identifier,Bool.and_eq_true] at ok
  rw [tokens,word ok.1.2]
  have ne : s.isEmpty = false := by simpa using ok.1.1.1
  simp [flush,ne]

#print axioms tokens_name
end No.LFSyntax
