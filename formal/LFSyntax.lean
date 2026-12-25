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

theorem tokens_empty : tokens "" = [] := by
  change scan [] "" [] false = []
  rw [scan]
  rfl

-- Stop at any known boundary, preserving both the prior tokens and
-- the unfinished word. The caller supplies the untouched suffix.
private theorem word_before {xs : List Char} (valid : xs.all part) (stem : String)
    (tail : List Char) (done : List String) :
    scan (xs ++ tail) stem done false = scan tail (stem ++ String.mk xs) done false := by
  induction xs generalizing stem with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ valid)
    rw [List.cons_append,scan,if_pos yes,ih rest]
    congr 1
    apply String.ext
    simp

private theorem digit_word (d : String) (valid : ∀ c ∈ d.data, c.isDigit = true)
    (tail : List Char) (done : List String) :
    scan (d.data ++ tail) "" done false = scan tail d done false := by
  have all : d.data.all part := by
    apply List.all_eq_true.mpr
    intro c h
    simp [part,Char.isAlphanum,valid c h]
  rw [word_before all]
  simp

private theorem punctuation (c : Char) (token : c = '-' ∨ c = '.') :
    "(){}:.=&+-*".contains c = true := by
  rcases token with rfl|rfl
  all_goals
    rw [String.contains,String.any]
    repeat'
      rw [String.anyAux,dif_pos (by decide)]
      first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

private theorem minus (d : String) (full : d.isEmpty = false)
    (valid : ∀ c ∈ d.data, c.isDigit = true) (tail : List Char) (done : List String) :
    scan ('-' :: (d.data ++ tail)) "" done false = scan tail d ("-"::done) false := by
  rw [← digit_word d valid]
  cases d with
  | mk cs =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have digit := valid c (List.mem_cons_self ..)
      have gt : c ≠ '>' := by rintro rfl; contradiction
      have letter : c ≠ 'o' := by rintro rfl; contradiction
      change scan ('-'::c::(cs++tail)) "" done false = _
      rw [scan,if_neg (by decide : ¬part '-')]
      split <;> try contradiction
      · grind
      · grind
      · simp only [show ('-'.isWhitespace || '-'.toNat == 12) = false by decide,
          punctuation '-' (.inl rfl),Bool.false_eq_true,if_false,if_true]
        rfl

-- A line starting with a directive name, followed by spaces and
-- signed decimal fields. No negative sign can become an arrow.
theorem signed_directive (tag : String) (name : identifier tag)
    (xs : List (Bool × String))
    (valid : ∀ t ∈ xs, t.2.isEmpty = false ∧ ∀ c ∈ t.2.data, c.isDigit = true) :
    tokens (String.mk ('\n' :: '%' :: (tag.data ++
      xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) ++ ['.']))) =
      ("%" ++ tag) :: xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) ++ ["."] := by
  have go (w : String) (filled : w.isEmpty = false) (done : List String) :
      scan (xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) ++ ['.'])
        w done false =
      (w::done).reverse ++ xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) ++ ["."] := by
    induction xs generalizing w done with
    | nil =>
      simp only [List.flatMap_nil,List.nil_append]
      rw [scan,if_neg (by decide : ¬part '.')]
      simp [flush,filled,scan,punctuation '.' (.inr rfl),
        show "".isEmpty = true by rfl,show String.singleton '.' = "." by rfl]
    | cons t xs ih =>
      obtain ⟨⟨full,digits⟩,more⟩ := List.forall_mem_cons.mp valid
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc]
      rw [scan,if_neg (by decide : ¬part ' ')]
      change scan _ "" (flush w done) false = _
      simp only [flush,filled,Bool.false_eq_true,if_false]
      cases neg : t.1
      · simp only [Bool.false_eq_true,if_false,digit_word t.2 digits,ih more _ full]
        simp
      · simp only [if_true,List.cons_append,minus t.2 full digits,ih more _ full]
        simp
  simp only [identifier,Bool.and_eq_true] at name
  rw [tokens,List.append_assoc]
  change scan ('\n'::'%'::(tag.data ++ _)) "" [] false = _
  rw [scan,if_neg (by decide : ¬part '\n')]
  change scan ('%'::(tag.data ++ _)) "" [] false = _
  rw [scan,if_neg (by decide : ¬part '%')]
  change scan (tag.data ++ _) "%" [] false = _
  rw [word_before (xs:=tag.data) name.1.2]
  have nonempty : ("%" ++ tag).isEmpty = false := by
    cases tag
    rfl
  simpa using go ("%" ++ tag) nonempty []

theorem tokens_name {s} (ok : identifier s) : tokens s = [s] := by
  simp only [identifier,Bool.and_eq_true] at ok
  have top := word_before ok.1.2 "" [] []
  have ne : s.isEmpty = false := by simpa using ok.1.1.1
  simpa [tokens,scan,flush,ne] using top

#print axioms tokens_empty
#print axioms tokens_name
#print axioms signed_directive
end No.LFSyntax
