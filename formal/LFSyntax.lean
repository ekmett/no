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

-- A minus sign and a following digit are never part of one source
-- token. The two minus-prefixed arrows remain single tokens.
def Unjoined (s : String) := ∀ c tail, s.data = '-'::c::tail → c.isDigit = false
private def Separate (xs : List String) := ∀ s ∈ xs, Unjoined s

private theorem empty_head : ("".data).head? ≠ some '-' := by decide

private theorem flushed (word : String) {out : List String}
    (head : word.data.head? ≠ some '-') (ok : Separate out) : Separate (flush word out) := by
  rw [flush]
  split
  · exact ok
  refine List.forall_mem_cons.mpr ⟨?_,ok⟩
  intro c tail joined
  exact (head (by rw [joined];rfl)).elim

private theorem punctuation_safe (c : Char) : Unjoined (String.singleton c) := by
  intro d tail joined
  change [c] = _ at joined
  simp at joined

private theorem preserved (word : String) {c} (valid : part c)
    (head : word.data.head? ≠ some '-') : (word.push c).data.head? ≠ some '-' := by
  have different : c ≠ '-' := by rintro rfl;contradiction
  simp only [String.data_push]
  cases h : word.data with
  | nil => simpa using different
  | cons d ds => simpa [h] using head

private theorem separated_scan (n : Nat) : ∀ xs : List Char, xs.length < n →
    ∀ word out flag, word.data.head? ≠ some '-' → Separate out →
      Separate (scan xs word out flag) := by
  induction n with
  | zero => intro xs impossible;omega
  | succ n ih =>
    intro xs lt word out flag head ok
    cases xs with
    | nil =>
      rw [scan]
      simpa [Separate] using flushed word head ok
    | cons c cs =>
      simp only [List.length_cons] at lt
      cases flag with
      | true => rw [scan]; exact ih cs (by omega) _ _ _ empty_head ok
      | false =>
        have done := flushed word head ok
        rw [scan]
        split
        · next valid => exact ih cs (by omega) _ _ _ (preserved word valid head) ok
        split
        · exact ih cs (by omega) _ _ _ empty_head done
        · next rest _ =>
          have short : rest.length < n := by simp at lt;omega
          exact ih rest short _ _ _ empty_head
            (List.forall_mem_cons.mpr ⟨by simp [Unjoined],done⟩)
        · next rest _ =>
          have short : rest.length < n := by simp at lt;omega
          exact ih rest short _ _ _ empty_head
            (List.forall_mem_cons.mpr ⟨by simp [Unjoined],done⟩)
        · next rest _ =>
          have short : rest.length < n := by simp at lt;omega
          exact ih rest short _ _ _ empty_head
            (List.forall_mem_cons.mpr ⟨by simp [Unjoined],done⟩)
        · dsimp only
          split
          · exact ih cs (by omega) _ _ _ (by decide) done
          · exact by simp [Separate]
        · dsimp only
          split
          · exact ih cs (by omega) _ _ _ empty_head done
          split
          · exact ih cs (by omega) _ _ _ empty_head
              (List.forall_mem_cons.mpr ⟨punctuation_safe _,done⟩)
          · exact by simp [Separate]

theorem unjoined (src : String) : ∀ s ∈ tokens src, Unjoined s :=
  separated_scan _ src.data (Nat.lt_succ_self _) "" [] false empty_head (by simp [Separate])

#print axioms unjoined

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

private theorem punctuation (c : Char) (token : c = '-' ∨ c = '.' ∨ c = '(' ∨ c = ')' ∨ c = ':') :
    "(){}:.=&+-*".contains c = true := by
  rcases token with rfl|rfl|rfl|rfl|rfl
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

-- Stop at a common delimiter after any number of signed fields.
-- The continuation sees the final word at the front of the stack.
private theorem fields (xs : List (Bool × String))
    (valid : ∀ t ∈ xs, t.2.isEmpty = false ∧ ∀ c ∈ t.2.data, c.isDigit = true)
    (tail : List Char) (finish : List String → List String)
    (stop : ∀ w done, w.isEmpty = false → scan tail w done false = finish (w::done))
    (w : String) (filled : w.isEmpty = false) (done : List String) :
    scan (xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) ++ tail)
      w done false =
    finish ((xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2])).reverse ++ w::done) := by
  induction xs generalizing w done with
  | nil => exact stop w done filled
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

-- Context matters for a percent sign. A directive can start an
-- input file or follow a completed declaration ending in a period.
def AfterPeriod (s : String) := ∀ done,
  scan s.data "" ("."::done) false = ("."::done).reverse ++ tokens s

theorem after_empty : AfterPeriod "" := by
  intro done
  rw [tokens_empty,List.append_nil]
  change scan [] "" _ false = _
  rw [scan]
  rfl

theorem signed_directive (tag : String) (name : identifier tag)
    (xs : List (Bool × String))
    (valid : ∀ t ∈ xs, t.2.isEmpty = false ∧ ∀ c ∈ t.2.data, c.isDigit = true) :
    let s := String.mk ('\n' :: '%' :: (tag.data ++
      xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) ++ ['.']))
    tokens s =
      ("%" ++ tag) :: xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) ++ ["."] ∧
      AfterPeriod s := by
  simp only [identifier,Bool.and_eq_true] at name
  let out := ("%" ++ tag) :: xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) ++ ["."]
  intro s
  have line (done : List String) (allowed : done = [] ∨ done.head? = some ".") :
      scan s.data "" done false = done.reverse ++ out := by
    have start : (done.isEmpty || done.head? == some "." || done.head? == some "where") = true := by
      rcases allowed with rfl|h <;> simp_all
    dsimp only [s]
    rw [List.append_assoc]
    change scan ('\n'::'%'::(tag.data ++ _)) "" done false = _
    rw [scan,if_neg (by decide : ¬part '\n')]
    change scan ('%'::(tag.data ++ _)) "" done false = _
    rw [scan,if_neg (by decide : ¬part '%')]
    change (if done.isEmpty || done.head? == some "." || done.head? == some "where"
      then scan (tag.data ++ _) "%" done false else []) = _
    rw [if_pos start,word_before (xs:=tag.data) name.1.2]
    have nonempty : ("%" ++ tag).isEmpty = false := by cases tag; rfl
    have stop (w : String) (prev : List String) (full : w.isEmpty = false) :
        scan ['.'] w prev false = (w::prev).reverse ++ ["."] := by
      rw [scan,if_neg (by decide : ¬part '.')]
      simp [flush,full,scan,punctuation '.' (by simp),
        show "".isEmpty = true by rfl,show String.singleton '.' = "." by rfl]
    simpa [out] using fields xs valid ['.'] (fun stack => stack.reverse ++ ["."])
      stop ("%" ++ tag) nonempty done
  have top : tokens s = out := line [] (.inl rfl)
  refine ⟨top,fun done => ?_⟩
  rw [top,line _ (.inr rfl)]

private theorem header (tail : List Char) :
    scan ("%check decide : (".data ++ tail) "" [] false =
      scan tail "" ["(",":","decide","%check"] false := by
  change scan ('%' :: ("check".data ++ ' ' :: ("decide".data ++ ' ' :: ':' :: ' ' :: '(' :: tail))) _ _ _ = _
  rw [scan,if_neg (by decide : ¬part '%')]
  change scan ("check".data ++ _) "%" [] false = _
  rw [word_before (xs:="check".data) (by decide),scan,if_neg (by decide : ¬part ' ')]
  change scan ("decide".data ++ _) "" ["%check"] false = _
  rw [word_before (xs:="decide".data) (by decide),scan,if_neg (by decide : ¬part ' ')]
  change scan (':' :: ' ' :: '(' :: tail) "" ["decide","%check"] false = _
  rw [scan,if_neg (by decide : ¬part ':')]
  simp only [show (':'.isWhitespace || ':'.toNat == 12) = false by decide,
    punctuation ':' (by simp),Bool.false_eq_true,if_false,if_true]
  change scan (' '::'('::tail) "" [":","decide","%check"] false = _
  rw [scan,if_neg (by decide : ¬part ' ')]
  change scan ('('::tail) "" [":","decide","%check"] false = _
  rw [scan,if_neg (by decide : ¬part '(')]
  simp only [show ('('.isWhitespace || '('.toNat == 12) = false by decide,
    punctuation '(' (by simp),Bool.false_eq_true,if_false,if_true]
  rfl

theorem check_fields (head : String) (ok : identifier head)
    (xs : List (Bool × String))
    (valid : ∀ t ∈ xs, t.2.isEmpty = false ∧ ∀ c ∈ t.2.data, c.isDigit = true)
    {suffix : String} (boundary : AfterPeriod suffix) :
    tokens (String.mk ("%check decide : (".data ++ head.data ++
      xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) ++
      ").".data ++ suffix.data)) =
      ["%check","decide",":","(",head] ++
      xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) ++ [")","."] ++ tokens suffix := by
  have stop (w : String) (prev : List String) (full : w.isEmpty = false) :
      scan (')'::'.'::suffix.data) w prev false =
        (w::prev).reverse ++ [")","."] ++ tokens suffix := by
    rw [scan,if_neg (by decide : ¬part ')')]
    simp only [show (')'.isWhitespace || ')'.toNat == 12) = false by decide,
      punctuation ')' (by simp),Bool.false_eq_true,if_false,if_true,flush,full]
    change scan ('.'::suffix.data) "" (")" :: w :: prev) false = _
    rw [scan,if_neg (by decide : ¬part '.')]
    simp only [show ('.'.isWhitespace || '.'.toNat == 12) = false by decide,
      punctuation '.' (by simp),Bool.false_eq_true,if_false,if_true]
    change scan suffix.data "" ("." :: ")" :: w :: prev) false = _
    rw [boundary]
    simp
  simp only [identifier,Bool.and_eq_true] at ok
  have filled : head.isEmpty = false := by simpa using ok.1.1.1
  simp only [tokens,List.append_assoc]
  change scan ("%check decide : (".data ++ _) _ _ _ = _
  rw [header,word_before (xs:=head.data) ok.1.2]
  simpa [tokens] using fields xs valid (')'::'.'::suffix.data)
    (fun stack => stack.reverse ++ [")","."] ++ tokens suffix)
    stop head filled ["(",":","decide","%check"]

theorem tokens_name {s} (ok : identifier s) : tokens s = [s] := by
  simp only [identifier,Bool.and_eq_true] at ok
  have top := word_before ok.1.2 "" [] []
  have ne : s.isEmpty = false := by simpa using ok.1.1.1
  simpa [tokens,scan,flush,ne] using top

#print axioms tokens_empty
#print axioms tokens_name
#print axioms signed_directive
#print axioms after_empty
#print axioms check_fields
end No.LFSyntax
