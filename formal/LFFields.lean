import LFSyntax

/- Read back a rendered directive and its fields without consuming
   the following directive. -/
namespace No.LFSyntax
open Lexer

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
