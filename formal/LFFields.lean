import LFSyntax

/- Read back a rendered directive and its fields without consuming
   the following directive. -/
namespace No.LFSyntax
open Lexer

theorem tokens_empty : tokens "" = [] := rfl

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

private theorem punctuation (c : Char) (token : c = '-' ∨ c = '(' ∨ c = ')' ∨ c = ':') :
    marks.contains c = true := by
  rcases token with rfl|rfl|rfl|rfl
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

-- The optional suffix starts with the actual %inputs directive.
-- The shorter %i prefix also admits %instance, which opens a block.
def Following (s : String) := s.data = [] ∨
  ∃ cs, s.data = '\n'::("%inputs".data ++ cs) ∧ '\n' ∉ cs

theorem after_empty : Following "" := .inl rfl

private theorem single {cs : List Char} (clean : '\n' ∉ cs) : Layout.lines cs = [cs] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at clean
    unfold Layout.lines at *
    rw [List.foldr_cons,ih clean.2,if_neg (Ne.symm clean.1)]
    rfl

private theorem two {a b : List Char} (left : '\n' ∉ a) (right : '\n' ∉ b) :
    Layout.lines (a ++ '\n' :: b) = [a,b] := by
  induction a with
  | nil =>
    have ih := single right
    unfold Layout.lines at *
    rw [List.nil_append,List.foldr_cons,ih,if_pos rfl]
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at left
    unfold Layout.lines at *
    rw [List.cons_append,List.foldr_cons,ih left.2,if_neg (Ne.symm left.1)]
    rfl

private theorem no_break (xs : List (Bool × String))
    (valid : ∀ t ∈ xs, t.2.isEmpty = false ∧ ∀ c ∈ t.2.data, c.isDigit = true) :
    '\n' ∉ xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) := by
  intro h
  obtain ⟨t,mem,hit⟩ := List.mem_flatMap.mp h
  have only := (valid t mem).2 '\n'
  cases e : t.1 <;> simp [e] at hit <;> exact (by decide : ¬'\n'.isDigit) (only hit)

theorem signed_directive (xs : List (Bool × String))
    (valid : ∀ t ∈ xs, t.2.isEmpty = false ∧ ∀ c ∈ t.2.data, c.isDigit = true) :
    let s := String.mk ('\n' :: '%' :: ("inputs".data ++
      xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data))))
    tokens s =
      ("%inputs" :: xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2])) ++ [";"] ∧
      Following s := by
  let line := '%' :: ("inputs".data ++
    xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)))
  have clean : '\n' ∉ line := by simp [line,no_break xs valid]
  intro s
  refine ⟨?_,.inr ⟨_,rfl,no_break xs valid⟩⟩
  have normalized : tokens s = Layout.read marks (.line line) ++ [";"] := by
    change (Layout.pieces ([] ++ '\n'::line)).flatMap _ = _
    rw [Layout.pieces,two (by simp) clean]
    rfl
  have raw : scan line "" [] false = "%inputs" ::
      xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) := by
    unfold line
    rw [scan,if_neg (by decide : ¬part '%')]
    change scan ("inputs".data ++ _) "%" [] false = _
    rw [word_before (xs:="inputs".data) (by decide)]
    have stop (w : String) (prev : List String) (full : w.isEmpty = false) :
        scan [] w prev false = (w::prev).reverse := by simp [scan,flush,full]
    simpa using fields xs valid [] List.reverse stop "%inputs" (by decide) []
  rw [normalized,Layout.read,raw]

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
    {suffix : String} (boundary : Following suffix) :
    tokens (String.mk ("%check decide : (".data ++ head.data ++
      xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) ++
      ")".data ++ suffix.data)) =
      ["%check","decide",":","(",head] ++
      xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) ++ [")",";"] ++ tokens suffix := by
  simp only [identifier,Bool.and_eq_true] at ok
  have filled : head.isEmpty = false := by simpa using ok.1.1.1
  have safe : '\n' ∉ head.data := fun h =>
    (by decide : ¬part '\n') (List.all_eq_true.mp ok.1.2 _ h)
  let line := "%check decide : (".data ++ head.data ++
    xs.flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) ++ ")".data
  have clean : '\n' ∉ line := by
    simp [line,safe,no_break xs valid]
  have normalized : tokens (String.mk (line ++ suffix.data)) =
      Layout.read marks (.line line) ++ [";"] ++ tokens suffix := by
    change (Layout.pieces (line ++ suffix.data)).flatMap _ = _ ++ (Layout.pieces suffix.data).flatMap _
    rcases boundary with h | ⟨tail,h,rest⟩
    · rw [h,List.append_nil,Layout.pieces,single clean]; rw [show Layout.pieces [] = [] by rfl,List.flatMap_nil,List.append_nil]; rfl
    · have last : '\n' ∉ ("%inputs".data ++ tail) := by simp [rest]
      rw [h,Layout.pieces,two clean last,Layout.pieces,
        show Layout.lines ('\n'::("%inputs".data ++ tail)) = [[], ("%inputs".data ++ tail)] from two (a:=[]) (by simp) last]
      simp only [List.append_assoc]
      rfl
  have raw : scan line "" [] false =
      ["%check","decide",":","(",head] ++
      xs.flatMap (fun t => if t.1 then ["-",t.2] else [t.2]) ++ [")"] := by
    have stop (w : String) (prev : List String) (full : w.isEmpty = false) :
        scan [')'] w prev false = (w::prev).reverse ++ [")"] := by
      rw [scan,if_neg (by decide : ¬part ')')]
      simp [flush,full,scan,punctuation ')' (by simp),
        show "".isEmpty = true by rfl,show String.singleton ')' = ")" by rfl]
    simp only [line,List.append_assoc]
    rw [header,word_before (xs:=head.data) ok.1.2]
    simpa using fields xs valid [')'] (fun stack => stack.reverse ++ [")"])
      stop head filled ["(",":","decide","%check"]
  rw [normalized,Layout.read,raw]
  simp


theorem tokens_name {s} (ok : identifier s) : tokens s = [s,";"] := by
  simp only [identifier,Bool.and_eq_true] at ok
  have top := word_before ok.1.2 "" [] []
  have ne : s.isEmpty = false := by simpa using ok.1.1.1
  have raw : scan s.data "" [] false = [s] := by simpa [scan,flush,ne] using top
  have clean : '\n' ∉ s.data := fun hit =>
    (by decide : ¬part '\n') (List.all_eq_true.mp ok.1.2 _ hit)
  have only : Layout.pieces s.data = [.line s.data,.stop] := by
    rw [Layout.pieces,single clean]
    cases s with
    | mk cs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        have letter : part c := (List.all_eq_true.mp ok.1.2 _ (List.mem_cons_self ..))
        have nonwhite : Layout.space c = false := by
          simp [Layout.space,Char.isWhitespace]
          have form : c.toNat ≠ 12 := by
            intro h
            have eq := Char.ofNat_toNat c
            rw [h] at eq
            rw [← eq] at letter; contradiction
          exact ⟨⟨⟨⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩,by rintro rfl; contradiction⟩,by rintro rfl; contradiction⟩,form⟩
        have notTag : c ≠ '%' := by intro h; subst c; contradiction
        have notComment : c ≠ '#' := by intro h; subst c; contradiction
        simp [Layout.step,Layout.finish,Layout.start,Layout.indent,nonwhite,Ne.symm notTag,notComment]
  rw [tokens,tokensWith,only]
  simp [Layout.read,raw]

#print axioms tokens_name

#print axioms tokens_empty
#print axioms signed_directive
#print axioms after_empty
#print axioms check_fields
end No.LFSyntax
