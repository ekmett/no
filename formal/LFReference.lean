import LFSyntax
import CharSplit

/- Source declarations can be spelled locally or with exactly one
   module qualifier. Readback reserves uppercase binders for the witness. -/
namespace No.LFReference
set_option autoImplicit false
open LFSyntax CharSplit

def Valid (name : String) :=
  constantName name = true ∨
    ∃ m n, name = m ++ "::" ++ n ∧ identifier m = true ∧ constantName n = true

def tokens (name : String) :=
  match name.splitOn "::" with
  | [m,n] => [m,":",":",n]
  | _ => [name]

variable {name m n : String}

theorem Valid.fresh (ok : Valid name) : name ∉ ["R","K","X","P","Z"] := by
  intro hit
  rcases ok with plain | ⟨owner,item,eq,_,_⟩
  · simp at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl <;> revert plain <;> decide
  · have len : name.length = 1 := by
      simp at hit
      rcases hit with rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [eq,String.length_append,String.length_append,show "::".length = 2 from rfl] at len
    omega

private theorem asIdentifier (ok : constantName n = true) : identifier n = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem clean (id : identifier n = true) : ':' ∉ n.data := by
  intro mem
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp id).1).2
  exact (by decide : Lexer.part ':' ≠ true) (List.all_eq_true.mp all ':' mem)

private theorem lastWord (pre xs : List Char) (acc : List String) (ok : ':' ∉ xs) :
    (String.mk (pre ++ xs)).splitOnAux "::" (pos pre) (pos pre) 0 acc =
      (String.mk xs :: acc).reverse := by
  have skip := CharSplit.scan ':' [':'] (String.mk (pre ++ xs)) pre xs []
    (pos pre) acc (by simp) ok
  change (String.mk (pre ++ xs)).splitOnAux (String.mk [':',':']) _ _ _ _ = _
  rw [skip,String.splitOnAux,if_pos (show (String.mk (pre ++ xs)).atEnd (pos (pre ++ xs)) = true
    from decide_eq_true (Nat.le_refl _))]
  have last := CharSplit.extract pre xs []
  simp only [List.append_nil] at last
  rw [last]

theorem single (hn : constantName n = true) : n.splitOn "::" = [n] := by
  have id := asIdentifier hn
  rw [String.splitOn,if_neg (by decide)]
  exact lastWord [] n.data [] (clean id)

theorem split (hm : identifier m = true) (hn : constantName n = true) :
    (m ++ "::" ++ n).splitOn "::" = [m,n] := by
  have id := asIdentifier hn
  have src : m ++ "::" ++ n = String.mk (m.data ++ ':'::':'::n.data) := by
    simp [String.ext_iff]
  obtain ⟨a,b,c⟩ := reads m.data ':' (':'::n.data)
  obtain ⟨d,e,f⟩ := reads (m.data ++ [':']) ':' n.data
  simp only [List.append_assoc,List.cons_append,List.nil_append] at d e
  have shift : pos (m.data ++ [':'] ++ [':']) - "::".next ("::".next 0) = pos m.data := by
    apply String.Pos.ext
    simp only [pos,append,String.Pos.sub_eq,show ("::".next ("::".next 0)).byteIdx = 2 from rfl,
      show width [':'] = 1 from rfl]
    omega
  have left := CharSplit.extract [] m.data (':'::':'::n.data)
  have right := lastWord (m.data ++ [':'] ++ [':']) n.data [m] (clean id)
  simp only [List.nil_append,show pos [] = 0 from rfl] at left
  rw [src,String.splitOn,if_neg (by decide)]
  have skip := CharSplit.scan ':' [':'] _ [] m.data (':'::':'::n.data) 0 [] rfl (clean hm)
  simp only [show pos [] = 0 from rfl,List.nil_append] at skip
  rw [skip,String.splitOnAux,a,if_neg (by decide),b,if_pos (by decide),c,if_neg (by decide),
    String.splitOnAux,d,if_neg (by decide),e,if_pos (by decide)]
  rw [List.append_assoc,List.cons_append,List.nil_append] at f
  rw [f,if_pos (by decide),shift,left]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using right

private theorem no_suffix (s t : String) (except : List String)
    (safe : except.all fun x => !t.data.isSuffixOf x.data) :
    (!except.contains (s ++ t)) = true := by
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro present
  have no := List.all_eq_true.mp safe _ (List.contains_iff_mem.mp present)
  have yes : t.data.isSuffixOf (s ++ t).data = true :=
    List.isSuffixOf_iff_suffix.mpr (List.suffix_append ..)
  rw [yes] at no
  contradiction

private theorem extend {s t : String} (ok : constantName s = true)
    (tail : t = "_case" ∨ t = "_caseDep" ∨ t = "_ind") :
    constantName (s ++ t) = true := by
  simp only [constantName,Bool.and_eq_true] at ok
  obtain ⟨⟨name,lower⟩,_⟩ := ok
  simp only [identifier,Bool.and_eq_true] at name
  obtain ⟨⟨⟨ne,head⟩,letters⟩,_⟩ := name
  have front : (s ++ t).front = s.front ∧ (!(s ++ t).isEmpty) = true := by
    cases s with
    | mk data =>
      cases data with
      | nil => contradiction
      | cons c cs =>
        refine ⟨rfl,?_⟩
        have valid := c.utf8Size_pos
        rw [String.isEmpty,Bool.not_eq_true',beq_eq_false_iff_ne]
        intro eq
        have same := congrArg String.Pos.byteIdx eq
        change width (c::(cs ++ t.data)) = 0 at same
        rw [CharSplit.head] at same
        omega
  simp only [constantName,identifier,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨front.2,by rw [front.1]; exact head⟩,?_⟩,?_⟩,by rw [front.1]; exact lower⟩,?_⟩
  · change (s.data ++ t.data).all Lexer.part = true
    change s.data.all Lexer.part = true at letters
    rw [List.all_append,letters]
    rcases tail with rfl|rfl|rfl <;> decide
  all_goals apply no_suffix; rcases tail with rfl|rfl|rfl <;> decide

theorem generated {s : String} (ok : constantName s = true) :
    constantName (s ++ "_case") = true ∧ constantName (s ++ "_caseDep") = true ∧
      constantName (s ++ "_ind") = true :=
  ⟨extend ok (.inl rfl),extend ok (.inr (.inl rfl)),extend ok (.inr (.inr rfl))⟩

open Lexer
private abbrev punctuation := marks ++ "<>"

private theorem letters (xs cs : List Char) (w : String) (out : List String)
    (ok : xs.all part = true) :
    Lexer.scan (xs ++ cs) w out false punctuation =
      Lexer.scan cs (w ++ String.mk xs) out false punctuation := by
  induction xs generalizing w with
  | nil => simp
  | cons c xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨here,rest⟩ := ok
    rw [List.cons_append,Lexer.scan,if_pos here,ih _ rest]
    have eq : w.push c ++ String.mk xs = w ++ String.mk (c :: xs) := by
      apply String.ext
      change w.data ++ [c] ++ xs = _
      simp
    rw [eq]

private theorem word (ok : identifier n = true) (cs : List Char) (out : List String) :
    Lexer.scan (n.data ++ cs) "" out false punctuation =
      Lexer.scan cs n out false punctuation := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  simpa using letters n.data cs "" out all

private theorem flushed (ok : identifier n = true) (out : List String) :
    flush n out = n :: out := by
  simp only [identifier,Bool.and_eq_true] at ok
  rw [flush,if_neg (by simpa using ok.1.1.1)]

private theorem symbols : punctuation.contains ':' = true ∧ punctuation.contains ')' = true := by
  constructor
  all_goals
    rw [String.contains,String.any]
    repeat'
      rw [String.anyAux,dif_pos (by decide)]
      first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

private theorem punctuation_pair (hm : identifier m = true) (cs : List Char) (out : List String) :
    Lexer.scan (':' :: ':' :: cs) m out false punctuation =
      Lexer.scan cs "" (":" :: ":" :: m :: out) false punctuation := by
  simp (config := {decide := true}) [Lexer.scan,symbols.1,flushed hm]
  rfl

private theorem through (ok : Valid name) (cs : List Char) (out : List String) :
    ∃ last prev, identifier last = true ∧ (tokens name).reverse ++ out = last :: prev ∧
    Lexer.scan (name.data ++ cs) "" out false punctuation =
      Lexer.scan cs last prev false punctuation := by
  rcases ok with plain | ⟨owner,item,rfl,hm,hn⟩
  · have id := asIdentifier plain
    exact ⟨_,_,id,by rw [tokens,single plain]; rfl,word id cs out⟩
  · have id := asIdentifier hn
    refine ⟨item,":" :: ":" :: owner :: out,id,by rw [tokens,split hm hn]; rfl,?_⟩
    rw [String.data_append,String.data_append,List.append_assoc,List.append_assoc,word hm]
    change Lexer.scan (':' :: ':' :: (item.data ++ cs)) owner out false punctuation = _
    rw [punctuation_pair hm,word id]

theorem Valid.scan (ok : Valid name) (cs : List Char) (out : List String) :
    Lexer.scan ((name ++ " ").data ++ cs) "" out false (marks ++ "<>") =
      Lexer.scan cs "" ((tokens name).reverse ++ out) false (marks ++ "<>") := by
  obtain ⟨last,prev,id,eq,h⟩ := through ok (' ' :: cs) out
  rw [String.data_append,List.append_assoc,eq]
  change Lexer.scan (name.data ++ ' ' :: cs) "" out false punctuation = _
  rw [h]
  simp (config := {decide := true}) [Lexer.scan,flushed id]

theorem Valid.close (ok : Valid name) (cs : List Char) (out : List String) :
    Lexer.scan (name.data ++ ')' :: cs) "" out false (marks ++ "<>") =
      Lexer.scan cs "" (")" :: (tokens name).reverse ++ out) false (marks ++ "<>") := by
  obtain ⟨last,prev,id,eq,h⟩ := through ok (')' :: cs) out
  rw [List.cons_append,eq,h]
  simp (config := {decide := true}) [Lexer.scan,flushed id,symbols.2]
  rfl

#print axioms Valid.fresh
#print axioms generated
#print axioms single
#print axioms split
#print axioms Valid.scan
#print axioms Valid.close
end No.LFReference
