import LFLine

/- The relative writer emits one LF assignment. Separate words and
   arrows, keeping each bracket against the expression it encloses. -/
namespace No.LFRelative.Readback
set_option autoImplicit false
open LFSyntax Lexer

def Lexeme (t : String) := identifier t = true ∨ t ∈ ["=>", "(", ")", "{", "}"]

private def gap (t : String) := t != "(" && t != "{"
private def pad (space : Bool) (t : String) :=
  if space && t != ")" && t != "}" then " " else ""

private def write (space : Bool) (out : String) : List String → String
  | [] => out
  | t::ts => write (gap t) (out ++ pad space t ++ t) ts

def text (ts : List String) := write false "" ts

#guard text ["go","=","X0","X1","=>","f","{","X0","}","(","g","X1",")"] ==
  "go = X0 X1 => f {X0} (g X1)"

private theorem append_bytes (s t : String) :
    (s ++ t).utf8ByteSize = s.utf8ByteSize + t.utf8ByteSize := by
  change String.utf8ByteSize.go (s.data ++ t.data) =
    String.utf8ByteSize.go s.data + String.utf8ByteSize.go t.data
  induction s.data with
  | nil => simp [String.utf8ByteSize.go]
  | cons c cs ih => simp [String.utf8ByteSize.go,ih]; omega

private theorem bound (space : Bool) (out : String) (ts : List String) :
    (write space out ts).utf8ByteSize ≤
      out.utf8ByteSize + (ts.map String.utf8ByteSize).sum + ts.length := by
  induction ts generalizing space out with
  | nil => simp [write]
  | cons t ts ih =>
    rw [write]
    apply Nat.le_trans (ih ..)
    have size : (pad space t).utf8ByteSize ≤ 1 := by unfold pad; split <;> decide
    simp only [append_bytes,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem text_bytes (ts : List String) :
    (text ts).utf8ByteSize ≤ (ts.map String.utf8ByteSize).sum + ts.length := by
  simpa only [text,show "".utf8ByteSize = 0 from rfl,Nat.zero_add] using bound false "" ts

-- The executable accumulates a single string. Expose one token at a
-- time for the proof, without imposing that recursion on the writer.
private theorem write_append (space : Bool) (s t : String) (ts : List String) :
    write space (s ++ t) ts = s ++ write space t ts := by
  induction ts generalizing space t with
  | nil => rfl
  | cons x xs ih => simp only [write,String.append_assoc,ih]

private def chars (space : Bool) (ts : List String) := (write space "" ts).data

private theorem step (space : Bool) (x : String) (xs : List String) :
    chars space (x::xs) = (pad space x).data ++ x.data ++ chars (gap x) xs := by
  unfold chars
  rw [write,String.empty_append]
  simpa using congrArg String.data (write_append (gap x) (pad space x ++ x) "" xs)

private abbrev lex (cs : List Char) (out : List String) := scan cs "" out false

-- A word or an assignment sign cannot merge with the next token.
private def Boundary (cs : List Char) :=
  cs = [] ∨ ∃ more, cs = ' ' :: more ∨ cs = ')' :: more ∨ cs = '}' :: more

private theorem boundary (ts : List String) : Boundary (chars true ts) := by
  cases ts with
  | nil => exact .inl rfl
  | cons t ts =>
    rw [step]
    right
    by_cases h : t = ")"
    · subst t; exact ⟨_,.inr (.inl rfl)⟩
    by_cases g : t = "}"
    · subst t; exact ⟨_,.inr (.inr rfl)⟩
    rw [show pad true t = " " by simp [pad,h,g]]
    exact ⟨_,.inl rfl⟩

private theorem letters (cs more : List Char) (all : cs.all part)
    (word : String) (out : List String) :
    scan (cs ++ more) word out false =
      scan more (word ++ String.mk cs) out false := by
  induction cs generalizing word with
  | nil => simp
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    rw [List.cons_append,scan,if_pos all.1,ih all.2]
    congr 1
    apply String.ext
    simp

private theorem word {x : String} (ok : identifier x) (ts out : List String) :
    lex (x.data ++ chars (gap x) ts) out =
      lex (chars (gap x) ts) (x::out) := by
  have g : gap x = true := by
    simp only [gap,Bool.and_eq_true,bne_iff_ne]
    constructor <;> intro e <;> subst x <;> contradiction
  simp only [identifier,Bool.and_eq_true] at ok
  have nonempty : x.isEmpty = false := by simpa using ok.1.1.1
  unfold lex
  rw [g,letters x.data _ ok.1.2,String.empty_append]
  rcases boundary ts with e|⟨more,e|e|e⟩
  all_goals rw [e,scan,scan]; simp (config := {decide := true}) [flush, nonempty]
  all_goals rfl

private theorem marks_ok :
    marks.contains '(' = true ∧ marks.contains ')' = true ∧
    marks.contains '{' = true ∧ marks.contains '}' = true ∧ marks.contains '=' = true := by
  repeat' constructor
  all_goals
    rw [String.contains,String.any]
    repeat'
      rw [String.anyAux,dif_pos (by decide)]
      first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

private def Allowed (t : String) := Lexeme t ∨ t = "="

private theorem single {x : String} (ok : Allowed x) (ts out : List String) :
    lex (x.data ++ chars (gap x) ts) out =
      lex (chars (gap x) ts) (x::out) := by
  rcases ok with (id|punct)|rfl
  · exact word id ts out
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at punct
    rcases punct with rfl|rfl|rfl|rfl|rfl
    all_goals
      unfold lex
      simp (config := {decide := true}) [scan,marks_ok]
      rfl
  · rw [show gap "=" = true from rfl]
    rcases boundary ts with e|⟨more,e|e|e⟩
    all_goals
      rw [e]
      unfold lex
      simp (config := {decide := true}) [scan,marks_ok]
      rfl

private theorem spaced (space : Bool) (t : String) (cs : List Char) (out : List String) :
    lex ((pad space t).data ++ cs) out = lex cs out := by
  unfold pad
  split
  · change scan (' '::cs) "" out false = _
    rw [scan]; rfl
  · rfl

private theorem all_tokens (ts : List String) (valid : ∀ t ∈ ts, Allowed t)
    (space : Bool) (out : List String) :
    lex (chars space ts) out = out.reverse ++ ts := by
  induction ts generalizing space out with
  | nil =>
    change scan [] "" out false = _
    simp [scan,flush]; rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    rw [step,List.append_assoc,spaced,single head,ih tail]
    simp

private theorem clean (ts : List String) (valid : ∀ t ∈ ts, Allowed t)
    (space : Bool) : '\n' ∉ chars space ts := by
  induction ts generalizing space with
  | nil => exact List.not_mem_nil
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    have plain : '\n' ∉ t.data := by
      rcases head with (id|p)|rfl
      · intro mem
        have letters := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp id).1).2
        exact (by decide : part '\n' ≠ true) (List.all_eq_true.mp letters _ mem)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at p
        rcases p with rfl|rfl|rfl|rfl|rfl <;> decide
      · decide
    have blank : '\n' ∉ (pad space t).data := by unfold pad; split <;> decide
    simp only [step,List.mem_append,not_or]
    exact ⟨⟨blank,plain⟩,ih tail _⟩

theorem layout {name : String} {ts : List String} (goal : constantName name)
    (valid : ∀ t ∈ ts, Lexeme t) :
    tokens (text (name::"="::ts) ++ "\n") = name::"="::(ts ++ [";"]) := by
  have id := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp goal).1).1
  have all : ∀ t ∈ name::"="::ts, Allowed t :=
    List.forall_mem_cons.mpr ⟨.inl (.inl id),List.forall_mem_cons.mpr
      ⟨.inr rfl,fun t h => .inl (valid t h)⟩⟩
  let cs := chars false (name::"="::ts)
  have read : lex cs [] = name::"="::ts := all_tokens _ all false []
  have pieces : Layout.pieces (cs ++ ['\n']) = [.line cs,.stop] := by
    have no := clean _ all false
    dsimp only [cs]
    rw [step] at no ⊢
    exact Layout.assignment goal _ no
  unfold lex at read
  rw [tokens,tokensWith,String.data_append]
  change (Layout.pieces (cs ++ ['\n'])).flatMap _ = _
  rw [pieces,List.flatMap_cons,Layout.read,read]
  rfl

#print axioms text
#print axioms text_bytes
#print axioms layout
end No.LFRelative.Readback
