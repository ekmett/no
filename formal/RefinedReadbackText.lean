import RefinedReadbackSound
import RefinedReadbackSemantics
import LFReference

/- Scan the actual emitted text with the LF lexer. Qualification
   contributes its owner, two adjacent colons and the local name. -/
namespace No.RefinedReadback
open LFSyntax.Lexer
open LFReference (Valid tokens)
set_option autoImplicit false

private abbrev marksLF := marks ++ "<>"
private abbrev lex (cs : List Char) (out : List String) := scan cs "" out false marksLF

private theorem punctuation :
    marksLF.contains '(' = true ∧ marksLF.contains ')' = true ∧
    marksLF.contains '<' = true ∧ marksLF.contains '>' = true ∧
    marksLF.contains ',' = true ∧ marksLF.contains '=' = true := by
  repeat' constructor
  all_goals
    rw [String.contains,String.any]
    repeat'
      rw [String.anyAux,dif_pos (by decide)]
      first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

private def chars (xs : List String) := (String.join xs).data

private theorem cons (s : String) (xs : List String) :
    chars (s::xs) = s.data ++ chars xs := by
  have shift (a b : String) :
      xs.foldl (· ++ ·) (a ++ b) = a ++ xs.foldl (· ++ ·) b := by
    induction xs generalizing b with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons,String.append_assoc,ih]
  have eq : String.join (s::xs) = s ++ String.join xs := by
    simpa [String.join] using shift s ""
  rw [chars,eq,String.data_append]
  rfl

private theorem leaf (cs : List Char) (out : List String) :
    lex ("(P Z => Z)".data ++ cs) out =
      lex cs (")" :: "Z" :: "=>" :: "Z" :: "P" :: "(" :: out) := by
  change scan ('(' :: 'P' :: ' ' :: 'Z' :: ' ' :: '=' :: '>' :: ' ' :: 'Z' :: ')' :: cs) "" out false marksLF = _
  simp (config := {decide:=true}) [scan,punctuation]
  rfl

private theorem pairOpen (cs : List Char) (out : List String) :
    lex ("(<".data ++ cs) out = lex cs ("<" :: "(" :: out) := by
  change scan ('(' :: '<' :: cs) "" out false marksLF = _
  simp (config := {decide:=true}) [scan,punctuation]
  rfl

private theorem pairNext (cs : List Char) (out : List String) :
    lex (", ".data ++ cs) out = lex cs ("," :: out) := by
  change scan (',' :: ' ' :: cs) "" out false marksLF = _
  simp (config := {decide:=true}) [scan,punctuation]
  rfl

private theorem pairEnd (cs : List Char) (out : List String) :
    lex (">)".data ++ cs) out = lex cs (")" :: ">" :: out) := by
  change scan ('>' :: ')' :: cs) "" out false marksLF = _
  simp (config := {decide:=true}) [scan,punctuation]
  rfl

def Script.proofTokens : Foundation.Samples Nat → List String
  | .leaf .. => ["(","P","Z","=>","Z",")"]
  | .both l r => ["(","<"] ++ proofTokens l ++ [","] ++ proofTokens r ++ [">",")"]

private theorem scan_proof (s : Foundation.Samples Nat) (tail out : List String) :
    lex (chars (Script.proof s tail)) out = lex (chars tail) ((Script.proofTokens s).reverse ++ out) := by
  induction s generalizing tail out with
  | leaf => rw [Script.proof,cons,leaf]; rfl
  | both l r ih il =>
    rw [Script.proof,cons,pairOpen,ih,cons,pairNext,il,cons,pairEnd]
    simp [Script.proofTokens]

private theorem nameSpace {name : String} (ok : Valid name) (cs : List Char) (out : List String) :
    lex (name.data ++ ' ' :: cs) out = lex cs ((tokens name).reverse ++ out) := by
  have eq := ok.scan cs out
  rw [String.data_append,List.append_assoc] at eq
  exact eq

private theorem openCall (cs : List Char) (out : List String) :
    lex ('(' :: cs) out = lex cs ("(" :: out) := by
  unfold lex
  simp (config := {decide:=true}) [scan,punctuation]
  rfl

private theorem closeCall (cs : List Char) (out : List String) :
    lex (')' :: cs) out = lex cs (")" :: out) := by
  unfold lex
  simp (config := {decide:=true}) [scan,punctuation]
  rfl

private theorem arg (cs : List Char) (out : List String) :
    lex ('X' :: ')' :: cs) out = lex cs (")" :: "X" :: out) := by
  unfold lex
  simp (config := {decide:=true}) [scan,punctuation]
  rfl

def Script.chainTokens : List String → List String
  | [] => ["X"]
  | [name] => tokens name ++ ["X"]
  | name :: rest => tokens name ++ ["("] ++ chainTokens rest ++ [")"]

private theorem chain (names : List String) (ok : ∀ n ∈ names, Valid n)
    (tail out : List String) :
    lex (chars (Script.chain names (")" :: tail))) out =
      lex (chars tail) (")" :: ((Script.chainTokens names).reverse ++ out)) := by
  induction names using Script.chainTokens.induct generalizing tail out with
  | case1 => rw [Script.chain,cons,cons]; exact arg ..
  | case2 name =>
    rw [Script.chain,cons,cons,cons]
    change lex (name.data ++ ' ' :: 'X' :: ')' :: chars tail) _ = _
    rw [nameSpace (ok name List.mem_cons_self),arg]
    simp [Script.chainTokens]
  | case3 name rest more ih =>
    rw [Script.chain.eq_3 _ _ _ more,cons,cons]
    change lex (name.data ++ ' ' :: '(' :: chars (Script.chain rest (")" :: ")" :: tail))) _ = _
    rw [nameSpace (ok name List.mem_cons_self),openCall,ih (List.forall_mem_cons.mp ok).2,cons]
    rw [show ")".data = [')'] from rfl,List.cons_append,List.nil_append,closeCall]
    simp [Script.chainTokens.eq_3 name rest more]

private theorem lambda (cs : List Char) (out : List String) :
    lex ("X => ".data ++ cs) out = lex cs ("=>" :: "X" :: out) := by
  change scan ('X' :: ' ' :: '=' :: '>' :: ' ' :: cs) "" out false marksLF = _
  simp (config := {decide:=true}) [scan]
  rfl

def Script.payloadTokens (s : Script) :=
  match s.bare,s.calls with
  | true,[name] => tokens name
  | _,_ => ["X","=>"] ++ Script.chainTokens s.calls.reverse

private theorem scan_payload (s : Script) (ok : ∀ n ∈ s.calls, Valid n)
    (tail out : List String) :
    lex (chars (s.payload (")" :: tail))) out =
      lex (chars tail) (")" :: (s.payloadTokens.reverse ++ out)) := by
  unfold Script.payload Script.payloadTokens
  split
  · rename_i name _ eq
    rw [cons,cons]
    change lex (name.data ++ ')' :: chars tail) _ = _
    rw [show s.bare = true by assumption,eq]
    exact (ok name (by simp [eq])).close (chars tail) out
  · rw [cons,lambda,chain _ (fun n h => ok n (List.mem_reverse.mp h))]
    simp

private theorem start {name : String} (ok : LFSyntax.constantName name)
    (tail : List String) : lex (chars (name :: " = R K => K (" :: tail)) [] =
      lex (chars tail) ["(","K","=>","K","R","=",name] := by
  rw [cons,cons]
  change lex (name.data ++ ' ' :: '=' :: ' ' :: 'R' :: ' ' :: 'K' :: ' ' ::
    '=' :: '>' :: ' ' :: 'K' :: ' ' :: '(' :: chars tail) [] = _
  rw [nameSpace (.inl ok)]
  unfold lex
  simp (config := {decide:=true}) [scan,punctuation,tokens,LFReference.single ok]
  rfl

private theorem space (cs : List Char) (out : List String) :
    lex (" ".data ++ cs) out = lex cs out := by
  change scan (' ' :: cs) "" out false marksLF = _
  rw [scan]
  rfl

private theorem finish (out : List String) : lex (chars ["\n"]) out = out.reverse := by
  change scan ['\n'] "" out false marksLF = _
  simp (config := {decide:=true}) [scan]
  rfl

def Script.tokens (s : Script) :=
  [s.goal,"=","R","K","=>","K","("] ++ s.payloadTokens ++ [")"] ++ Script.proofTokens s.samples

theorem Script.scanned (s : Script) (goal : LFSyntax.constantName s.goal)
    (ok : ∀ n ∈ s.calls, Valid n) : scan s.text.data "" [] false (marks ++ "<>") = s.tokens := by
  change lex (chars (s.goal :: " = R K => K (" ::
    s.payload (")" :: " " :: Script.proof s.samples ["\n"]))) [] = _
  rw [start goal,scan_payload s ok,cons,space,scan_proof,finish]
  simp [Script.tokens]

#print axioms Script.scanned

-- Reach the typed package and original assignment from the precise
-- names printed, including all qualified references and binder positions.
theorem rendered {snap : EventText.ModuleSnapshot.Snapshot}
    {t : ModuleApplications.Target snap} {r : ModuleApplications.RefinedProgram snap t.src}
    {front : t.front = .refined r} {words text} (ok : render t r front words = some text) :
    ∃ js short s, Semantics t r js short words s ∧ s.text = text ∧
      scan text.data "" [] false (marks ++ "<>") = s.tokens := by
  obtain ⟨js,short,s,exact,m,rfl⟩ := render_iff.mp ok
  have sound := semantics exact m
  exact ⟨js,short,s,sound,rfl,s.scanned (by rw [m.goal]; exact goal r.parsed) sound.valid⟩

#print axioms rendered

-- Preserve the one physical line, including its final line break.
private def Line (xs ys : List String) :=
  chars ys = chars xs ++ ['\n'] ∧ '\n' ∉ chars xs

private theorem Line.add {xs ys : List String} {v : String} (ok : Line xs ys)
    (clean : '\n' ∉ v.data) : Line (v::xs) (v::ys) := by
  simp only [Line,cons,ok.1,List.append_assoc,List.mem_append]
  exact ⟨trivial,not_or.mpr ⟨clean,ok.2⟩⟩

private theorem clean {v : String} (ok : Valid v) : '\n' ∉ v.data := by
  have alone {n : String} (h : LFSyntax.identifier n) : '\n' ∉ n.data :=
    fun mem => (by decide : ¬part '\n') (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 _ mem)
  have plain {n : String} (h : LFSyntax.constantName n) : '\n' ∉ n.data :=
    alone (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  rcases ok with p | ⟨m,n,rfl,a,b⟩
  · exact plain p
  simp [alone a,plain b]

private theorem Line.chain {xs ys : List String} (h : Line xs ys)
    (names : List String) (ok : ∀ n ∈ names, Valid n) :
    Line (Script.chain names xs) (Script.chain names ys) := by
  induction names using Script.chainTokens.induct generalizing xs ys with
  | case1 => exact h.add (by decide)
  | case2 name => exact (h.add (by decide)).add (clean (ok name List.mem_cons_self))
  | case3 name rest more ih =>
    rw [Script.chain.eq_3 _ _ _ more,Script.chain.eq_3 _ _ _ more]
    exact ((ih (h.add (by decide)) (List.forall_mem_cons.mp ok).2).add (by decide)).add
      (clean (ok name List.mem_cons_self))

private theorem Line.proof {xs ys : List String} (h : Line xs ys) (s : Foundation.Samples Nat) :
    Line (Script.proof s xs) (Script.proof s ys) := by
  induction s generalizing xs ys with
  | leaf => exact h.add (by decide)
  | both l r ih il =>
    rw [Script.proof,Script.proof]
    exact (ih ((il (h.add (by decide))).add (by decide))).add (by decide)

private theorem Line.payload {xs ys : List String} (h : Line xs ys)
    (s : Script) (ok : ∀ n ∈ s.calls, Valid n) :
    Line (s.payload xs) (s.payload ys) := by
  unfold Script.payload
  split
  · rename_i name _ eq
    exact h.add (clean (ok name (by simp [eq])))
  · exact (h.chain _ (fun n hit => ok n (List.mem_reverse.mp hit))).add (by decide)

private theorem lines {cs : List Char} (no : '\n' ∉ cs) :
    LFSyntax.Layout.lines (cs ++ ['\n']) = [cs,[]] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at no
    unfold LFSyntax.Layout.lines at *
    rw [List.cons_append,List.foldr_cons,ih no.2,if_neg (Ne.symm no.1)]
    rfl

private theorem pieces {c : Char} {cs : List Char} (lower : c.isLower)
    (no : '\n' ∉ c :: cs) : LFSyntax.Layout.pieces ((c::cs) ++ ['\n']) =
      [.line (c::cs),.stop] := by
  have blank : LFSyntax.Layout.space c = false := by
    simp [LFSyntax.Layout.space,Char.isWhitespace]
    repeat' constructor
    all_goals try rintro rfl; contradiction
    have low : 97 ≤ c.toNat := UInt32.le_iff_toNat_le.mp
      (of_decide_eq_true (Bool.and_eq_true_iff.mp lower).1)
    omega
  have sharp : c ≠ '#' := by rintro rfl; contradiction
  have percent : c ≠ '%' := by rintro rfl; contradiction
  rw [LFSyntax.Layout.pieces,lines no,List.foldlM_cons]
  simp [LFSyntax.Layout.step,blank,sharp,LFSyntax.Layout.start,Ne.symm percent,LFSyntax.Layout.finish]

theorem Script.layout (s : Script) (goal : LFSyntax.constantName s.goal)
    (ok : ∀ n ∈ s.calls, Valid n) :
    LFSyntax.tokensWith (marks ++ "<>") s.text = s.tokens ++ [";"] := by
  let tail := fun (ts : List String) =>
    " = R K => K (" :: s.payload (")" :: " " :: Script.proof s.samples ts)
  have line : Line (tail []) (tail ["\n"]) := by
    have endAt : Line [] ["\n"] := ⟨rfl,by simp [chars,String.join]⟩
    exact ((((endAt.proof s.samples).add (by decide)).add (by decide)).payload s ok).add (by decide)
  have scanned : lex (chars (s.goal :: tail [])) [] = s.tokens := by
    unfold tail
    rw [start goal,scan_payload s ok,cons,space,scan_proof]
    change scan [] "" _ false _ = _
    rw [scan]
    simp [Script.tokens,flush]
    rfl
  have pieces' : LFSyntax.Layout.pieces s.text.data = [.line (chars (s.goal :: tail [])),.stop] := by
    have full := line.add (clean (v := s.goal) (.inl goal))
    change LFSyntax.Layout.pieces (chars (s.goal :: tail ["\n"])) = _
    rw [full.1]
    have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp goal).1).2
    rw [cons]
    have no := full.2
    rw [cons] at no
    cases h : s.goal with
    | mk cs =>
      rw [h] at first no
      cases cs with
      | nil => contradiction
      | cons c cs => exact pieces (c:=c) first no
  unfold lex at scanned
  rw [LFSyntax.tokensWith,pieces',List.flatMap_cons,LFSyntax.Layout.read,scanned]
  rfl

#print axioms Script.layout

-- The layout-aware LF tokenizer inserts exactly one final stop.
-- Name resolution and typing are for this canonical script.
theorem layout {snap : EventText.ModuleSnapshot.Snapshot}
    {t : ModuleApplications.Target snap} {r : ModuleApplications.RefinedProgram snap t.src}
    {front : t.front = .refined r} {words text} (ok : render t r front words = some text) :
    ∃ js short s, Semantics t r js short words s ∧ s.text = text ∧
      LFSyntax.tokensWith (marks ++ "<>") text = s.tokens ++ [";"] := by
  obtain ⟨js,short,s,sound,rfl,_⟩ := rendered ok
  exact ⟨js,short,s,sound,rfl,s.layout (by rw [sound.matched.goal]; exact goal r.parsed) sound.valid⟩

#print axioms layout
end No.RefinedReadback
