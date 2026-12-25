import BoundaryText

/- Revisions accept one full record, or the canonical compact transport.
   Full records split on Unicode White_Space. LF also separates records
   and therefore may occur only once, at the very end. -/
namespace No.TapeRevision.RecordText

-- The differential driver compares this to every scalar that the
-- running Rust toolchain classifies as whitespace.
def separators : List Nat :=
  [9,10,11,12,13,32,133,160,5760,8192,8193,8194,8195,8196,8197,
   8198,8199,8200,8201,8202,8232,8233,8239,8287,12288]

def space (c : Char) := separators.contains c.toNat

private def ordinary (c : Char) := !space c

-- Each word is a maximal nonempty run of ordinary characters.
inductive Fields : List Char → List String → Prop where
  | done {cs} : (∀ c ∈ cs, space c) → Fields cs []
  | more {gap c body tail words} :
    (∀ a ∈ gap, space a) → space c = false →
    (∀ a ∈ body, space a = false) → (∀ a ∈ tail.head?, space a) →
    Fields tail words →
    Fields (gap ++ c :: (body ++ tail)) (String.mk (c::body) :: words)

private theorem taking (p : Char → Bool) (cs : List Char) :
    ∀ c ∈ cs.takeWhile p, p c := by
  induction cs with
  | nil => simp
  | cons a xs ih =>
    rw [List.takeWhile_cons]
    split
    · exact List.forall_mem_cons.mpr ⟨by assumption,ih⟩
    · simp

private def scan (cs : List Char) (acc : List String) : List String :=
  match _h : cs.dropWhile space with
  | [] => acc.reverse
  | c::xs => scan (xs.dropWhile ordinary) (String.mk (c::xs.takeWhile ordinary) :: acc)
termination_by cs.length
decreasing_by
  have h₁ := (List.dropWhile_sublist (l := cs) space).length_le
  have h₂ := (List.dropWhile_sublist (l := xs) ordinary).length_le
  rw [_h,List.length_cons] at h₁
  omega

private theorem scan_step (cs acc) :
    scan cs acc = match cs.dropWhile space with
    | [] => acc.reverse
    | c::xs => scan (xs.dropWhile ordinary) (String.mk (c::xs.takeWhile ordinary)::acc) := by
  rw [scan]
  split <;> rename_i hit <;> simp [hit]

private theorem parsed (cs : List Char) (acc : List String) :
    ∃ fields, scan cs acc = acc.reverse ++ fields ∧ Fields cs fields := by
  induction cs,acc using scan.induct with
  | case1 cs acc endGap =>
    have empty : cs.takeWhile space = cs := by
      simpa [endGap] using List.takeWhile_append_dropWhile (l := cs) (p := space)
    exact ⟨[],by rw [scan_step]; simp [endGap],.done (empty ▸ taking space cs)⟩
  | case2 cs acc c xs hit ih =>
    obtain ⟨rest,eq,fields⟩ := ih
    have first : space c = false := by
      simpa [hit] using List.head?_dropWhile_not space cs
    have endWord : ∀ a ∈ (xs.dropWhile ordinary).head?, space a := by
      have h := List.head?_dropWhile_not ordinary xs
      cases k : (xs.dropWhile ordinary).head? <;> simp [ordinary,k] at h ⊢ <;> assumption
    have token : ∀ a ∈ xs.takeWhile ordinary, space a = false := by
      simpa [ordinary] using taking ordinary xs
    refine ⟨String.mk (c::xs.takeWhile ordinary) :: rest,?_,?_⟩
    · rw [scan_step]
      simp [hit,eq]
    · have valid := Fields.more (taking space cs) first token endWord fields
      rw [List.takeWhile_append_dropWhile,← hit,List.takeWhile_append_dropWhile] at valid
      exact valid

private theorem Fields.scan_eq {cs fields} (ok : Fields cs fields) (acc) :
    scan cs acc = acc.reverse ++ fields := by
  induction ok generalizing acc with
  | @done cs blank =>
    have endGap : cs.dropWhile space = [] := by
      simpa using List.dropWhile_append_of_pos (l₂ := []) blank
    rw [scan_step]
    simp [endGap]
  | @more gap c body tail words blank head token stop _ ih =>
    have ordinaryBody : ∀ a ∈ body, ordinary a := by simpa [ordinary]
    have endWord : tail.takeWhile ordinary = [] ∧ tail.dropWhile ordinary = tail := by
      cases tail with
      | nil => simp
      | cons a as =>
        have h := stop a rfl
        simp [ordinary,h]
    rw [scan_step]
    simp [List.dropWhile_append_of_pos blank,head,
      List.takeWhile_append_of_pos ordinaryBody,List.dropWhile_append_of_pos ordinaryBody,
      endWord.1,endWord.2,ih]

private theorem fields_iff (cs fields) : scan cs [] = fields ↔ Fields cs fields := by
  obtain ⟨words,eq,valid⟩ := parsed cs []
  constructor
  · intro hit
    rw [← hit,eq]
    exact valid
  · exact fun h => h.scan_eq []

private def bodyChar (c : Char) := c != '\n'

-- A carriage return before a terminal LF is a trailing separator.
-- A bare carriage return can also separate two fields.
private def oneLine (cs : List Char) : Option (List Char) :=
  let ending := cs.dropWhile bodyChar
  if ending = [] ∨ ending = ['\n'] then some (cs.takeWhile bodyChar) else none

private theorem oneLine_iff {cs line} :
    oneLine cs = some line ↔ '\n' ∉ line ∧ (cs = line ∨ cs = line ++ ['\n']) := by
  constructor
  · unfold oneLine
    dsimp only
    split
    · next h =>
      intro eq
      cases eq
      refine ⟨fun mem => ?_,?_⟩
      · exact absurd (taking bodyChar cs _ mem) (by decide)
      · have join := List.takeWhile_append_dropWhile (p := bodyChar) (l := cs)
        rcases h with last | last
        · exact .inl (by simpa [last] using join.symm)
        · exact .inr (by simpa [last] using join.symm)
    · simp
  · rintro ⟨noLf,spelling⟩
    have body : ∀ c ∈ line, bodyChar c := by
      intro c member
      exact bne_iff_ne.mpr (fun eq => noLf (eq ▸ member))
    have add (endChars : List Char) (last : endChars = [] ∨ endChars = ['\n']) :
        oneLine (line ++ endChars) = some line := by
      unfold oneLine
      rw [List.dropWhile_append_of_pos body,List.takeWhile_append_of_pos body]
      rcases last with rfl | rfl <;> simp [bodyChar]
    rcases spelling with rfl | rfl
    · simpa using add [] (.inl rfl)
    · exact add _ (.inr rfl)

def fullFields (text : String) : Option (List String) := do
  let line ← oneLine text.data
  let "$values"::tokens := scan line [] | failure
  return tokens

theorem full_iff {text tokens} :
    fullFields text = some tokens ↔ ∃ line,
      '\n' ∉ line ∧ (text.data = line ∨ text.data = line ++ ['\n']) ∧
      Fields line ("$values"::tokens) := by
  constructor
  · intro ok
    obtain ⟨line,body,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨noLf,shape⟩ := oneLine_iff.mp body
    refine ⟨line,noLf,shape,fields_iff _ _ |>.mp ?_⟩
    split at more <;> try contradiction
    cases more
    assumption
  · rintro ⟨line,noLf,shape,fields⟩
    rw [fullFields,oneLine_iff.mpr ⟨noLf,shape⟩]
    simp [(fields_iff _ _).mpr fields]

def compact (text : String) := "$boundary".data.isPrefixOf text.data

def tokens (compact : Bool) (text : String) :=
  if compact then Boundary.compactFields text else fullFields text

def Spelling (compact : Bool) (text : String) (fields : List String) : Prop :=
  if compact then
    ∃ last, (last = [] ∨ last = ['\n']) ∧
      text.data = "$boundary".data ++ (fields.flatMap fun t => ' ' :: t.data) ++ last
  else ∃ line, '\n' ∉ line ∧ (text.data = line ∨ text.data = line ++ ['\n']) ∧
    Fields line ("$values"::fields)

theorem spelling {compact text fs} (ok : tokens compact text = some fs) :
    Spelling compact text fs := by
  cases compact
  · exact full_iff.mp ok
  · exact Boundary.compactFields_spelling ok

#print axioms full_iff
#print axioms spelling
end No.TapeRevision.RecordText
