import LFSyntax

namespace No.LFSyntax
open Lexer

-- A minus sign and a following digit are never part of one source
-- token. The two minus-prefixed arrows remain single tokens.
def Unjoined (s : String) := ∀ c tail, s.data = '-'::c::tail → c.isDigit = false

-- Even when the scanner allows '<', it can only emit it on its own.
-- An arm marker therefore has to come from layout.
private def Head (s : String) := s.data.head? ≠ some '-' ∧ s.data.head? ≠ some '<'
private def Plain (s : String) := ∀ c tail, s.data ≠ '<'::c::tail
private def Separate (xs : List String) := ∀ s ∈ xs, Unjoined s ∧ Plain s

private theorem empty_head : Head "" := by unfold Head; decide

private theorem flushed (word : String) {out : List String}
    (head : Head word) (ok : Separate out) : Separate (flush word out) := by
  rw [flush]
  split
  · exact ok
  refine List.forall_mem_cons.mpr ⟨⟨?_,?_⟩,ok⟩
  · intro c tail joined
    exact (head.1 (by rw [joined];rfl)).elim
  · intro c tail joined
    exact head.2 (by rw [joined];rfl)

private theorem punctuation_safe (c : Char) :
    Unjoined (String.singleton c) ∧ Plain (String.singleton c) := by
  constructor <;> intro d tail joined <;> change [c] = _ at joined <;> simp at joined

private theorem preserved (word : String) {c} (valid : part c)
    (head : Head word) : Head (word.push c) := by
  have different : c ≠ '-' ∧ c ≠ '<' := by constructor <;> rintro rfl <;> contradiction
  simp only [Head,String.data_push] at *
  cases h : word.data with
  | nil => simpa using different
  | cons d ds => simpa [h] using head

private theorem separated_scan (allowed : String) (n : Nat) : ∀ xs : List Char, xs.length < n →
    ∀ word out flag, Head word → Separate out →
      Separate (scan xs word out flag allowed) := by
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
            (List.forall_mem_cons.mpr ⟨by simp [Unjoined,Plain],done⟩)
        · next rest _ =>
          have short : rest.length < n := by simp at lt;omega
          exact ih rest short _ _ _ empty_head
            (List.forall_mem_cons.mpr ⟨by simp [Unjoined,Plain],done⟩)
        · exact ih cs (by omega) _ _ _ empty_head
            (List.forall_mem_cons.mpr ⟨by simp [Unjoined,Plain],done⟩)
        · next rest _ =>
          have short : rest.length < n := by simp at lt;omega
          exact ih rest short _ _ _ empty_head
            (List.forall_mem_cons.mpr ⟨by simp [Unjoined,Plain],done⟩)
        · dsimp only
          split
          · exact ih cs (by omega) _ _ _ (by unfold Head; decide) done
          · exact by simp [Separate]
        · dsimp only
          split
          · exact ih cs (by omega) _ _ _ empty_head done
          split
          · exact ih cs (by omega) _ _ _ empty_head
              (List.forall_mem_cons.mpr ⟨punctuation_safe _,done⟩)
          · exact by simp [Separate]

theorem unjoined (src : String) : ∀ s ∈ tokens src, Unjoined s := by
  intro s h
  obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp h
  cases p with
  | line cs =>
    rw [Layout.read] at hit
    split at hit
    · simp at hit; subst s; simp [Unjoined]
    · exact (separated_scan marks _ cs (Nat.lt_succ_self _) "" [] false empty_head
        (by simp [Separate]) s hit).1
  | stop | close | arms | arm | endCase => simp [Layout.read] at hit; subst s; simp [Unjoined]

theorem arm_markers (allowed : String) (p : Layout.Piece) :
    ("<arms>" ∈ Layout.read allowed p ↔ p = .arms) ∧
    ("<arm>" ∈ Layout.read allowed p ↔ p = .arm) ∧
    ("<endcase>" ∈ Layout.read allowed p ↔ p = .endCase) := by
  cases p with
  | line cs =>
    have real := separated_scan allowed _ cs (Nat.lt_succ_self _) "" [] false empty_head (by simp [Separate])
    rw [Layout.read]
    split
    · simp
    · simp
      exact ⟨fun h => (real _ h).2 _ _ rfl,fun h => (real _ h).2 _ _ rfl,fun h => (real _ h).2 _ _ rfl⟩
  | stop | close | arms | arm | endCase => simp [Layout.read]

#print axioms arm_markers
#print axioms unjoined

end No.LFSyntax
