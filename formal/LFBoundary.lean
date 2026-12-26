import LFSyntax

namespace No.LFSyntax
open Lexer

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

theorem unjoined (src : String) : ∀ s ∈ tokens src, Unjoined s := by
  intro s h
  obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp h
  cases p with
  | line cs =>
    rw [Layout.read] at hit
    split at hit
    · simp at hit; subst s; simp [Unjoined]
    · exact separated_scan _ cs (Nat.lt_succ_self _) "" [] false empty_head
        (by simp [Separate]) s hit
  | stop | close => simp [Layout.read] at hit; subst s; simp [Unjoined]

#print axioms unjoined

end No.LFSyntax
