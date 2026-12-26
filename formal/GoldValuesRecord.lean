import GoldValues
import BoundaryText
import CharSplit
import Lean.Elab.Tactic.Unfold

namespace No.CharSplit

theorem ends (pre : List Char) (c : Char) :
    (String.mk (pre ++ [c])).endsWith (String.mk [c]) = true := by
  let s := String.mk (pre ++ [c])
  have finish : s.endPos.byteIdx = width pre + c.utf8Size := by
    change width (pre ++ [c]) = _
    simp [append,head,show width [] = 0 from rfl]
  have prev : s.prev s.endPos = pos pre := by
    have p := previous pre c 0 s.endPos (by simpa using finish)
    exact p.trans (by simp [pos])
  change Substring.beq (s.toSubstring.takeRight 1) (String.mk [c]).toSubstring = true
  have zero (p : String.Pos) : (0:String.Pos) + p = p := by
    apply String.Pos.ext
    change 0 + p.byteIdx = p.byteIdx
    exact Nat.zero_add _
  have ne : s.endPos ≠ 0 := by
    intro h
    rw [h] at finish
    have := c.utf8Size_pos
    change 0 = _ at finish
    omega
  have one : (String.mk [c]).endPos.byteIdx = c.utf8Size := by
    change width [c] = _
    rw [head,show width [] = 0 from rfl,Nat.add_zero]
  have right : s.toSubstring.takeRight 1 = ⟨s,pos pre,s.endPos⟩ := by
    change (⟨s, 0 + (if 0+s.endPos = 0 then s.endPos else s.prev (0+s.endPos)), s.endPos⟩ : Substring) = _
    rw [zero,zero,if_neg ne,prev]
  rw [right]
  change (s.endPos.byteIdx - width pre == (String.mk [c]).endPos.byteIdx &&
    s.substrEq (pos pre) (String.mk [c]) 0 (s.endPos.byteIdx - width pre)) = true
  rw [finish,one,Nat.add_sub_cancel_left,beq_self_eq_true,Bool.true_and,String.substrEq]
  simp only [finish,one,pos,show String.Pos.byteIdx 0 = 0 from rfl,Nat.zero_add,Nat.le_refl,decide_true,Bool.true_and]
  -- String.substrEq uses a private recursive loop in Lean 4.24.
  -- Unfold the comparison of the final character and its empty remainder.
  run_tac
    let some (_,lhs,_) := (← Lean.Elab.Tactic.getMainTarget).eq? | failure
    let some name := lhs.getAppFn.constName? | failure
    Lean.Elab.Tactic.unfoldTarget name
    Lean.Elab.Tactic.unfoldTarget name
  have hit : s.get ⟨width pre⟩ = c := (reads pre c []).2.1
  have init : (String.mk [c]).get 0 = c := rfl
  simp only [Nat.lt_add_of_pos_right c.utf8Size_pos,dif_pos,hit,init,
    beq_self_eq_true,Bool.true_and]
  simp [String.Pos.addChar_eq]

#print axioms ends
end No.CharSplit

namespace No.GoldValues

private theorem clean (sep : Char) (nd : sep.isDigit = false) (xs : List Nat) :
    ∀ token ∈ xs.map toString, sep ∉ token.data := by
  intro token mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact (DecimalText.punctuation x).1 sep nd

private theorem lines (xs : List Nat) : TextRecord.lines (render xs) = [Compare.words xs] := by
  have term : (render xs).endsWith "\n" = true := CharSplit.ends _ '\n'
  have body : '\n' ∉ (Compare.words xs).data := by
    rw [Compare.words,DecimalText.separated]
    simp only [DecimalText.spaced,List.mem_append,List.mem_flatMap]
    rintro (header | ⟨token,mem,bad⟩)
    · exact (by decide : '\n' ∉ "$values".data) header
    · exact clean '\n' rfl xs token mem ((List.mem_cons.mp bad).resolve_left (by decide))
  have parts : (render xs).splitOn "\n" = [Compare.words xs,""] := by
    apply CharSplit.split_join '\n' (by simp : [Compare.words xs,""] ≠ [])
    simp [body]
  rw [TextRecord.lines,parts,term]
  rfl

private theorem values (xs : List Nat) (small : ∀ x ∈ xs, x < 10^155) :
    TextRecord.decodeValues (Compare.words xs) = some xs := by
  have words : (Compare.words xs).splitOn " " = "$values"::xs.map toString :=
    CharSplit.split_intercalate ' ' (by simp)
      (List.forall_mem_cons.mpr ⟨by decide,clean ' ' rfl xs⟩)
  rw [TextRecord.decodeValues,words]
  suffices (xs.map toString).mapM TextRecord.number = some xs from this
  clear words
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hd,tl⟩ := List.forall_mem_cons.mp small
    have fit : x < 10^160 :=
      Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) (by decide))
    rw [List.map_cons,List.mapM_cons,(RecordLimbs.printed fit).1,ih tl]
    rfl

private theorem full (xs : List Nat) : Boundary.compactFields (render xs) = none := by
  cases h : Boundary.compactFields (render xs) with
  | none => rfl
  | some tokens =>
    obtain ⟨_,_,eq⟩ := Boundary.compactFields_spelling h
    rw [render,String.data_append,Compare.words,DecimalText.separated] at eq
    have ne := congrArg (fun cs => cs[1]?) eq
    exact False.elim ((by decide : (some 'v' : Option Char) ≠ some 'b') ne)

variable {source : String} {p : Record.Plan} {words : List Nat}

theorem record (parsed : TextRecord.decodePlan source = some p)
    (checked : Record.check p words = true) :
    Boundary.record p (render words) = some words := by
  rw [Boundary.record,full]
  simp only [lines]
  exact values words (limits parsed checked).2

/-- The LF-terminated full record recovers the same cells through both the
    arithmetic reader and the proof writer byte boundary. -/
theorem printed (parsed : TextRecord.decodePlan source = some p)
    (checked : Record.check p words = true) :
    Boundary.record p (render words) = some words ∧
    GoldWriterInput.parse source.toUTF8 (render words).toUTF8 = .ok (source,words) :=
  ⟨record parsed checked,accepted (plan_size parsed) (Utf8.roundtrip _) parsed checked⟩

#print axioms record
#print axioms printed
end No.GoldValues
