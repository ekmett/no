import WordViews

/- Reclaim a temporary calculation while retaining just one returned
   integer. A word escaping from the reclaimed suffix must be resolved
   before its address can be reused. -/
namespace No.WordPool
open SharedCalc.Pooled Centered Arithmetic

def reclaimed (w : Word) (mark : Nat) :=
  escaped w && decide (mark ≤ (w.head?.getD 0).toNat)

def Store.rewindKeep (s : Store) (h : Hash) (mark : Nat) (w : Word) :
    Option (Word × Store) := do
  if reclaimed w mark then
    let cell ← s.values[(w.head?.getD 0).toNat]?
    return (s.rewind h mark).assign h cell.limbs cell.negative
  return (w,s.rewind h mark)

variable {s t : Store} {h : Hash} {w : Word} {z : Int} {mark : Nat}

private theorem before (live : History h s) (bound : mark ≤ s.values.size) :
    let t := s.rewind h mark
    History h t ∧ t.values.size = mark ∧ Preserves t.values s.values := by
  obtain ⟨same,ok⟩ := live.copy_eq mark bound
  refine ⟨ok,?_⟩
  rw [← same,Store.copy]
  constructor
  · simp [Nat.min_eq_left bound]
  · intro i e read
    simp [List.getElem?_take] at read
    exact read.2

private theorem stale (live : History h s) (held : Live s w z) :
    ¬ Live (s.rewind h mark) w z ↔ reclaimed w mark := by
  obtain ⟨size,x,found,eq⟩ := held
  have read := live.scope found mark
  simp only [reclaimed,Bool.and_eq_true,decide_eq_true_eq]
  split at read
  · next gone =>
    exact ⟨fun _ => gone,fun _ ⟨_,_,got,_⟩ => by rw [read] at got;contradiction⟩
  · next stays =>
    exact ⟨fun no => (no ⟨size,x,read,eq⟩).elim,fun bad => (stays bad).elim⟩

private theorem address (live : History h s) (held : Live s w z) (tag : escaped w) :
    w = index (w.head?.getD 0).toNat ∧ (w.head?.getD 0).toNat < s.values.size := by
  obtain ⟨size,x,seen,eq⟩ := held
  cases addr : s.values[(w.head?.getD 0).toNat]? with
  | none => simp [read,tag,addr] at seen
  | some e =>
    have found := index_read (w.head?.getD 0).toNat_lt addr false
    refine ⟨(live.same size rfl seen found).mpr ?_,(Array.getElem?_eq_some_iff.mp addr).choose⟩
    simp [read,tag,addr] at seen
    rw [← seen]

-- A result that is new to a one-entry extension must occupy its
-- unique new slot, irrespective of collisions on the way there.
private theorem newest (growth : Growth h s t 1) (held : Live t w z)
    (new : ¬ Live s w z) : w = index s.values.size ∧ t.values.size = s.values.size+1 := by
  have gone := (stale growth.live held (mark:=s.values.size)).mp (by rwa [growth.restore])
  obtain ⟨tag,lower⟩ := Bool.and_eq_true_iff.mp gone
  have low := of_decide_eq_true lower
  obtain ⟨raw,upper⟩ := address growth.live held tag
  have limit := growth.limit
  have exactSlot : (w.head?.getD 0).toNat = s.values.size := by omega
  exact ⟨raw.trans (congrArg index exactSlot),by omega⟩

def afterKeep (w : Word) (mark : Nat) :=
  if reclaimed w mark then index mark else w

theorem History.rewind_keep (live : History h s) (bound : mark ≤ s.values.size)
    (held : Live s w z) :
    ∃ t, s.rewindKeep h mark w = some (afterKeep w mark,t) ∧
      Live t (afterKeep w mark) z ∧ Growth h (s.rewind h mark) t 1 ∧
      t.values.size = mark + (reclaimed w mark).toNat ∧
      (reclaimed w mark = false → t = s.rewind h mark) := by
  obtain ⟨ok,size,prior⟩ := before live bound
  by_cases tag : reclaimed w mark
  · have lost := (stale live held).mpr tag
    obtain ⟨escapedWord,high⟩ := Bool.and_eq_true_iff.mp tag
    have room : (s.rewind h mark).values.size < radix := by
      rw [size]
      exact Nat.lt_of_le_of_lt (of_decide_eq_true high) (w.head?.getD 0).toNat_lt
    obtain ⟨width,cell,found,denote⟩ := held
    cases addr : s.values[(w.head?.getD 0).toNat]? with
    | none => simp [read,escapedWord,addr] at found
    | some entry =>
      have lookup : read s.values w false =
          some (field false entry.negative (.pooled entry.limbs)) := by
        simp [read,escapedWord,addr]
      have trim : (AnswerKey.Digits.pooled entry.limbs).Valid := (live.canonical lookup).1
      cases Option.some.inj (lookup.symm.trans found)
      have exactValue : integer entry.limbs entry.negative = z := by
        have value := congrArg Prod.fst denote
        cases sign : entry.negative <;> rw [sign] at value <;> exact value
      have write := allocated ok room (z,false)
      rw [materialize_eq,← exactValue,← assign_eq h _ trim] at write
      rw [exactValue] at write
      cases saved : (s.rewind h mark).assign h entry.limbs entry.negative with
      | mk u t =>
        rw [saved] at write
        obtain ⟨result,growth⟩ := write
        have kept : Live t u z := result
        have new : ¬ Live (s.rewind h mark) u z := by
          intro old
          have origin : Live s w z := ⟨width,_,lookup,denote⟩
          have same : w = u := (SharedCalc.Pooled.same live origin (old.kept prior)).mpr rfl
          exact lost (same.symm ▸ old)
        obtain ⟨address,count⟩ := newest growth kept new
        rw [size] at address count
        subst u
        exact ⟨t,by simp [Store.rewindKeep,afterKeep,tag,addr,saved],
          by simpa [afterKeep,tag] using kept,growth,by simpa [tag] using count,by simp [tag]⟩
  · have old : Live (s.rewind h mark) w z := by
      obtain ⟨size,x,read,same⟩ := held
      exact ⟨size,x,live.provenance read (by simpa [reclaimed] using tag)
        (fun _ _ prev => prev),same⟩
    exact ⟨s.rewind h mark,by simp [Store.rewindKeep,afterKeep,tag],
      by simpa [afterKeep,tag] using old,Growth.refl ok _,by simp [size,Bool.eq_false_iff.mpr tag],
      fun _ => rfl⟩

-- A reclaimed value can still return at its old address when it was
-- already the first entry after the mark. Later entries move.
theorem History.moved (live : History h s) (held : Live s w z) (mark) :
    afterKeep w mark ≠ w ↔ escaped w ∧ mark < (w.head?.getD 0).toNat := by
  by_cases high : reclaimed w mark
  · obtain ⟨tag,above⟩ := Bool.and_eq_true_iff.mp high
    have lower := of_decide_eq_true above
    have fit := Nat.lt_of_le_of_lt lower (w.head?.getD 0).toNat_lt
    have eq : mark.toUInt64.toNat = mark := Nat.mod_eq_of_lt fit
    rw [afterKeep,if_pos high]
    constructor
    · intro ne
      refine ⟨tag,?_⟩
      apply Classical.byContradiction
      intro bad
      have same : (w.head?.getD 0).toNat = mark := by omega
      exact ne ((congrArg index same.symm).trans (address live held tag).1.symm)
    · rintro ⟨_,above⟩ same
      have raw := congrArg (fun k : Word => (k.head?.getD 0).toNat) same
      simp [index,eq] at raw
      omega
  · have safe : ¬(escaped w ∧ mark < (w.head?.getD 0).toNat) :=
      fun hit => high (Bool.and_eq_true_iff.mpr ⟨hit.1,decide_eq_true (Nat.le_of_lt hit.2)⟩)
    simp [afterKeep,high,safe]

-- Keeping one result never authorizes another reference into the
-- discarded suffix, even if its address was immediately reused.
theorem saved {cost} (trial : Growth h s t cost) (held : Live t w z) :
    ∃ u, t.rewindKeep h s.values.size w = some (afterKeep w s.values.size,u) ∧
      Live u (afterKeep w s.values.size) z ∧ Growth h s u 1 ∧
      ∀ v y, Live t v y →
        (Live u v y ↔ reclaimed v s.values.size = false ∨
          (v = w ∧ afterKeep w s.values.size = w)) := by
  obtain ⟨u,call,current,growth,_,unchanged⟩ := trial.live.rewind_keep trial.monotone held
  rw [trial.restore] at growth unchanged
  refine ⟨u,call,current,growth,?_⟩
  intro v y named
  have gone := stale trial.live named (mark:=s.values.size)
  rw [trial.restore] at gone
  constructor
  · intro kept
    by_cases goneNow : reclaimed v s.values.size
    · have missing := gone.mpr goneNow
      have atMark := (newest growth kept missing).1
      have escapedNow : reclaimed w s.values.size := by
        cases old : reclaimed w s.values.size
        · exact (missing (unchanged old ▸ kept)).elim
        · rfl
      have alias : afterKeep w s.values.size = v := by rw [afterKeep,if_pos escapedNow,atMark]
      have equal : z = y := (SharedCalc.Pooled.same growth.live current kept).mp alias
      have identity : w = v := (SharedCalc.Pooled.same trial.live held named).mpr equal
      exact .inr ⟨identity.symm,alias.trans identity.symm⟩
    · exact .inl (Bool.eq_false_iff.mpr goneNow)
  · rintro (old|⟨rfl,id⟩)
    · have before : Live s v y := Classical.byContradiction fun bad =>
        (Bool.eq_false_iff.mp old) (gone.mp bad)
      exact before.kept growth.same
    · have same : z = y := (SharedCalc.Pooled.same trial.live held named).mp rfl
      rwa [id,same] at current

-- Host narrowing is immaterial for an inline word. For a live
-- address the existing allocation already fits in a host index.
theorem History.host_guard (live : History h s) (held : Live s w z)
    {bits} (fits : s.values.size ≤ 2^bits) (mark : Nat) :
    (escaped w && decide (mark ≤ (w.head?.getD 0).toNat % 2^bits)) = reclaimed w mark := by
  by_cases tag : escaped w
  · have small := Nat.lt_of_lt_of_le (address live held tag).2 fits
    rw [Nat.mod_eq_of_lt small,reclaimed]
  · simp [reclaimed,tag]

-- In a retained search window only the base is a pooled word. The
-- caller may use its original offsets in any order, including the
-- high endpoint, after dropping the temporary comparison table.
theorem window {cost} (trial : Growth h s t cost) (held : Live t w z)
    (room : s.values.size + 2 ≤ radix) :
    ∃ u, t.rewindKeep h s.values.size w = some (afterKeep w s.values.size,u) ∧
      Growth h s u 1 ∧ ∀ i : UInt64, ∃ v next,
        operation h u .add (afterKeep w s.values.size) (single i) = some (v,next) ∧
        Live next v (z+i.toNat) ∧ Growth h s next 2 := by
  obtain ⟨u,call,base,growth,_⟩ := saved trial held
  refine ⟨u,call,growth,fun i => ?_⟩
  have size := growth.limit
  obtain ⟨v,next,step,value,extra⟩ := applied growth.live (by omega) .add base (literal u i)
  exact ⟨v,next,step,value,growth.compose extra⟩

#print axioms History.rewind_keep
#print axioms History.moved
#print axioms saved
#print axioms History.host_guard
#print axioms window
end No.WordPool
