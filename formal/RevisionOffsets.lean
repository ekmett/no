import RevisionPublish

/- Address a word in either bank independently. Even on a 32-bit
   host the exclusive byte offset fits in a signed pointer difference. -/
namespace No.TapeRevision
open Record

def Addressed (n : Nat) (m : Memory) :=
  ∀ i, m.slot i ≠ 65535 → m.slot i < m.2.tokens.size ∧
    (m.slot i+1)*n ≤ m.2.limbs.size ∧ 8*((m.slot i+1)*n) < 2^31

theorem Valid.addressed {width n : Nat} {xs : Edits} (ok : Valid width xs)
    (sizes : Uniform n xs) (limit : n ≤ 32) : Addressed n (image (Index.build width xs)) := by
  intro i live
  let t := Index.build width xs
  have present : t.read i ≠ none :=
    fun missing => live ((Index.absent_iff ok.fits ok.inside ok.unique i).mpr missing)
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr present)
  have range := (ok.stored sizes hit).1
  obtain ⟨tokens,limbs⟩ := aligned width sizes
  change t.slot i < (store t).tokens.size ∧ (t.slot i+1)*n ≤ (store t).limbs.size ∧
    8*((t.slot i+1)*n) < 2^31
  unfold t
  rw [tokens,limbs]
  refine ⟨range,Nat.mul_le_mul_right n range,?_⟩
  have bounded : t.slot i + 1 ≤ 2^16 := by
    unfold Index.slot
    exact UInt16.toNat_lt _
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.mul_le_mul bounded limit)) (by decide)

theorem Session.offsets {p : Plan} {h : Snapshot} {text source : String} {s : Overlay}
    (prior : Session p (p.width/16) h) (plan : TextRecord.decodePlan source = some p)
    (passed : (attempt p h text).output = some s) :
    Addressed (p.width/16) (image (packed p h)) ∧ Addressed (p.width/16) (image s.index) := by
  have limit := (layout_of_plan plan).bound
  rw [prior.attempt_eq plan] at passed
  obtain ⟨mapped,_⟩ := Option.filter_eq_some_iff.mp passed
  obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp mapped
  have input := edits_complete plan read
  constructor
  · cases h with
    | none =>
      intro i live
      exact absurd (by simp [Memory.slot,image,packed,Index.build]) live
    | some old =>
      have saved := prior.stored old rfl
      exact saved.valid.addressed saved.sized limit
  · simp only [overlay,numeric,edits]
    have sub : ((xs.filter (changed (packed p h).read)).map Prod.fst).Sublist
        (xs.map Prod.fst) := List.filter_sublist.map _
    exact Valid.addressed ⟨input.valid.fits,fun _ mem => input.valid.inside _ (sub.subset mem),
      input.valid.unique.sublist sub⟩ (fun _ mem => input.sized _ (List.mem_filter.mp mem).1) limit

#print axioms Session.offsets
end No.TapeRevision
