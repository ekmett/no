import RevisionPublish

/- Address a word in either bank independently. Even on a 32-bit
   host the exclusive byte offset fits in a signed pointer difference. -/
namespace No.TapeRevision
open Record

-- Private arenas use one u16 per radix-65536 digit. Arithmetic still
-- uses UInt64, including high scratch coefficients before carry.
abbrev digitBytes : Nat := 2

def Addressed (n : Nat) (m : Memory) :=
  ∀ i, m.slot i ≠ 65535 → m.slot i < m.2.tokens.size ∧
    (m.slot i+1)*n ≤ m.2.limbs.size ∧ digitBytes*((m.slot i+1)*n) < 2^31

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
    digitBytes*((t.slot i+1)*n) < 2^31
  unfold t
  rw [tokens,limbs]
  refine ⟨range,Nat.mul_le_mul_right n range,?_⟩
  have bounded : t.slot i + 1 ≤ 2^16 := by
    unfold Index.slot
    exact UInt16.toNat_lt _
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left digitBytes (Nat.mul_le_mul bounded limit)) (by decide)

-- These are logical lengths of initialized arrays and the packed
-- wire payload. The allocator may reserve additional capacity.
structure Within (count n : Nat) (m : Memory) : Prop where
  addressed : Addressed n m
  declared : count ≤ 4096
  limit : n ≤ 32
  slots : m.1.size ≤ count
  tokens : m.2.tokens.size ≤ count
  limbs : m.2.limbs.size = m.2.tokens.size * n
  room : ∀ i, i < count → m.slot i = 65535 → m.2.tokens.size < count
  slotBytes : 2*m.1.size < 2^31
  limbBytes : digitBytes*m.2.limbs.size < 2^31
  payloadBytes : 2*count*n < 2^31

theorem Valid.within {count n : Nat} {xs : Edits} (ok : Valid count xs)
    (sizes : Uniform n xs) (bound : count ≤ 4096) (limit : n ≤ 32) :
    Within count n (image (Index.build count xs)) := by
  obtain ⟨shape,length,_⟩ := Index.layout ok.fits ok.inside ok.unique
  have total := (Index.partition ok.inside ok.unique).length_eq
  simp only [List.length_append,List.length_map,List.length_range] at total
  obtain ⟨tokens,limbs⟩ := aligned count sizes
  have slots : (Index.build count xs).slots.size ≤ count := by
    rcases shape with blank|full
    · simp [show (Index.build count xs).slots = #[] by simpa using blank]
    · exact Nat.le_of_eq full
  have fitting : (Index.build count xs).entries.size ≤ count := by omega
  refine ⟨ok.addressed sizes limit,bound,limit,slots,Nat.le_trans (Nat.le_of_eq tokens) fitting,
    ?_,?_,?_,?_,?_⟩
  · simp only [image,limbs,tokens]
  · intro i inside absent
    have missing := (Index.absent_iff ok.fits ok.inside ok.unique i).mp absent
    rw [Index.read_build ok.fits ok.inside ok.unique] at missing
    have free : i ∉ xs.map Prod.fst := by
      intro mem
      obtain ⟨e,hit,same⟩ := List.mem_map.mp mem
      exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp missing e hit) same.symm
    have available : 0 < ((List.range count).filter fun j => !(xs.map Prod.fst).contains j).length := by
      apply List.length_pos_iff.mpr
      apply List.ne_nil_of_mem (a:=i)
      simp [inside,free]
    simp only [image,tokens,length]
    omega
  · unfold image; dsimp only; omega
  · simp only [image,limbs]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left digitBytes (Nat.mul_le_mul (Nat.le_trans fitting bound) limit))
      (by decide)
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 bound) limit) (by decide)

theorem Valid.within_filter {count n : Nat} {xs : Edits} (ok : Valid count xs)
    (sizes : Uniform n xs) (bound : count ≤ 4096) (limit : n ≤ 32)
    (keep : Nat × Word → Bool) :
    Within count n (image (Index.build count (xs.filter keep))) := by
  have sub : ((xs.filter keep).map Prod.fst).Sublist (xs.map Prod.fst) :=
    List.filter_sublist.map _
  exact Valid.within ⟨ok.fits,fun _ mem => ok.inside _ (sub.subset mem),
    ok.unique.sublist sub⟩ (fun _ mem => sizes _ (List.mem_filter.mp mem).1) bound limit

-- When a full token vector needs to grow, the same request reserves
-- space for the token and its limbs. Its first new slot fits in u16.
theorem Within.reserve {count n m i} (ok : Within count n m) (inside : i < count)
    (absent : m.slot i = 65535) :
    let k := m.2.tokens.size
    let more := min (max k 4) (count-k)
    0 < more ∧ k + more ≤ count ∧ k.toUInt16.toNat = k ∧ k ≠ 65535 ∧
      digitBytes*(m.2.limbs.size + more*n) < 2^31 := by
  intro k more
  have room := ok.room i inside absent
  have cap := ok.declared
  have enough : 0 < more ∧ k + more ≤ count := by unfold more k; omega
  have small : k < 65536 := by omega
  refine ⟨enough.1,enough.2,by simp [Nat.toUInt16,Nat.mod_eq_of_lt small],by omega,?_⟩
  rw [ok.limbs,← Nat.add_mul]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left digitBytes (Nat.mul_le_mul (Nat.le_trans enough.2 cap) ok.limit)) (by decide)

theorem Session.retainedWithin {p n h} (prior : Session p n h)
    (bound : p.slots.length ≤ 4096) (limit : n ≤ 32) :
    Within p.slots.length n (image (packed p h)) := by
  cases h with
  | none =>
    have ok : Valid p.slots.length [] := ⟨by omega,by simp,by simp⟩
    exact ok.within (by simp [Uniform]) bound limit
  | some old =>
    have saved := prior.stored old rfl
    exact saved.valid.within saved.sized bound limit

theorem Session.within {p : Plan} {h : Snapshot} {text source : String} {s : Overlay}
    (prior : Session p (p.width/16) h) (plan : TextRecord.decodePlan source = some p)
    (passed : (attempt p h text).output = some s) :
    Within p.slots.length (p.width/16) (image (packed p h)) ∧
    Within p.slots.length (p.width/16) (image s.index) := by
  obtain ⟨_,_,_,_,bound,_⟩ := TextRecord.decoded_layout plan
  have limit := (layout_of_plan plan).bound
  rw [prior.attempt_eq plan] at passed
  obtain ⟨mapped,_⟩ := Option.filter_eq_some_iff.mp passed
  obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp mapped
  have input := edits_complete plan read
  refine ⟨prior.retainedWithin bound limit,?_⟩
  simp only [overlay,numeric,edits]
  exact input.valid.within_filter input.sized bound limit _

theorem Session.offsets {p : Plan} {h : Snapshot} {text source : String} {s : Overlay}
    (prior : Session p (p.width/16) h) (plan : TextRecord.decodePlan source = some p)
    (passed : (attempt p h text).output = some s) :
    Addressed (p.width/16) (image (packed p h)) ∧ Addressed (p.width/16) (image s.index) := by
  obtain ⟨before,proposed⟩ := prior.within plan passed
  exact ⟨before.addressed,proposed.addressed⟩

#print axioms Valid.within
#print axioms Within.reserve
#print axioms Session.offsets
end No.TapeRevision
