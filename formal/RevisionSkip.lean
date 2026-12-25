import RevisionInput

/- A compact revision can omit the arithmetic at a defining gate
   when the previous session already supplies both inputs. This
   decision is made before the destination enters the new table. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape

variable {p : Plan} {n : Nat} {h : Snapshot} {xs : Edits} {d : Def} {ds : List Def}

-- The 16-bit marker is equivalent to a missing read for every
-- proposal prefix. No sentinel can alias an actual entry.
theorem Valid.proposal_slot (ok : Valid p.slots.length xs) (h i) :
    ((proposal p h xs).read i).isNone = true ↔ (proposal p h xs).slot i = 65535 := by
  have sub : ((xs.filter (changed (packed p h).read)).map Prod.fst).Sublist
      (xs.map Prod.fst) := List.filter_sublist.map _
  rw [Option.isNone_iff_eq_none,numeric,edits]
  exact (Index.absent_iff ok.fits (fun _ mem => ok.inside _ (sub.subset mem))
    (ok.unique.sublist sub) i).symm

-- In a published session it is the prior slot array itself that
-- controls reuse, even for a plan with no private declarations.
theorem Session.has_slots (prior : Session p n h) :
    (!(packed p h).slots.isEmpty) = ((history p h).isSome && p.slots.contains none) := by
  cases h with
  | none => rfl
  | some old =>
    have complete := prior.stored old rfl
    cases old with
    | nil =>
      have blank : none ∉ p.slots := by
        intro any
        obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp any
        exact List.not_mem_nil ((complete.coverage i).mpr
          ((List.getElem?_eq_getElem inside).trans (congrArg some eq)))
      simp [history,blank,packed,Index.build]
    | cons e es =>
      have someSlot := (complete.coverage e.1).mp List.mem_cons_self
      have inside := (List.getElem?_eq_some_iff.mp someSlot).choose
      have privateSlot := List.mem_of_getElem? someSlot
      simp only [history,packed,Index.build,Index.put,Option.getD_some,Option.map_some]
      split <;> simp [privateSlot,show p.slots.length ≠ 0 by omega]
      simpa using ‹¬(Index.build p.slots.length es).slots.isEmpty = true›

-- The destination is still absent. Testing every gate port for an
-- edit therefore reduces to testing the two input occurrences,
-- including a square, where they coincide.
theorem Building.skip_iff (batch : Building p n (d::ds) xs)
    (slot : p.slots[d.z]? = some none) :
    skips p (history p h) (pending (packed p h).read xs) d.gate = true ↔
      h.isSome = true ∧ (proposal p h xs).slot d.x = 65535 ∧
        (proposal p h xs).slot d.y = 65535 := by
  have empty := batch.valid.proposal_slot (p := p) h
  have missing : xs.lookup d.z = none := by
    apply List.lookup_eq_none_iff.mpr
    rintro ⟨i,w⟩ mem
    have known := ((batch.coverage i).mp (List.mem_map_of_mem mem)).2
    apply bne_iff_ne.mpr
    intro eq
    exact known (List.mem_cons.mpr (.inl eq.symm))
  have untouched : ((proposal p h xs).read d.z).isNone = true := by
    rw [numeric,batch.valid.lookup,missing]
    rfl
  have privateSlot : p.slots.contains none = true :=
    List.contains_iff_mem.mpr (List.mem_of_getElem? slot)
  rw [skips,privateSlot,Bool.and_true,← proposal,Bool.and_eq_true,List.all_eq_true]
  rw [empty] at untouched
  cases op : d.op <;> simp [Def.gate,op,Gate.reads,history,untouched,empty,and_comm]

-- A recomputed output with unchanged digits is neither a numeric
-- replacement nor a new supplied spelling.
theorem unchanged_generated {old : Bank} {i w} (word : old i = some w) (xs) :
    pending old ((i,⟨"",w.digits⟩)::xs) = pending old xs := by
  simp [pending,List.filter_cons,changed,contents,word]
  rfl

theorem Building.reused (batch : Building p n (d::ds) xs) (prior : Session p n h)
    (layout : Layout p n) (gate : d.gate ∈ p.gates) (order : Ordered (d::ds))
    (slot : p.slots[d.z]? = some none)
    (skip : skips p (history p h) (pending (packed p h).read xs) d.gate) :
    ∃ w, (packed p h).read d.z = some w ∧ Checked n w ∧
      compute p.slots.toArray n (Index.build p.slots.length xs) d = some w.digits ∧
      pending (packed p h).read ((d.z,⟨"",w.digits⟩)::xs) = pending (packed p h).read xs := by
  cases h with
  | none => simp [history,skips] at skip
  | some old =>
    let table := packed p (some old)
    have complete := prior.stored old rfl
    obtain ⟨w,found,checked⟩ := complete.private_word slot
    have held : table.read d.z = some w :=
      (Index.read_build complete.valid.fits complete.valid.inside complete.valid.unique _).trans found
    refine ⟨w,held,checked,?_,unchanged_generated held xs⟩
    let data := physical n table (proposal p (some old) xs)
    have unchanged (i) (mem : i ∈ d.gate.reads) :
        view p n (contents table.read) i = view p n data i := by
      have eq := stable (n:=n) skip i mem
      rw [← (batch.prepared prior).proposed] at eq
      exact eq
    have ports : d.x ∈ d.gate.reads ∧ d.y ∈ d.gate.reads := by
      cases op : d.op <;> simp [Def.gate,op,Gate.reads]
    have same : d.result (view p n data) = d.result (view p n (contents table.read)) := by
      cases op : d.op <;>
        simp [Def.result,op,unchanged d.x ports.1,unchanged d.y ports.2]
    have exactGate := (d.holds (view p n (contents table.read))).mp
      (prior.accepted table.read rfl _ gate)
    rw [batch.compute_eq prior layout gate order,same,← exactGate]
    simp only [view,word,slot,contents,held,Option.map_some,Option.getD_some]
    exact digits_iff.mpr ⟨checked.1,rfl⟩

-- A skipped output has no effect on the complete sparse proposal
-- or the eventual commit, even after later definitions are staged.
theorem bypass {i w} (held : (packed p h).read i = some w)
    (later xs : Edits) (n : Nat) (verify : Verify) :
    let fresh := later ++ (i,⟨"",w.digits⟩)::xs
    let skip := later ++ xs
    proposal p h fresh = proposal p h skip ∧
      advance p n h fresh verify = advance p n h skip verify := by
  cases h with
  | none => simp [packed,Index.build,Index.read] at held
  | some old =>
    let bank := (packed p (some old)).read
    have same : pending bank (later ++ (i,⟨"",w.digits⟩)::xs) = pending bank (later ++ xs) := by
      have removed := unchanged_generated held xs
      unfold pending at *
      rw [List.filter_append,List.filter_append,removed]
    unfold bank at same
    simp only [advance,written,proposal,same,and_self]

#print axioms bypass
#print axioms Building.skip_iff
#print axioms unchanged_generated
#print axioms Building.reused
end No.TapeRevision
