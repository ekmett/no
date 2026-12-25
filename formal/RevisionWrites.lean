import RevisionReuse

/- A warm publication has two ordered passes. The numeric slot array
   is traversed in declaration order. Supplied spelling updates retain
   their input order. A generated word carries no spelling update. -/
namespace No.TapeRevision
open Record

def numericIds (p : Plan) (h : Snapshot) (xs : Edits) :=
  let index := proposal p h xs
  (List.range p.slots.length).filter fun i => index.slot i != 65535

private def spelling (old : Bank) (e : Nat × Word) : Bool :=
  e.2.token != "" && (old e.1).any fun w => w.digits == e.2.digits && w.token != e.2.token

def spellings (before : Bank) (xs : Edits) :=
  (xs.reverse.filter (spelling before)).map Prod.fst

def spellingIds (p : Plan) (h : Snapshot) := spellings (packed p h).read

variable {p : Plan} {n : Nat} {h : Snapshot} {xs : Edits} {i : Nat}

theorem numericIds_nodup (p h xs) : (numericIds p h xs).Nodup :=
  List.nodup_range.filter _

theorem spellingIds_nodup (h : Snapshot) (input : Complete p n xs) :
    (spellingIds p h xs).Nodup := by
  rw [spellingIds,spellings,List.filter_reverse,List.map_reverse]
  exact (input.valid.unique.sublist (List.filter_sublist.map _)).perm (List.reverse_perm _).symm

private theorem listed (ys : Edits) (i : Nat) :
    i ∈ ys.map Prod.fst ↔ (ys.lookup i).isSome = true := by
  rw [Option.isSome_iff_ne_none,Ne,List.lookup_eq_none_iff]
  simp only [List.mem_map,bne_iff_ne]
  constructor
  · rintro ⟨e,mem,rfl⟩ none
    exact none e mem rfl
  · exact fun some => Classical.byContradiction fun no =>
      some fun e mem eq => no ⟨e,mem,eq.symm⟩

theorem numericIds_iff (h : Snapshot) (input : Complete p n xs) :
    i ∈ numericIds p h xs ↔
      ∃ w, xs.lookup i = some w ∧ contents (packed p h).read i ≠ some w.digits := by
  have mark := input.valid.proposal_slot (p:=p) h i
  rw [Option.isNone_iff_eq_none] at mark
  have nonempty : (proposal p h xs).slot i ≠ 65535 ↔ (proposal p h xs).read i ≠ none :=
    not_congr mark.symm
  rw [numericIds,List.mem_filter,List.mem_range,bne_iff_ne,nonempty,numeric,
    input.valid.lookup,← Option.isSome_iff_ne_none,Option.isSome_iff_exists]
  simp only [Option.filter_eq_some_iff,changed,decide_eq_true_eq]
  exact ⟨And.right,fun hit => ⟨input.valid.inside i
    ((listed xs i).mpr (Option.isSome_iff_exists.mpr ⟨hit.choose,hit.choose_spec.1⟩)),hit⟩⟩

theorem spellingIds_iff (h : Snapshot) (input : Complete p n xs) :
    i ∈ spellingIds p h xs ↔ ∃ w, xs.lookup i = some w ∧ w.token ≠ "" ∧
      ∃ old, (packed p h).read i = some old ∧ old.digits = w.digits ∧ old.token ≠ w.token := by
  rw [spellingIds,spellings,List.filter_reverse,List.map_reverse,List.mem_reverse,listed,
    filtered input.valid.unique,Option.isSome_iff_exists]
  apply exists_congr
  intro w
  rw [Option.filter_eq_some_iff]
  cases hit : (packed p h).read i <;> simp [spelling,hit,bne_iff_ne]

theorem writes_disjoint (h : Snapshot) (input : Complete p n xs) :
    ∀ i ∈ numericIds p h xs, i ∉ spellingIds p h xs := by
  intro i move spell
  obtain ⟨w,read,changed⟩ := (numericIds_iff h input).mp move
  obtain ⟨u,found,_,old,entry,same,_⟩ := (spellingIds_iff h input).mp spell
  cases Option.some.inj (found.symm.trans read)
  exact changed (by simp [contents,entry,same])

theorem empty_token (s : String) : s.isEmpty = true ↔ s = "" := by
  constructor
  · intro empty
    have zero : s.utf8ByteSize = 0 := congrArg String.Pos.byteIdx (eq_of_beq empty)
    obtain ⟨cs⟩ := s
    cases cs with
    | nil => rfl
    | cons c cs =>
      change String.utf8ByteSize.go cs + c.utf8Size = 0 at zero
      have pos := c.utf8Size_pos
      omega
  · rintro rfl
    rfl

theorem numericIds_iff_changed (prior : Session p n h) (input : Complete p n xs) (i : Nat) :
    i ∈ numericIds p h xs ↔ contents (packed p h).read i ≠
      contents (packed p (some (written p h xs))).read i := by
  have ok := prior.prepared input
  have published : (packed p (some (written p h xs))).read =
      requested (packed p h).read xs := ok.installed.2.1
  rw [published]
  constructor
  · intro mem
    have mark := (List.mem_filter.mp mem).2
    exact fun same => bne_iff_ne.mp mark ((ok.unmodified i).mpr same)
  · intro diff
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,bne_iff_ne.mpr
      (fun mark => diff ((ok.unmodified i).mp mark))⟩
    apply input.valid.inside
    rw [listed,Option.isSome_iff_ne_none]
    intro miss
    exact diff (by simp [contents,requested,miss])

theorem spellingIds_iff_changed (prior : Session p n h) (input : Complete p n xs) (i : Nat) :
    i ∈ spellingIds p h xs ↔ contents (packed p h).read i =
      contents (packed p (some (written p h xs))).read i ∧
      ((packed p h).read i).map Word.token ≠
        ((packed p (some (written p h xs))).read i).map Word.token := by
  have published : (packed p (some (written p h xs))).read =
      requested (packed p h).read xs := (prior.prepared input).installed.2.1
  rw [spellingIds_iff h input,published]
  cases entry : xs.lookup i with
  | none => simp [contents,requested,entry]
  | some w =>
    cases old : (packed p h).read i with
    | none => simp [contents,requested,entry,old]
    | some u =>
      by_cases same : u.digits = w.digits <;> by_cases sent : w.token = "" <;>
        simp [contents,requested,entry,old,same,empty_token,sent]

theorem writes_nodup (h : Snapshot) (input : Complete p n xs) :
    (numericIds p h xs ++ spellingIds p h xs).Nodup := by
  rw [List.nodup_append]
  exact ⟨numericIds_nodup ..,spellingIds_nodup h input,
    fun i left _ right eq => writes_disjoint h input i left (eq.symm ▸ right)⟩

theorem numeric_order (p h xs) : (numericIds p h xs).Sublist (List.range p.slots.length) :=
  List.filter_sublist

-- Discarding unchanged generated words affects neither the supplied
-- tokens nor the order of the delayed spelling writes.
theorem spelling_pending (p h xs) :
    spellingIds p h (pending (packed p h).read xs) = spellingIds p h xs := by
  unfold spellingIds spellings
  rw [pending,List.filter_reverse,List.filter_reverse,List.filter_filter]
  apply congrArg (fun ys : Edits => ys.reverse.map Prod.fst)
  apply List.filter_congr
  intro e _
  by_cases sent : e.2.token = ""
  · simp [spelling,sent]
  · have valid : e.2.token.isEmpty = false :=
      Bool.eq_false_iff.mpr (fun eq => sent ((empty_token _).mp eq))
    simp [valid]

theorem spelling_order {text} (h : Snapshot) (read : editsFor p text = some xs) :
    let ds := if RecordText.compact text then Boundary.definitions .opening p else []
    (spellingIds p h xs).Sublist (supplied (Boundary.mask p.slots ds)) := by
  intro ds
  obtain ⟨fields,_,len,sequence⟩ := wire_tokens read
  let delayed := xs.reverse.filter (spelling (packed p h).read)
  let suppliedOnly := fun e : Nat × String => e.2 != ""
  have without : (delayed.map origin).filter suppliedOnly = delayed.map origin := by
    apply List.filter_eq_self.mpr
    intro item hit
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
  have sub : (delayed.map origin).Sublist (xs.reverse.map origin) := List.filter_sublist.map _
  have filtered := sub.filter suppliedOnly
  rw [without,sequence,List.filter_append] at filtered
  have generated : (ds.map (fun d => (d.z,""))).filter suppliedOnly = [] := by
    simp [List.filter_eq_nil_iff,suppliedOnly]
  rw [generated,List.append_nil] at filtered
  have typed := (filtered.trans List.filter_sublist).map Prod.fst
  rw [List.map_fst_zip (Nat.le_of_eq len.symm)] at typed
  simpa [spellingIds,spellings,List.map_map,Function.comp_def,delayed,origin] using typed

theorem writable {old : Edits} (prior : Session p n (some old)) (input : Complete p n xs)
    (mem : i ∈ numericIds p (some old) xs ++ spellingIds p (some old) xs) :
    ∃ w z, (packed p (some old)).read i = some w ∧
      (packed p (some (written p (some old) xs))).read i = some z ∧ z.digits.length = n := by
  have slot : p.slots[i]? = some none := by
    apply (input.coverage _).mp
    rw [listed,Option.isSome_iff_exists]
    rcases List.mem_append.mp mem with num|tok
    · obtain ⟨w,entry,_⟩ := (numericIds_iff _ input).mp num
      exact ⟨w,entry⟩
    · obtain ⟨w,entry,_⟩ := (spellingIds_iff _ input).mp tok
      exact ⟨w,entry⟩
  have before := prior.stored old rfl
  have after := prior.installed input
  obtain ⟨w,first,_⟩ := before.private_word slot
  obtain ⟨z,last,checked⟩ := after.private_word slot
  exact ⟨w,z,(Index.read_build before.valid.fits before.valid.inside before.valid.unique i).trans first,
    (Index.read_build after.valid.fits after.valid.inside after.valid.unique i).trans last,
    checked.1.1⟩

theorem Valid.dense {width : Nat} (ok : Valid width xs) {k : Nat}
    (live : k < (Index.build width xs).entries.size) :
    ∃ i w, (Index.build width xs).read i = some w ∧ (Index.build width xs).slot i = k :=
  Index.dense ok.fits ok.inside ok.unique live

-- The fused walk's result supplies both publication passes. No
-- reconstruction of its skipped compact definitions is needed.
def writesTo (p : Plan) (before : Bank) (s : Overlay) :=
  ((List.range p.slots.length).filter fun i => s.index.slot i != 65535) ++
    spellings before s.updates

def actualIds (p : Plan) (h : Snapshot) := writesTo p (packed p h).read

theorem actualIds_overlay (p h xs) :
    actualIds p h (overlay p h xs) = numericIds p h xs ++ spellingIds p h xs := by
  exact congrArg (numericIds p h xs ++ ·) (spelling_pending p h xs)

theorem actual_spelling (h : Snapshot) (input : Complete p n xs)
    (mem : i ∈ spellingIds p h xs) :
    (Index.build p.slots.length (pending (packed p h).read xs)).read i = xs.lookup i := by
  have sub : ((pending (packed p h).read xs).map Prod.fst).Sublist
      (xs.map Prod.fst) := List.filter_sublist.map _
  obtain ⟨w,entry,sent,_⟩ := (spellingIds_iff h input).mp mem
  rw [Index.read_build input.valid.fits (fun _ h => input.valid.inside _ (sub.subset h))
    (input.valid.unique.sublist sub),pending,filtered input.valid.unique,entry]
  have nonempty : w.token.isEmpty = false :=
    Bool.eq_false_iff.mpr (fun eq => sent ((empty_token _).mp eq))
  simp [Option.filter,nonempty]

#print axioms actualIds_overlay
#print axioms actual_spelling
#print axioms Valid.dense
#print axioms numericIds_iff_changed
#print axioms spellingIds_iff_changed
#print axioms writes_nodup
#print axioms spelling_pending
#print axioms spelling_order
#print axioms writable
end No.TapeRevision
