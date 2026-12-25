import RevisionWrites

/- The parse counter is determined by changed spellings at the
   supplied IDs. Fresh compact destinations can change the published
   digits without consuming any token. -/
namespace No.TapeRevision
open Record

def inputIds (p : Plan) (text : String) : List Nat :=
  let ds := if RecordText.compact text then Boundary.definitions .opening p else []
  supplied (Boundary.mask p.slots ds)

-- The exact parse requests for a successful batch, using the same
-- tokenization and per-wire cache test as the fused walk.
def parses (p : Plan) (before : Bank) (text : String) : Option (List Nat) := do
  let tokens ← RecordText.tokens (RecordText.compact text) text
  let ids := inputIds p text
  guard (tokens.length = ids.length)
  return ((ids.zip tokens).filter fun e => (cachedToken before e).isNone).map Prod.fst

def parsedIds (p : Plan) (h : Snapshot) := parses p (packed p h).read

variable {p : Plan} {n : Nat} {h : Snapshot} {xs : Edits} {source text : String}

private theorem token_miss (prior : Session p n h) (input : Complete p n xs)
    {i : Nat} {w : Word} (mem : (i,w) ∈ xs) (sent : w.token ≠ "") :
    (cachedToken (packed p h).read (i,w.token)).isNone = true ↔
      i ∈ numericIds p h xs ++ spellingIds p h xs := by
  rw [List.mem_append,numericIds_iff h input,spellingIds_iff h input,
    at_slot input.valid.unique mem]
  cases hit : (packed p h).read i with
  | none => simp [cachedToken,contents,hit]
  | some old =>
    by_cases same : w.token = old.token
    · have eq := same_spelling (prior.retained hit) (input.checked (i,w) mem) sent same.symm
      change old.digits = w.digits at eq
      simp [cachedToken,contents,hit,eq,← same,sent,Option.filter]
    · by_cases digits : old.digits = w.digits <;>
        simp [cachedToken,contents,hit,same,Ne.symm same,sent,Option.filter,digits]

private theorem parse_filter (accepted : editsFor p text = some xs)
    (keep : Nat → Bool)
    (matchesWire : ∀ i w, (i,w) ∈ xs → w.token ≠ "" →
      (cachedToken (packed p h).read (i,w.token)).isNone = keep i) :
    parsedIds p h text = some ((inputIds p text).filter keep) := by
  obtain ⟨tokens,read,assembled⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨len,sequence⟩ := origins assembled
  have size : tokens.length = (inputIds p text).length := len
  let ids := inputIds p text
  have same (e : Nat × String) (member : e ∈ ids.zip tokens) :
      (cachedToken (packed p h).read e).isNone = keep e.1 := by
    have supplied := supplied_tokens assembled e member
    have present : e ∈ xs.reverse.map origin := by
      rw [sequence]
      exact List.mem_append_left _ member
    obtain ⟨⟨i,w⟩,mem,rfl⟩ := List.mem_map.mp present
    exact matchesWire i w (List.mem_reverse.mp mem) supplied
  rw [parsedIds,parses,read]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,if_pos size,Option.pure_def]
  have lift := List.filter_congr (p := fun e => (cachedToken (packed p h).read e).isNone)
    (q := keep ∘ Prod.fst) same
  rw [lift,← List.filter_map,List.map_fst_zip (Nat.le_of_eq size.symm)]

theorem Session.parsed_eq {s : Overlay} (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some s) :
    parsedIds p h text = some ((inputIds p text).filter (actualIds p h s).contains) := by
  rw [prior.attempt_eq plan] at passed
  obtain ⟨mapped,_⟩ := Option.filter_eq_some_iff.mp passed
  obtain ⟨xs,accepted,rfl⟩ := Option.map_eq_some_iff.mp mapped
  have input := edits_complete plan accepted
  rw [actualIds_overlay]
  apply parse_filter accepted
  intro i w mem sent
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  exact token_miss prior input mem sent

-- Read the counter directly from the two committed banks. Only a
-- supplied spelling participates. A numeric change at a generated
-- destination is outside this subsequence.
theorem Session.parsed_count {s : Overlay} (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some s)
    (verify : Verify)
    (verified : let data := physical (p.width/16) (packed p h) s.index
      verify (body p (p.width/16) data) (view p (p.width/16) data) = true) :
    let post := finish p h (attempt p h text).output verify
    let before := packed p h
    let after := packed p post
    let changed := fun i => (before.read i).map Word.token != (after.read i).map Word.token
    parsedIds p h text = some ((inputIds p text).filter changed) ∧
      (parsedIds p h text).map List.length = some ((inputIds p text).countP changed) := by
  intro post before after changed
  suffices order : parsedIds p h text = some ((inputIds p text).filter changed) by
    exact ⟨order,by rw [order,List.countP_eq_length_filter]; rfl⟩
  rw [prior.attempt_eq plan] at passed
  obtain ⟨mapped,valid⟩ := Option.filter_eq_some_iff.mp passed
  obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp mapped
  have input := edits_complete plan read
  have prepared := prior.prepared input
  have checked := (prior.check_eq prepared).symm.trans valid
  have committed : after.read = requested before.read xs := by
    unfold after post
    rw [prior.submit_eq plan,read,TapeRevision.step,advance]
    simp only [overlay] at verified
    simp only [checked,verified,Bool.and_self,↓reduceIte]
    exact prepared.installed.2.1
  apply parse_filter read
  intro i w mem sent
  unfold changed
  rw [committed,requested,at_slot input.valid.unique mem]
  have token : w.token.isEmpty = false :=
    Bool.eq_false_iff.mpr (fun eq => sent ((empty_token _).mp eq))
  unfold before
  cases old : (packed p h).read i with
  | none => simp [cachedToken,old,token]
  | some previous =>
    by_cases same : w.token = previous.token
    · simp [cachedToken,old,token,sent,← same,Option.filter]
    · simp [cachedToken,old,token,sent,same,Ne.symm same,Option.filter]

#print axioms Session.parsed_eq
#print axioms Session.parsed_count
end No.TapeRevision
