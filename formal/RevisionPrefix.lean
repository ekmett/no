import RevisionHistory

/- Bound each proposal reached during decoding or the gate walk,
   including those preceding a rejection. Every stopped traversal
   uses the same omission mask as the complete plan. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape

variable {p : Plan} {h : Snapshot} {n : Nat} {xs : Edits} {s : Overlay}
  {ds : List Def} {seen : Std.HashSet Nat} {events : Array Event} {gs rest : List Gate}

-- Keep the full suffix in the omission mask. A skipped destination
-- can still be represented by a logical update with unchanged digits.
private theorem compact_prefix (prior : Session p n h) (layout : Layout p n)
    (inside : gs ⊆ p.gates)
    (steps : ds = Boundary.scan .opening p.slots.toArray (gs ++ rest) seen)
    (order : Ordered ds) (vars : ∀ i ∈ ds.map Def.z, p.slots[i]? = some none)
    (batch : Building p n ds xs)
    (done : (walk p n (reader p h) p.slots.toArray true gs seen (overlay p h xs) events).output =
      some s) : ∃ ys tail, Building p n tail ys ∧ s = overlay p h ys := by
  induction gs generalizing seen ds xs events with
  | nil =>
    cases done
    exact ⟨xs,ds,batch,rfl⟩
  | cons g gs ih =>
    let rem := Boundary.scan .opening p.slots.toArray (gs ++ rest) (seen.insertMany g.reads)
    have step : ds = (match Boundary.select .opening p.slots.toArray seen g with
        | none => rem | some d => d :: rem) := by
      rw [steps,List.cons_append,Boundary.scan,Boundary.collectGates]
      cases Boundary.select .opening p.slots.toArray seen g <;> rfl
    clear steps
    have gate : g ∈ p.gates := inside List.mem_cons_self
    have more : gs ⊆ p.gates := fun _ x => inside (List.mem_cons_of_mem _ x)
    rw [walk] at done
    simp only [↓reduceIte] at done
    cases pick : Boundary.select .opening p.slots.toArray seen g with
    | none =>
      rw [pick] at step done
      change ds = rem at step
      subst ds
      rw [visit_plain] at done
      cases pass : (overlay p h xs).checkOne p n (reader p h) g with
      | false => simp [pass] at done
      | true =>
        simp only [pass,↓reduceIte] at done
        exact ih more rfl order vars batch done
    | some d =>
      rw [pick] at step done
      change ds = d::rem at step
      subst ds
      have agree := (Boundary.selected pick).1
      subst g
      obtain ⟨slot,later⟩ := List.forall_mem_cons.mp vars
      rw [batch.generate_eq prior layout gate order slot] at done
      cases got : compute p.slots.toArray n (Index.build p.slots.length xs) d with
      | none => rw [got] at done; contradiction
      | some out =>
        rw [got] at done
        rw [batch.compute_eq prior layout gate order] at got
        have next := batch.push slot order (digits_iff.mp got).1
        exact ih more rfl order.2.2.2 later next done

variable {m : Memory} {source text : String} {k : Nat} {fields : List String} {compact : Bool}

def Memory.inputPrefix (m : Memory) (p : Plan) (compact : Bool) (fields : List String) (k : Nat) :=
  let n := p.width/16
  let ds := if compact then Boundary.definitions .opening p else []
  (suppliedPrefix p n (m.read n) ds fields k).map ((m.base n).initial p)

def Memory.gatePrefix (m : Memory) (p : Plan) (text : String) (k : Nat) :=
  (fromLine (runGates p (m.base (p.width/16)) (p.gates.take k)) text).getD ⟨#[],none⟩

theorem gate_end (m p text) :
    Memory.gatePrefix m p text p.gates.length = Memory.attempt m p text := by
  rw [Memory.gatePrefix,List.take_length,Memory.ordinary]
  rfl

-- Whenever the gate walk starts, the whole token prefix is exactly
-- its initial proposal, independent of how many gates later succeed.
theorem tokens_at_start
    (lexed : RecordText.tokens (RecordText.compact text) text = some fields)
    (started : (m.gatePrefix p text 0).output = some s) :
    m.inputPrefix p (RecordText.compact text) fields fields.length = some s := by
  rw [Memory.gatePrefix,fromLine,lexed,Option.bind_some,List.take_zero] at started
  cases got : runGates p (m.base (p.width/16)) [] (RecordText.compact text) fields with
  | none => rw [got] at started; contradiction
  | some trace =>
    rw [got] at started
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨xs,read,done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    have all := supplied_complete _ _ _ _ _ _ read
    unfold Memory.inputPrefix
    dsimp only
    rw [show (m.base (p.width/16)).read = m.read (p.width/16) from rfl] at all
    rw [all]
    exact started

def Represents (p : Plan) (h : Snapshot) (s : Overlay) :=
  ∃ xs, Valid p.slots.length xs ∧ (∀ e ∈ xs, Checked (p.width/16) e.2) ∧
    (∀ i ∈ xs.map Prod.fst, p.slots[i]? = some none) ∧ s = overlay p h xs

private theorem input_shape (saved : Retained p h m) (bound : p.slots.length < 65535)
    (ok : m.inputPrefix p compact fields k = some s) : Represents p h s := by
  simp only [Memory.inputPrefix,saved.reader,saved.base_eq] at ok
  obtain ⟨batch,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨valid,checked,only⟩ := saved.valid.supplied_prefix bound read
  exact ⟨batch,valid,checked,only,initial_eq ..⟩

theorem gate_shape (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p)
    (done : (m.gatePrefix p text k).output = some s) : Represents p h s := by
  rw [Memory.gatePrefix,saved.base_eq] at done
  cases got : fromLine (runGates p (reader p h) (p.gates.take k)) text with
  | none => rw [got] at done; contradiction
  | some trace =>
    rw [got] at done
    obtain ⟨mode,tokens,run⟩ := fromLine_inv got
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨xs,start,complete⟩ := Option.bind_eq_some_iff.mp tail
    cases complete
    rw [reader_read,saved.valid.cached_eq] at start
    obtain ⟨_,_,_,_,width,_⟩ := TextRecord.decoded_layout plan
    have input := initial (by omega : p.slots.length < 65535) start
    rw [initial_eq,Option.getD_some] at done
    cases mode with
    | false =>
      rw [walk_full] at done
      obtain ⟨same,_⟩ := Option.filter_eq_some_iff.mp done
      exact ⟨xs,input.valid,input.checked,
        fun i hit => ((input.coverage i).mp hit).1,(Option.some.inj same).symm⟩
    | true =>
      obtain ⟨ys,_,stage,equal⟩ := compact_prefix (rest := p.gates.drop k)
        saved.valid (layout_of_plan plan) (List.take_sublist k p.gates).subset
        (by rw [List.take_append_drop]; rfl) (Boundary.ordered .opening p)
        (Boundary.private_slot .opening p) input done
      exact ⟨ys,stage.valid,stage.checked,
        fun i hit => ((stage.coverage i).mp hit).1,equal⟩

private theorem widen_narrow {ds : Words} (fit : Fits n ds) :
    (ds.map UInt64.toUInt16).map UInt16.toUInt64 = ds := by
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id ds)
  apply List.map_congr_left
  intro d hit
  exact UInt64.toNat_inj.mp ((UInt16.toNat_toUInt64 _).trans
    ((UInt64.toNat_toUInt16 _).trans (Nat.mod_eq_of_lt (fit.2 d hit))))

-- The comparison happens before staging a supplied or generated
-- candidate. Its used slice fits one [u16; 32] conversion buffer.
theorem Retained.narrow (saved : Retained p h m) (limit : p.width/16 ≤ 32)
    (i : Nat) {w : Word} (fit : Fits (p.width/16) w.digits) :
    let short := w.digits.map UInt64.toUInt16
    digitBytes * short.length ≤ 64 ∧
    ((contents (m.read (p.width/16)) i).map (List.map UInt64.toUInt16) = some short ↔
      changed (packed p h).read (i,w) = false) := by
  intro short
  constructor
  · simp only [short,List.length_map,fit.1]
    exact Nat.mul_le_mul_left digitBytes limit
  · rw [saved.reader]
    cases read : (packed p h).read i with
    | none => simp [contents,changed,read]
    | some old =>
      simp [contents,changed,read,short]
      refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
      have same := congrArg (List.map UInt16.toUInt64) eq
      rwa [widen_narrow (saved.valid.retained read).1,widen_narrow fit] at same

-- Storage.limbs is the logical arithmetic view. The actual private
-- arena narrows each checked digit and widens it only when read.
def Restores (m : Memory) :=
  (m.2.limbs.map UInt64.toUInt16).map UInt16.toUInt64 = m.2.limbs

private theorem restore_image (width : Nat) (checked : ∀ e ∈ xs, Checked n e.2) :
    Restores (image (Index.build width xs)) := by
  change ((arena _).map UInt64.toUInt16).map UInt16.toUInt64 = arena _
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨now,later⟩ := List.forall_mem_cons.mp checked
    have digit := widen_narrow now.1
    specialize ih later
    simp [arena,-List.map_map] at ih
    simp [arena,Index.build,Index.put,-List.map_map,ih,digit]

-- Delayed spellings refer to live old addresses. They never require
-- a numeric slot. Both kinds of edits target private declarations.
structure BoundedPrefix (p : Plan) (m : Memory) (s : Overlay) : Prop where
  prior : Within p.slots.length (p.width/16) m
  proposal : Within p.slots.length (p.width/16) (image s.index)
  retainedDigits : Restores m
  stagedDigits : Restores (image s.index)
  changes : s.index.entries.size + s.deferred.length ≤ privateCount p
  unique : (s.deferred.map Prod.fst).Nodup
  live : ∀ e ∈ s.deferred, e.1 < p.slots.length ∧ e.2 ≠ "" ∧
    m.slot e.1 ≠ 65535 ∧ s.index.slot e.1 = 65535

theorem BoundedPrefix.capacity (ok : BoundedPrefix p m s) :
    s.index.entries.size + s.deferred.length ≤ p.slots.length :=
  Nat.le_trans ok.changes (Nat.sub_le ..)

-- A nonempty growth request capped by the remaining private count
-- always includes the needed slot, including the last generated word.
theorem BoundedPrefix.growth (ok : BoundedPrefix p m s) {i batch : Nat}
    (appended : i < s.index.entries.size) (more : 0 < batch) :
    let stop := i + min batch (privateCount p - i)
    i < stop ∧ stop ≤ privateCount p ∧ digitBytes * (stop * (p.width/16)) < 2^31 := by
  intro stop
  have total := ok.changes
  have range : i < stop ∧ stop ≤ privateCount p := by unfold stop; omega
  have width : privateCount p ≤ 4096 := Nat.le_trans (Nat.sub_le ..) ok.prior.declared
  refine ⟨range.1,range.2,Nat.lt_of_le_of_lt ?_ (by decide : digitBytes*(4096*32) < 2^31)⟩
  exact Nat.mul_le_mul_left digitBytes (Nat.mul_le_mul (Nat.le_trans range.2 width) ok.prior.limit)

theorem BoundedPrefix.deferred (ok : BoundedPrefix p m s) : s.deferred.length ≤ p.slots.length :=
  Nat.le_trans (Nat.le_add_left ..) ok.capacity

private theorem delayed {b : Bank} {e : Nat × Word} (spell : spelling b e) :
    e.2.token ≠ "" ∧ (b e.1).isSome ∧ changed b e = false := by
  cases old : b e.1 with
  | none => simp [spelling,old] at spell
  | some w =>
    simp [spelling,old,bne_iff_ne] at spell
    exact ⟨spell.1,rfl,by simp [changed,contents,old,spell.2.1]⟩

private theorem split_size (b : Bank) (xs : Edits) :
    (xs.filter (changed b)).length + (xs.filter (spelling b)).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    by_cases hit : spelling b e
    · simp [hit,(delayed hit).2.2]; omega
    · cases test : changed b e <;> simp [hit,test] <;> omega

private theorem Represents.bounded (state : Represents p h s) (saved : Retained p h m)
    (count : p.slots.length ≤ 4096) (size : p.width/16 ≤ 32) : BoundedPrefix p m s := by
  obtain ⟨xs,ok,checked,only,rfl⟩ := state
  refine ⟨saved.exact.symm ▸ saved.valid.retainedWithin count size,?_,?_,?_,?_,?_,?_⟩
  · simp only [overlay,numeric,edits]
    exact ok.within_filter (fun e hit => (checked e hit).1.1) count size _
  · rw [saved.exact]
    cases h with
    | none => rfl
    | some ys => exact restore_image _ (saved.valid.stored ys rfl).checked
  · simp only [overlay,numeric,edits]
    exact restore_image (n:=p.width/16) _ fun e hit => checked e (List.mem_filter.mp hit).1
  · let b := (packed p h).read
    have sub : ((xs.filter (changed b)).map Prod.fst).Sublist (xs.map Prod.fst) :=
      List.filter_sublist.map _
    have len := (Index.layout ok.fits (fun _ mem => ok.inside _ (sub.subset mem))
      (ok.unique.sublist sub)).2.1
    simp only [overlay,numeric,edits,List.length_map]
    rw [len]
    exact Nat.le_trans (split_size b xs) (ok.private_count only)
  · simp only [overlay,List.map_map]
    exact ok.unique.sublist (List.filter_sublist.map Prod.fst)
  · intro e mem
    obtain ⟨⟨i,w⟩,chosen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨entry,spell⟩ := List.mem_filter.mp chosen
    obtain ⟨sent,old,equal⟩ := delayed spell
    refine ⟨ok.inside i (List.mem_map_of_mem entry),sent,?_,?_⟩
    · intro absent
      change m.slot i = 65535 at absent
      rw [← saved.reader,Memory.read,if_pos absent] at old
      contradiction
    · apply (ok.proposal_slot (p:=p) h i).mp
      rw [numeric,ok.lookup,at_slot ok.unique entry]
      simp [Option.filter,equal]

theorem Retained.input_bounds (saved : Retained p h m)
    (count : p.slots.length ≤ 4096) (size : p.width/16 ≤ 32)
    (ok : m.inputPrefix p compact fields k = some s) : BoundedPrefix p m s :=
  (input_shape saved (by omega) ok).bounded saved count size

theorem Retained.gate_bounds (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p)
    (ok : (m.gatePrefix p text k).output = some s) : BoundedPrefix p m s := by
  obtain ⟨_,_,_,_,count,_⟩ := TextRecord.decoded_layout plan
  exact (gate_shape saved plan ok).bounded saved count (layout_of_plan plan).bound

-- Earlier successful token writes stay in bounds even when decoding
-- does not yield an initial overlay for the gate traversal.
theorem Retained.token_failure (saved : Retained p h m)
    (count : p.slots.length ≤ 4096) (size : p.width/16 ≤ 32)
    (fail : m.inputPrefix p compact fields k = none) :
    ∃ j s, j < k ∧ m.inputPrefix p compact fields j = some s ∧ BoundedPrefix p m s ∧
      m.inputPrefix p compact fields (j+1) = none := by
  induction k with
  | zero => simp [Memory.inputPrefix,suppliedPrefix] at fail
  | succ k ih =>
    cases prev : m.inputPrefix p compact fields k with
    | none =>
      obtain ⟨j,s,less,result⟩ := ih prev
      exact ⟨j,s,by omega,result⟩
    | some t => exact ⟨k,t,by omega,prev,saved.input_bounds count size prev,fail⟩

-- If the chronological evaluator reached a gate before it failed,
-- recover the exact, bounded proposal just before the first error.
theorem Retained.gate_failure (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p)
    (live : 0 < (m.attempt p text).events.size) (failed : (m.attempt p text).output = none) :
    ∃ j s e, j < p.gates.length ∧ (m.gatePrefix p text j).output = some s ∧
      BoundedPrefix p m s ∧ (m.gatePrefix p text j).events.size = j ∧
      (m.gatePrefix p text (j+1)) = m.attempt p text ∧
      (e = Event.failed ∨ e = Event.overflow) ∧
      (m.attempt p text).events = (m.gatePrefix p text j).events.push e := by
  obtain ⟨start,ready⟩ : ∃ start, (m.intake p text).accepted = some start := by
    cases entered : (m.intake p text).accepted with
    | none => simp [Memory.attempt,Intake.traverse,entered] at live
    | some state => exact ⟨state,rfl⟩
  let run := fun gates =>
    walk p (p.width/16) (m.base (p.width/16)) p.slots.toArray
      (RecordText.compact text) gates ∅ start #[]
  have each (i) : m.gatePrefix p text i = run (p.gates.take i) := by
    rw [Memory.gatePrefix,m.from_gates]
    simp only [ready]
    rfl
  have atEnd : m.attempt p text = run p.gates := by
    rw [← gate_end,each,List.take_length]
  rw [atEnd] at failed
  obtain ⟨before,g,after,e,order,error,ok,len,stop,observed⟩ := walk_failure failed
  obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp ok
  have successful : (m.gatePrefix p text before.length).output = some s := by
    rw [each,order,List.take_left]
    exact hit
  refine ⟨before.length,s,e,by simp [order],successful,saved.gate_bounds plan successful,
    ?_,?_,error,?_⟩
  · rw [each,order,List.take_left]
    simpa only [Array.size_empty,Nat.zero_add] using len
  · have stopped : p.gates.take (before.length+1) = before ++ [g] := by
      rw [order,List.take_length_add_append]
      rfl
    rw [each,stopped,atEnd]
    exact stop
  · rw [atEnd,each,order,List.take_left]
    rw [order] at observed
    exact observed

variable {tokens : List String}

-- Every successful cache hit or numeric decode binds the next original
-- supplied ID. The first unconsumed ID and token determine the stop.
theorem Retained.intake (saved : Retained p h m)
    (lexed : RecordText.tokens (RecordText.compact text) text = some tokens) :
    let r := m.recorded p text
    let mode := RecordText.compact text
    let ids := inputIds p text
    let n := p.width/16
    let before := m.read n
    ∃ k, k ≤ ids.length ∧ k ≤ tokens.length ∧
      r.state.reverse.map origin = (ids.zip tokens).take k ∧
      r.parsed before =
        (((ids.zip tokens).take k).filter fun e => (cachedToken before e).isNone).map Prod.fst ∧
      (∀ e ∈ (ids.zip tokens).take k, (mode && !shortest e.2) ≠ true) ∧
      m.inputPrefix p mode tokens k = some (m.intake p text).state ∧
      Intake.Stops before n mode (ids.drop k) (tokens.drop k) (m.intake p text).reason := by
  intro r mode ids n before
  have mapped : m.intake p text = r.map ((m.base n).initial p) := Memory.intake_eq ..
  rw [mapped,Intake.map]
  have scanned : r = Intake.read Intake.keep before n mode ids tokens [] := by
    unfold r Memory.recorded Memory.scan
    simp only [lexed]
    rfl
  obtain ⟨k,ys,keys,fields,spelling,read,values,reason⟩ :=
    Intake.cut before n mode ids tokens []
  rw [scanned,values,List.append_nil,List.reverse_reverse]
  have labels : ys.map origin = (ids.zip tokens).take k := by
    apply saved.valid.decoded_labels
    rw [← saved.reader]
    exact read
  refine ⟨k,keys,fields,labels,?_,spelling,?_,reason⟩
  · rw [Intake.parsed,values,List.append_nil,List.reverse_reverse,labels]
  · unfold Memory.inputPrefix suppliedPrefix
    dsimp only
    unfold before n ids inputIds at read
    unfold mode
    rw [read]
    rfl

theorem Retained.intake_bounds (saved : Retained p h m)
    (count : p.slots.length ≤ 4096) (size : p.width/16 ≤ 32) (text : String) :
    BoundedPrefix p m (m.intake p text).state := by
  cases lexed : RecordText.tokens (RecordText.compact text) text with
  | none =>
    apply saved.input_bounds (compact := false) (fields := []) (k := 0) count size
    simp only [Memory.intake,Memory.scan,lexed]
    rfl
  | some tokens =>
    obtain ⟨_,_,_,_,_,_,start,_⟩ := saved.intake lexed
    exact saved.input_bounds count size start

theorem Retained.intake_complete (saved : Retained p h m)
    (complete : (m.intake p text).reason = .complete) :
    parsedIds p h text = some ((m.recorded p text).parsed (m.read (p.width/16))) := by
  cases lexed : RecordText.tokens (RecordText.compact text) text with
  | none => simp [Memory.intake,Memory.scan,lexed] at complete
  | some fields =>
    obtain ⟨k,ids,words,_,reads,_,_,stop⟩ := saved.intake lexed
    rw [complete,Intake.Stops] at stop
    obtain ⟨left,right⟩ := stop
    have full := List.drop_eq_nil_iff.mp left
    have ended := List.drop_eq_nil_iff.mp right
    have all : ((inputIds p text).zip fields).length ≤ k := by simp; omega
    rw [parsedIds,TapeRevision.parses,lexed,reads,List.take_of_length_le all,saved.reader]
    simp only [guard,Option.bind_eq_bind,Option.bind_some,if_pos (show fields.length =
      (inputIds p text).length by omega)]
    rfl

#print axioms Retained.narrow
#print axioms BoundedPrefix.growth
#print axioms Retained.intake
#print axioms Retained.intake_bounds
#print axioms Retained.intake_complete
#print axioms tokens_at_start
#print axioms Retained.input_bounds
#print axioms Retained.gate_bounds
#print axioms Retained.token_failure
#print axioms Retained.gate_failure
end No.TapeRevision
