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
  rw [Memory.gatePrefix,List.take_length]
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

private def Represents (p : Plan) (h : Snapshot) (s : Overlay) :=
  ∃ xs, Valid p.slots.length xs ∧ Uniform (p.width/16) xs ∧ s = overlay p h xs

private theorem input_shape (saved : Retained p h m) (bound : p.slots.length < 65535)
    (ok : m.inputPrefix p compact fields k = some s) : Represents p h s := by
  simp only [Memory.inputPrefix,saved.reader,saved.base_eq] at ok
  obtain ⟨batch,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨valid,sized⟩ := saved.valid.supplied_prefix bound read
  exact ⟨batch,valid,sized,initial_eq ..⟩

private theorem gate_shape (saved : Retained p h m)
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
      exact ⟨xs,input.valid,(input.prepared saved.valid).sized,(Option.some.inj same).symm⟩
    | true =>
      obtain ⟨ys,_,stage,equal⟩ := compact_prefix (rest := p.gates.drop k)
        saved.valid (layout_of_plan plan) (List.take_sublist k p.gates).subset
        (by rw [List.take_append_drop]; rfl) (Boundary.ordered .opening p)
        (Boundary.private_slot .opening p) input done
      exact ⟨ys,stage.valid,(stage.prepared saved.valid).sized,equal⟩

-- Bound each physical allocation separately. The pending list also
-- contains supplied spellings whose numeric slots are absent.
structure BoundedPrefix (p : Plan) (m : Memory) (s : Overlay) : Prop where
  prior : Within p.slots.length (p.width/16) m
  proposal : Within p.slots.length (p.width/16) (image s.index)
  pending : Within p.slots.length (p.width/16) (image (Index.build p.slots.length s.updates))

private theorem Represents.bounded (state : Represents p h s) (saved : Retained p h m)
    (count : p.slots.length ≤ 4096) (size : p.width/16 ≤ 32) : BoundedPrefix p m s := by
  obtain ⟨xs,ok,sized,rfl⟩ := state
  rw [saved.exact]
  refine ⟨saved.valid.retainedWithin count size,?_,?_⟩
  · simp only [overlay,numeric,edits]
    exact ok.within_filter sized count size _
  · simp only [overlay,pending]
    exact ok.within_filter sized count size _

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

private theorem started {base : Reader} (live : 0 < (base.attempt p text).events.size) :
    ∃ start, ∀ gates, (fromLine (runGates p base gates) text).getD ⟨#[],none⟩ =
      walk p (p.width/16) base p.slots.toArray (RecordText.compact text) gates ∅ start #[] := by
  unfold Reader.attempt runTokens fromLine at live
  cases tokens : RecordText.tokens (RecordText.compact text) text with
  | none => simp [tokens] at live
  | some fields =>
    simp only [tokens,runGates,Option.bind_some,Option.bind_eq_bind,guard] at live
    split at live
    · next admitted =>
      generalize ds : (if RecordText.compact text then Boundary.definitions .opening p else []) = defs at live
      cases got : cachedBatch p (p.width/16) base.read defs fields with
      | none => simp [got] at live
      | some xs =>
        refine ⟨base.initial p xs,fun gates => ?_⟩
        simp [fromLine,tokens,runGates,guard,admitted,ds,got]
    · exact False.elim ((Nat.lt_irrefl 0) live)

-- If the chronological evaluator reached a gate before it failed,
-- recover the exact, bounded proposal just before the first error.
theorem Retained.gate_failure (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p)
    (live : 0 < (m.attempt p text).events.size) (failed : (m.attempt p text).output = none) :
    ∃ j s e, j < p.gates.length ∧ (m.gatePrefix p text j).output = some s ∧
      BoundedPrefix p m s ∧ (m.gatePrefix p text (j+1)) = m.attempt p text ∧
      (e = Event.failed ∨ e = Event.overflow) ∧
      (m.attempt p text).events = (m.gatePrefix p text j).events.push e := by
  let base := m.base (p.width/16)
  obtain ⟨start,atGates⟩ := started (base:=base) (p:=p) (text:=text) live
  let run := fun gates =>
    walk p (p.width/16) base p.slots.toArray (RecordText.compact text) gates ∅ start #[]
  have atEnd : m.attempt p text = run p.gates := atGates p.gates
  have each (i) : m.gatePrefix p text i = run (p.gates.take i) := atGates (p.gates.take i)
  rw [atEnd] at failed
  obtain ⟨before,g,after,e,order,error,ok,_,stop,observed⟩ := walk_failure failed
  obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp ok
  have successful : (m.gatePrefix p text before.length).output = some s := by
    rw [each,order,List.take_left]
    exact hit
  refine ⟨before.length,s,e,by simp [order],successful,saved.gate_bounds plan successful,
    ?_,error,?_⟩
  · have stopped : p.gates.take (before.length+1) = before ++ [g] := by
      rw [order,List.take_length_add_append]
      rfl
    rw [each,stopped,atEnd]
    exact stop
  · rw [atEnd,each,order,List.take_left]
    rw [order] at observed
    exact observed

#print axioms tokens_at_start
#print axioms Retained.input_bounds
#print axioms Retained.gate_bounds
#print axioms Retained.token_failure
#print axioms Retained.gate_failure
end No.TapeRevision
