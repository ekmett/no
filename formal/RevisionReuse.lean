import RevisionFused

/- Count successful skips by the original gate occurrences. A reused
   gate keeps its previous slot decisions even across later writes. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape

def Event.reused (e : Event) : Bool := decide (e = .reuse)

private theorem walk_effect {p : Plan} {n : Nat} {base : Reader} {slots : Array (Option Nat)}
    {compact : Bool} {gs : List Gate} {seen : Std.HashSet Nat} {s t : Overlay} {es : Array Event}
    (absent : compact → ∀ d ∈ Boundary.scan .opening slots gs seen, s.index.slot d.z = 65535)
    (ok : (walk p n base slots compact gs seen s es).output = some t) :
    (∀ i ∈ seen, t.index.slot i = s.index.slot i) ∧
      (walk p n base slots compact gs seen s es).events.toList.map Event.reused =
        es.toList.map Event.reused ++ gs.map (t.untouched base) := by
  induction gs generalizing s es seen with
  | nil =>
    cases ok
    simp [walk]
  | cons g gs ih =>
    let choice := if compact then Boundary.select .opening slots seen g else none
    let hit := visit p n base s g choice
    let used := seen.insertMany g.reads
    have unfoldWalk : walk p n base slots compact (g::gs) seen s es =
        match hit.2 with
        | none => Trace.mk (es.push hit.1) none
        | some u => walk p n base slots compact gs (seen.insertMany g.reads) u (es.push hit.1) := by
      rw [walk]
      dsimp only [hit,choice]
      cases (visit p n base s g (if compact then Boundary.select .opening slots seen g else none)).2 <;> rfl
    rw [unfoldWalk] at ok ⊢
    cases got : hit.2 with
    | none => rw [got] at ok; contradiction
    | some u =>
      rw [got] at ok
      have selected {d : Def} (found : choice = some d) :
          d.gate = g ∧ d.z ∉ seen ∧ s.index.slot d.z = 65535 := by
        unfold choice at found
        split at found
        · obtain ⟨original,fresh⟩ := Boundary.selected found
          refine ⟨original,fresh,absent (by assumption) d ?_⟩
          rw [Boundary.scan,Boundary.collectGates,found]
          exact List.mem_cons_self
        · contradiction
      obtain ⟨marked,kept⟩ := visit_effect got (fun _ found => (selected found).2.2)
      have future (mode : compact) (d : Def) (later : d ∈ Boundary.scan .opening slots gs used) :
          u.index.slot d.z = 65535 := by
        rw [kept d.z]
        · apply absent mode
          rw [Boundary.scan,Boundary.collectGates]
          split
          · exact later
          · exact List.mem_cons_of_mem _ later
        · intro e cut eq
          have port : e.z ∈ e.gate.reads := by cases tag : e.op <;> simp [Def.gate,tag,Gate.reads]
          rw [(selected cut).1] at port
          exact Boundary.fresh later (by simp [used,eq,port])
      obtain ⟨unchanged,flags⟩ := ih future ok
      constructor
      · intro i mem
        rw [unchanged _ (Std.HashSet.mem_insertMany_of_mem mem)]
        exact kept _ (fun d pick eq => (selected pick).2.1 (eq ▸ mem))
      · have marker : hit.1.reused = t.untouched base g := by
          apply Bool.eq_iff_iff.mpr
          rw [Event.reused,decide_eq_true_eq,marked]
          simp only [Overlay.untouched,Bool.and_eq_true,List.all_eq_true]
          apply and_congr_right
          intro _
          apply forall_congr'
          intro i
          apply forall_congr'
          intro mem
          rw [unchanged i (by simp [used,mem])]
        simpa [marker] using flags

variable {p : Plan} {n : Nat} {h : Snapshot} {source text : String} {t : Overlay}

private theorem staged (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some t) :
    (attempt p h text).events.toList.map Event.reused = p.gates.map (t.untouched (reader p h)) := by
  unfold attempt Reader.attempt at passed ⊢
  cases got : fromLine (runTokens p (reader p h)) text with
  | none => rw [got] at passed; contradiction
  | some result =>
    rw [got] at passed
    obtain ⟨compact,tokens,run⟩ := fromLine_inv got
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨xs,start,done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    obtain ⟨_,_,_,_,width,_⟩ := TextRecord.decoded_layout plan
    rw [reader_read,prior.cached_eq] at start
    rw [initial_eq] at passed ⊢
    have batch := initial (by omega : p.slots.length < 65535) start
    refine (walk_effect (s := overlay p h xs) (gs := p.gates) (seen := ∅) (es := #[])
      (n := p.width/16) (slots := p.slots.toArray) (compact := compact)
      (base := reader p h) ?_ passed).2
    intro mode d mem
    apply (batch.valid.proposal_slot (p := p) h _).mp
    rw [Option.isNone_iff_eq_none,numeric,batch.valid.lookup]
    have absent : xs.lookup d.z = none := by
      apply List.lookup_eq_none_iff.mpr
      intro entry member
      apply bne_iff_ne.mpr
      intro eq
      have missing := ((batch.coverage entry.1).mp (List.mem_map_of_mem member)).2
      rw [if_pos mode] at missing
      exact missing (eq ▸ List.mem_map_of_mem mem)
    rw [absent]
    rfl

-- Compare exact original words, disregarding the two banks' addresses
-- and any change of supplied spelling. Count duplicate gates separately.
def sameReads (p : Plan) (n : Nat) (prior post : Snapshot) (g : Gate) : Bool :=
  (prior.isSome && p.slots.contains none) && g.reads.all fun i =>
    word p n (contents (packed p prior).read) i == word p n (contents (packed p post).read) i

private theorem addresses {xs : Edits} (prior : Session p n h) (input : Complete p n xs)
    (i : Nat) :
    (proposal p h xs).slot i = 65535 ↔
      word p n (contents (packed p h).read) i =
      word p n (contents (packed p (some (written p h xs))).read) i := by
  have ok := prior.prepared input
  have published : (packed p (some (written p h xs))).read =
      requested (packed p h).read xs := ok.installed.2.1
  rw [ok.unmodified,published]
  by_cases slot : p.slots[i]? = some none
  · simp [word,slot]
  · have missing : xs.lookup i = none := by
      apply List.lookup_eq_none_iff.mpr
      intro entry mem
      apply bne_iff_ne.mpr
      intro eq
      exact slot (eq.symm ▸ (input.coverage _).mp (List.mem_map_of_mem mem))
    simp [word,contents,requested,missing]

theorem Session.published (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some t)
    (verify : Verify)
    (verified : let data := physical (p.width/16) (packed p h) t.index
      verify (body p (p.width/16) data) (view p (p.width/16) data) = true) :
    ∃ xs, editsFor p text = some xs ∧ t = overlay p h xs ∧
      TapeRevision.step p (p.width/16) h (editsFor p text) verify = some (written p h xs) := by
  rw [prior.attempt_eq plan] at passed
  obtain ⟨mapped,valid⟩ := Option.filter_eq_some_iff.mp passed
  obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp mapped
  have input := edits_complete plan read
  have checked := (prior.check_eq (prior.prepared input)).symm.trans valid
  refine ⟨xs,read,rfl,?_⟩
  rw [read,TapeRevision.step,advance]
  simp only [overlay] at verified
  simp [checked,verified]

theorem Session.reuse (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some t)
    (verify : Verify)
    (verified : let data := physical (p.width/16) (packed p h) t.index
      verify (body p (p.width/16) data) (view p (p.width/16) data) = true) :
    let trial := attempt p h text
    let post := TapeRevision.step p (p.width/16) h (editsFor p text) verify
    let agree := sameReads p (p.width/16) h post
    trial.events.toList.map Event.reused = p.gates.map agree ∧
      trial.events.countP Event.reused = p.gates.countP agree := by
  intro trial post agree
  suffices flags : trial.events.toList.map Event.reused = p.gates.map agree by
    have totals := congrArg (List.countP id) flags
    exact ⟨flags,by simpa only [List.countP_map,Function.id_comp,Array.countP_toList] using totals⟩
  rw [show trial = attempt p h text from rfl,staged prior plan passed]
  obtain ⟨xs,read,rfl,installed⟩ := prior.published plan passed verify verified
  have input := edits_complete plan read
  unfold agree post
  rw [installed]
  apply List.map_congr_left
  intro g _
  apply Bool.eq_iff_iff.mpr
  simp only [Overlay.untouched,reader,sameReads,prior.has_slots,overlay,history,Option.isSome_map,
    Bool.and_eq_true,List.all_eq_true,beq_iff_eq,addresses prior input]

#print axioms Session.published
#print axioms Session.reuse
end No.TapeRevision
