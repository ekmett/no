import RevisionPrefix

/- The generated suffix starts after all supplied edits. Its slots are
   consecutive in gate order, even when declarations occur elsewhere.
   Reused gates and equal recomputations allocate nothing. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape

def generatedSlot : Event → Option (Nat × Nat)
  | .generated i k => some (i,k)
  | _ => none

def generatedSlots (events : Array Event) := events.toList.filterMap generatedSlot

private structure Growth (a b : Overlay) (xs : List (Nat × Nat)) : Prop where
  order : xs.map Prod.snd = List.range' a.index.entries.size xs.length
  size : b.index.entries.size = a.index.entries.size + xs.length
  tokens : b.deferred = a.deferred
  original : ∀ i, a.index.slot i ≠ 65535 → b.index.slot i = a.index.slot i
  generated : ∀ e ∈ xs, b.index.slot e.1 = e.2

variable {a b s t : Overlay} {p : Plan} {n : Nat} {base : Reader}
    {g : Gate} {choice : Option Def} {events : Array Event}

private theorem Growth.append {xs id word count} (done : Growth a s xs)
    (fresh : s.index.slot id = 65535) (room : s.index.entries.size < 65535)
    (actual : ∀ i, (s.index.put count id word).slot i =
      if i = id then s.index.entries.size else s.index.slot i) :
    Growth a ⟨s.deferred,s.index.put count id word⟩ (xs ++ [(id,s.index.entries.size)]) := by
  have kept (i) (live : s.index.slot i ≠ 65535) :
      (s.index.put count id word).slot i = s.index.slot i := by
    rw [actual,if_neg (fun (eq : i = id) => live (eq.symm ▸ fresh))]
  refine ⟨?_,?_,done.tokens,?_,?_⟩
  · simp [done.order,done.size,List.range'_1_concat]
  · simp [Index.put,done.size,Nat.add_assoc]
  · intro i live
    have same := done.original i live
    exact (kept i (by rwa [same])).trans same
  · intro e hit
    rcases List.mem_append.mp hit with earlier|last
    · have same := done.generated e earlier
      have label : e.2 ∈ xs.map Prod.snd := List.mem_map_of_mem earlier
      rw [done.order] at label
      obtain ⟨i,small,eq⟩ := List.mem_range'.mp label
      have := done.size
      exact (kept e.1 (by omega)).trans same
    · cases List.mem_singleton.mp last
      exact (actual id).trans (if_pos rfl)

private theorem add_visit (done : Growth a s (generatedSlots events))
    (shape : s.index.slots.isEmpty ∨ s.index.slots.size = p.slots.length)
    (room : s.index.entries.size < 65535)
    (fresh : ∀ d, choice = some d → d.z < p.slots.length ∧ s.index.slot d.z = 65535)
    (ok : (visit p n base s g choice).2 = some t) :
    (t.index.slots.isEmpty ∨ t.index.slots.size = p.slots.length) ∧
    t.index.entries.size ≤ s.index.entries.size + 1 ∧
    Growth a t (generatedSlots (events.push (visit p n base s g choice).1)) := by
  rw [visit.eq_def] at ok ⊢
  by_cases skip : s.untouched base g = true
  · rw [if_pos skip] at ok ⊢
    cases ok
    simpa [generatedSlots,generatedSlot] using And.intro shape done
  rw [if_neg skip] at ok ⊢
  cases choice with
  | none =>
    cases pass : s.exact p n base g <;> simp [pass] at ok
    subst t
    simpa [generatedSlots,generatedSlot] using And.intro shape done
  | some d =>
    obtain ⟨inside,empty⟩ := fresh d rfl
    cases got : generate p n base s d with
    | none => simp [got] at ok
    | some next =>
      simp [got] at ok
      subst t
      simp only [got]
      rw [generate] at got
      obtain ⟨_,_,rhs⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨_,_,rhs⟩ := Option.bind_eq_some_iff.mp rhs
      obtain ⟨out,_,rhs⟩ := Option.bind_eq_some_iff.mp rhs
      cases rhs
      rw [Overlay.add]
      split
      · obtain ⟨width,slots⟩ := Index.set_slot (p:=s.index) (Word.mk "" out) shape inside room
        have addr := (slots d.z).trans (if_pos rfl)
        refine ⟨.inr width,by simp [Index.put],?_⟩
        have notEmpty := Nat.ne_of_lt room
        simpa [generatedSlots,addr,notEmpty,generatedSlot] using done.append empty room slots
      · simpa [generatedSlots,empty,generatedSlot] using And.intro shape done

variable {gs rest : List Gate} {seen : Std.HashSet Nat} {compact : Bool}

-- Keep the unvisited suffix in the fresh-destination set. Its first
-- use cannot alias any earlier gate, including a comparison.
private theorem walk_order (done : Growth a s (generatedSlots events))
    (shape : s.index.slots.isEmpty ∨ s.index.slots.size = p.slots.length)
    (room : s.index.entries.size + gs.length < 65535)
    (free : compact → ∀ d ∈ Boundary.scan .opening p.slots.toArray (gs ++ rest) seen,
      d.z < p.slots.length ∧ s.index.slot d.z = 65535)
    (ok : (walk p n base p.slots.toArray compact gs seen s events).output = some b) :
    Growth a b (generatedSlots (walk p n base p.slots.toArray compact gs seen s events).events) := by
  induction gs generalizing s events seen with
  | nil => cases ok; exact done
  | cons g gs ih =>
    let choice := if compact then Boundary.select .opening p.slots.toArray seen g else none
    let hit := visit p n base s g choice
    let used := seen.insertMany g.reads
    have step : walk p n base p.slots.toArray compact (g::gs) seen s events =
        match hit.2 with
        | none => Trace.mk (events.push hit.1) none
        | some t => walk p n base p.slots.toArray compact gs (seen.insertMany g.reads) t
            (events.push hit.1) := by
      rw [walk]
      dsimp only [hit,choice]
      cases (visit p n base s g (if compact then Boundary.select .opening p.slots.toArray seen g
        else none)).2 <;> rfl
    rw [step] at ok ⊢
    cases got : hit.2 with
    | none => rw [got] at ok; contradiction
    | some t =>
      rw [got] at ok
      have fixed {d} (picked : choice = some d) :
          d.gate = g ∧ d.z < p.slots.length ∧ s.index.slot d.z = 65535 := by
        unfold choice at picked
        split at picked
        · refine ⟨(Boundary.selected picked).1,free (by assumption) _ ?_⟩
          rw [List.cons_append,Boundary.scan,Boundary.collectGates,picked]
          exact List.mem_cons_self
        · contradiction
      rw [List.length_cons] at room
      obtain ⟨after,size,next⟩ := add_visit done shape (by omega) (fun _ yes => (fixed yes).2) got
      have kept := (visit_effect got (fun _ yes => (fixed yes).2.2)).2
      have future (enabled : compact) (d) (later : d ∈ Boundary.scan .opening p.slots.toArray
          (gs ++ rest) used) : d.z < p.slots.length ∧ t.index.slot d.z = 65535 := by
        rw [kept d.z]
        · apply free enabled
          rw [List.cons_append,Boundary.scan,Boundary.collectGates]
          split
          · exact later
          · exact List.mem_cons_of_mem _ later
        · intro e cut eq
          have port : e.z ∈ e.gate.reads := by
            cases tag : e.op <;> simp [Def.gate,tag,Gate.reads]
          rw [(fixed cut).1] at port
          exact Boundary.fresh later (by simp [used,eq,port])
      exact ih next after (by omega) future ok

variable {h : Snapshot} {m : Memory} {text source : String} {k : Nat}

private theorem available (saved : Retained p h m)
    (count : p.slots.length ≤ 4096) (start : (m.gatePrefix p text 0).output = some a)
    (mode : RecordText.compact text) :
    ∀ d ∈ Boundary.definitions .opening p, d.z < p.slots.length ∧ a.index.slot d.z = 65535 := by
  rw [Memory.gatePrefix,saved.base_eq,List.take_zero] at start
  cases got : fromLine (runGates p (reader p h) []) text with
  | none => rw [got] at start; contradiction
  | some trace =>
    rw [got] at start
    obtain ⟨fields,_,run⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨xs,read,finished⟩ := Option.bind_eq_some_iff.mp tail
    cases finished
    rw [reader_read,saved.valid.cached_eq,if_pos mode] at read
    have input := initial (by omega : p.slots.length < 65535) read
    rw [initial_eq,Option.getD_some] at start
    cases start
    intro d member
    have dest := List.mem_map_of_mem (f:=Def.z) member
    have slot := Boundary.private_slot .opening p d.z dest
    refine ⟨(List.getElem?_eq_some_iff.mp slot).choose,?_⟩
    apply (input.valid.proposal_slot h _).mp
    have absent : xs.lookup d.z = none := by
      apply List.lookup_eq_none_iff.mpr
      intro entry mem
      apply bne_iff_ne.mpr
      intro eq
      exact ((input.coverage entry.1).mp (List.mem_map_of_mem mem)).2 (eq ▸ dest)
    rw [Option.isNone_iff_eq_none,numeric,input.valid.lookup,absent]
    rfl

theorem Retained.generated (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p)
    (start : (m.gatePrefix p text 0).output = some a)
    (stop : (m.gatePrefix p text k).output = some b) :
    let pushed := generatedSlots (m.gatePrefix p text k).events
    let n := a.index.entries.size
    pushed.map Prod.snd = List.range' n pushed.length ∧ b.index.entries.size = n + pushed.length ∧
    b.deferred = a.deferred ∧ (∀ i, a.index.slot i ≠ 65535 → b.index.slot i = a.index.slot i) ∧
    (∀ e ∈ pushed, b.index.slot e.1 = e.2) := by
  obtain ⟨_,_,_,_,count,gates⟩ := TextRecord.decoded_layout plan
  have initialShape : a.index.slots.isEmpty ∨ a.index.slots.size = p.slots.length := by
    obtain ⟨xs,valid,_,_,rfl⟩ := gate_shape saved plan start
    let changes := xs.filter (changed (packed p h).read)
    have sub : (changes.map Prod.fst).Sublist (xs.map Prod.fst) := List.filter_sublist.map _
    simp only [overlay,numeric,edits]
    exact (Index.layout valid.fits (fun _ x => valid.inside _ (sub.subset x))
      (valid.unique.sublist sub)).1
  have free := available saved count start
  have capacity := (saved.gate_bounds plan start).capacity
  have run : m.gatePrefix p text k =
      walk p (p.width/16) (m.base (p.width/16)) p.slots.toArray (RecordText.compact text)
        (p.gates.take k) ∅ a #[] := by
    rw [Memory.gatePrefix,m.from_gates] at start ⊢
    cases hit : (m.intake p text).accepted <;> rw [hit] at start
    · contradiction
    · cases start; rfl
  rw [run] at stop ⊢
  have init : Growth a a (generatedSlots #[]) :=
    ⟨rfl,rfl,rfl,fun _ _ => rfl,by simp [generatedSlots]⟩
  have all := walk_order (rest := p.gates.drop k) init initialShape
    (by rw [List.length_take]; omega) (by rw [List.take_append_drop]; exact free) stop
  exact ⟨all.order,all.size,all.tokens,all.original,all.generated⟩

#print axioms Retained.generated
end No.TapeRevision
