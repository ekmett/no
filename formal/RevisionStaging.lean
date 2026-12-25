import RevisionPrefix

/- The observer stays in the input fold. Each emitted action records
   the original declaration and the actual address in the chosen bank. -/
namespace No.TapeRevision
open Record RecordLimbs

inductive Stage where
  | append (id slot : Nat)
  | defer (id slot : Nat)
  deriving DecidableEq, Repr

def Stage.id : Stage → Nat
  | .append i _ | .defer i _ => i

def Stage.numeric : Stage → Option (Nat × Nat)
  | .append i k => some (i,k)
  | .defer _ _ => none

def Stage.delayed : Stage → Option (Nat × Nat)
  | .append _ _ => none
  | .defer i k => some (i,k)

structure ProposalTrace where
  proposal : Overlay
  events : List Stage

def observeWord (m : Memory) (count : Nat) (e : Nat × Word)
    (old : Option Word) (t : ProposalTrace) :=
  let after := Overlay.offer count e old t.proposal
  let i := e.1
  let slot := after.index.slot i
  let events :=
    if slot != 65535 then Stage.append i slot :: t.events
    else if after.deferred.head?.map Prod.fst == some i then Stage.defer i (m.slot i) :: t.events
    else t.events
  ProposalTrace.mk after events

def observed (m : Memory) (p : Plan) (text : String) :=
  m.scan p text (observeWord m p.slots.length) ⟨(m.base (p.width/16)).initial p [],[]⟩

theorem observed_eq (m p text) :
    Memory.intake m p text = (observed m p text).map ProposalTrace.proposal := by
  simp only [Memory.intake,observed,Memory.scan]
  split
  · rfl
  · exact Intake.read_map (Overlay.offer p.slots.length) ProposalTrace.proposal
      (observeWord m p.slots.length) (m.read (p.width/16)) (fun _ _ => rfl) _ _ _ _
      ⟨(m.base (p.width/16)).initial p [],[]⟩

structure StageOrder (m : Memory) (s : Overlay) (numeric delayed : List (Nat × Nat)) : Prop where
  slots : numeric.map Prod.snd = List.range s.index.entries.size
  labels : ∀ e ∈ numeric, s.index.slot e.1 = e.2
  queue : delayed = s.deferred.reverse.map (fun e => (e.1,m.slot e.1))

def StageOrder.check (m : Memory) (s : Overlay) (numeric delayed : List (Nat × Nat)) :=
  numeric.map Prod.snd == List.range s.index.entries.size &&
    numeric.all (fun e => s.index.slot e.1 == e.2) &&
    delayed == s.deferred.reverse.map (fun e => (e.1,m.slot e.1))

theorem StageOrder.check_iff (m s ns ds) : check m s ns ds = true ↔ StageOrder m s ns ds := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.slots,h.labels⟩,h.queue⟩⟩

private def recordedOrder (p : Plan) (m : Memory) (xs : Edits) : ProposalTrace :=
  xs.foldr (fun e => observeWord m p.slots.length e (m.read (p.width/16) e.1))
    ⟨(m.base (p.width/16)).initial p [],[]⟩

private theorem order_eq (m p text) :
    observed m p text = (m.recorded p text).map (recordedOrder p m) := by
  simp only [observed,Memory.recorded,Memory.scan]
  split
  · rfl
  · exact Intake.read_map _ (recordedOrder p m) Intake.keep (m.read (p.width/16))
      (fun _ _ => rfl) _ _ _ _ []

private theorem recorded_proposal (p m xs) :
    (recordedOrder p m xs).proposal = (m.base (p.width/16)).initial p xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    change Overlay.offer p.slots.length e (m.read (p.width/16) e.1)
      (recordedOrder p m xs).proposal = _
    rw [ih]
    exact Reader.offer_eq (m.base (p.width/16)) p e xs

variable {p : Plan} {h : Snapshot} {m : Memory} {xs : Edits}
  {s : Overlay} {num late : List (Nat × Nat)}

theorem StageOrder.unique (order : StageOrder m s num late) (safe : BoundedPrefix p m s) :
    (num.map Prod.fst ++ late.map Prod.fst).Nodup := by
  rw [order.queue,List.map_map]
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · have distinct : (num.map Prod.snd).Nodup := by
      rw [order.slots]
      exact List.nodup_range
    rw [List.Nodup,List.pairwise_map] at distinct ⊢
    apply distinct.imp_of_mem
    intro a b left right different same
    apply different
    rw [← order.labels _ left,← order.labels _ right,same]
  · change (s.deferred.reverse.map Prod.fst).Nodup
    rw [List.map_reverse]
    exact safe.unique.perm (List.reverse_perm _).symm
  · intro i left j right eq
    obtain ⟨e,record,rfl⟩ := List.mem_map.mp left
    obtain ⟨d,waiting,rfl⟩ := List.mem_map.mp right
    have limit := safe.proposal.declared
    have address := safe.proposal.tokens
    have absent := (safe.live _ (List.mem_reverse.mp waiting)).2.2.2
    change e.1 = d.1 at eq
    have marked := order.labels _ record
    have room : e.2 < s.index.entries.size :=
      List.mem_range.mp (order.slots ▸ List.mem_map_of_mem record)
    have size : (image s.index).2.tokens.size = s.index.entries.size := by simp [image,store]
    rw [eq,absent] at marked
    omega

private theorem retained_distinct (saved : Retained p h m) {i j : Nat}
    (a : m.slot i ≠ 65535) (b : m.slot j ≠ 65535) (same : m.slot i = m.slot j) :
    i = j := by
  have present (k : Nat) (live : m.slot k ≠ 65535) :
      (packed p h).read k = some (m.2.atSlot (p.width/16) (m.slot k)) := by
    rw [← saved.reader,Memory.read,if_neg live]
  have left := present i a
  have right := present j b
  rw [saved.exact] at same
  cases h with
  | none => simp [packed,Index.build,Index.read] at left
  | some old => exact (saved.valid.stored old rfl).valid.distinct left right same

theorem StageOrder.destinations (order : StageOrder m s num late) (safe : BoundedPrefix p m s)
    (saved : Retained p h m) : (late.map Prod.snd).Nodup := by
  rw [order.queue,List.map_map]
  have distinct : (s.deferred.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    exact safe.unique.perm (List.reverse_perm _).symm
  rw [List.Nodup,List.pairwise_map] at distinct ⊢
  apply distinct.imp_of_mem
  intro e f first second diff eq
  exact diff (retained_distinct saved (safe.live _ (List.mem_reverse.mp first)).2.2.1
    (safe.live _ (List.mem_reverse.mp second)).2.2.1 eq)

-- A supplied word can add either a numeric slot or a spelling.
-- The map cannot contain the original declaration before this step.
private theorem absent {i width} (ok : Valid width xs)
    (missing : i ∉ xs.map Prod.fst) : (Index.build width xs).slot i = 65535 := by
  rw [Index.absent_iff ok.fits ok.inside ok.unique,
    Index.read_build ok.fits ok.inside ok.unique,List.lookup_eq_none_iff]
  exact fun pair hit => bne_iff_ne.mpr fun eq =>
    missing (List.mem_map.mpr ⟨pair,hit,eq.symm⟩)

private theorem head_absent {i} (b : Bank) (missing : i ∉ xs.map Prod.fst) :
    ((xs.filter (spelling b)).map origin).head?.map Prod.fst ≠ some i := by
  intro eq
  obtain ⟨_,front,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? front)
  exact missing (List.mem_map_of_mem (List.mem_filter.mp hit).1)

private theorem separates {b : Bank} {e : Nat × Word} (move : changed b e) :
    spelling b e = false := by
  cases old : b e.1 with
  | none => simp [spelling,old]
  | some w =>
    have diff : w.digits ≠ e.2.digits := by simpa [changed,contents,old] using move
    simp [spelling,old,diff]

private theorem recorded_cons (p m e xs) :
    let after := (Memory.base m (p.width/16)).initial p (e::xs)
    let old := (recordedOrder p m xs).events
    let slot := after.index.slot e.1
    (recordedOrder p m (e::xs)).events =
      if slot != 65535 then Stage.append e.1 slot :: old
      else if after.deferred.head?.map Prod.fst == some e.1 then Stage.defer e.1 (m.slot e.1) :: old
      else old := by
  intro after old slot
  change (observeWord m p.slots.length e (m.read (p.width/16) e.1)
    (recordedOrder p m xs)).events = _
  simp only [observeWord,recorded_proposal,
    show Overlay.offer p.slots.length e (m.read (p.width/16) e.1)
      ((m.base (p.width/16)).initial p xs) = after from Reader.offer_eq (m.base (p.width/16)) p e xs]
  rfl

private theorem supplied_order (m : Memory) (valid : Valid p.slots.length xs) :
    let before := m.read (p.width/16)
    let s := (m.base (p.width/16)).initial p xs
    let es := (recordedOrder p m xs).events.reverse
    StageOrder m s (es.filterMap Stage.numeric) (es.filterMap Stage.delayed) ∧
      es.map Stage.id =
        (xs.reverse.filter fun e => changed before e || spelling before e).map Prod.fst := by
  induction xs with
  | nil => exact ⟨⟨rfl,by simp [recordedOrder],rfl⟩,rfl⟩
  | cons e xs ih =>
    intro before next events
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp valid.unique
    obtain ⟨inside,others⟩ := List.forall_mem_cons.mp valid.inside
    have tail : Valid p.slots.length xs := ⟨valid.fits,others,unique⟩
    obtain ⟨order,ids⟩ := ih tail
    let selected := xs.filter (changed before)
    let old := (m.base (p.width/16)).initial p xs
    let prev := (recordedOrder p m xs).events.reverse
    have sub : (selected.map Prod.fst).Sublist (xs.map Prod.fst) := List.filter_sublist.map _
    have live : Valid p.slots.length selected :=
      ⟨tail.fits,fun _ member => others _ (sub.subset member),unique.sublist sub⟩
    have miss : old.index.slot e.1 = 65535 :=
      absent live (fun seen => fresh (sub.subset seen))
    have changedIndex :
        next.index = if changed before e then old.index.put p.slots.length e.1 e.2 else old.index := by
      cases flag : changed before e <;>
        simp [next,old,Reader.initial,edits,show (m.base (p.width/16)).read = before from rfl,
          flag,Index.build]
    have queued :
        next.deferred = if spelling before e then origin e :: old.deferred else old.deferred := by
      cases flag : spelling before e <;>
        simp [next,old,Reader.initial,show (m.base (p.width/16)).read = before from rfl,flag]
    have record : events =
        (if next.index.slot e.1 != 65535 then
          Stage.append e.1 (next.index.slot e.1) :: (recordedOrder p m xs).events
        else if next.deferred.head?.map Prod.fst == some e.1 then
          Stage.defer e.1 (m.slot e.1) :: (recordedOrder p m xs).events
        else (recordedOrder p m xs).events).reverse :=
      congrArg List.reverse (recorded_cons p m e xs)
    change StageOrder m old (prev.filterMap Stage.numeric) (prev.filterMap Stage.delayed) at order
    change prev.map Stage.id =
      (xs.reverse.filter fun e => changed before e || spelling before e).map Prod.fst at ids
    by_cases move : changed before e = true
    · have noSpell := separates move
      rw [if_pos move] at changedIndex
      rw [if_neg (by simp [noSpell])] at queued
      have layout := Index.layout live.fits live.inside live.unique
      have room : old.index.entries.size < 65535 := by
        have count := (Index.partition live.inside live.unique).length_eq
        simp only [List.length_append,List.length_map,List.length_range] at count
        have size : old.index.entries.size = selected.length := layout.2.1
        have width := live.fits
        omega
      have put := (Index.set_slot (p:=old.index) e.2 layout.1 inside room).2
      have target : next.index.slot e.1 = old.index.entries.size := by
        rw [changedIndex,put,if_pos rfl]
      have staged : events = prev ++ [.append e.1 old.index.entries.size] := by
        rw [record,target,if_pos (bne_iff_ne.mpr (Nat.ne_of_lt room)),List.reverse_cons]
      rw [staged]
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · simp [Stage.numeric,order.slots,changedIndex,Index.put,List.range_succ]
      · intro t mem
        simp only [List.filterMap_append,List.filterMap_cons,Stage.numeric,List.filterMap_nil,
          List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with prior|rfl
        · have atId := order.labels t prior
          have lt : t.2 < old.index.entries.size :=
            List.mem_range.mp (order.slots ▸ List.mem_map_of_mem prior)
          have diff : t.1 ≠ e.1 := fun eq => by rw [eq,miss] at atId; omega
          rw [changedIndex,put,if_neg diff,atId]
        · exact target
      · simp [Stage.delayed,order.queue,queued]
      · simp [ids,move,Stage.id]
    · rw [if_neg move] at changedIndex
      by_cases spell : spelling before e = true
      · rw [if_pos spell] at queued
        have staged : events = prev ++ [.defer e.1 (m.slot e.1)] := by
          rw [record,changedIndex,miss,queued]
          simp [origin,prev]
        rw [staged]
        refine ⟨⟨?_,?_,?_⟩,?_⟩
        · simpa [Stage.numeric,changedIndex] using order.slots
        · simpa [Stage.numeric,changedIndex] using order.labels
        · simp [Stage.delayed,order.queue,queued,origin]
        · simp [spell,ids,Stage.id]
      · rw [if_neg spell] at queued
        have none : old.deferred.head?.map Prod.fst ≠ some e.1 := head_absent before fresh
        have staged : events = prev := by
          rw [record,changedIndex,miss,queued]
          simp [none,prev]
        rw [staged]
        refine ⟨⟨?_,?_,?_⟩,?_⟩
        · rw [changedIndex]; exact order.slots
        · rw [changedIndex]; exact order.labels
        · rw [queued]; exact order.queue
        · simp [move,spell,ids]

variable {text source : String}

-- Even an aborted scan can be projected to an ordered list of
-- distinct original IDs, ending just before the offending token.
private theorem recorded_valid (saved : Retained p h m)
    (bound : p.slots.length < 65535) (text : String) :
    Valid p.slots.length (m.recorded p text).state := by
  unfold Memory.recorded Memory.scan
  dsimp only
  cases fields : RecordText.tokens (RecordText.compact text) text with
  | none => exact ⟨bound,by simp,by simp⟩
  | some tokens =>
    obtain ⟨k,ys,_,_,_,read,values,_⟩ := Intake.cut (m.read (p.width/16)) (p.width/16)
      (RecordText.compact text) (inputIds p text) tokens []
    rw [values,List.append_nil]
    apply (saved.valid.supplied_prefix (fields:=tokens) (k:=k)
      (ds:=if RecordText.compact text then Boundary.definitions .opening p else []) bound ?_).1
    rw [suppliedPrefix,← saved.reader]
    unfold inputIds at read
    rw [read]
    rfl

def suppliedChanges (before : Bank) (xs : Edits) :=
  (xs.reverse.filter fun e => changed before e || spelling before e).map Prod.fst

theorem Retained.supplied_order (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (text : String) :
    let es := (observed m p text).state.events.reverse
    StageOrder m (m.intake p text).state (es.filterMap Stage.numeric)
      (es.filterMap Stage.delayed) ∧ es.map Stage.id = suppliedChanges (m.read (p.width/16)) (m.recorded p text).state := by
  obtain ⟨_,_,_,_,bound,_⟩ := TextRecord.decoded_layout plan
  rw [order_eq,Memory.intake_eq]
  exact TapeRevision.supplied_order m (recorded_valid saved (by omega) text)

theorem begin_walk (m : Memory) (p : Plan) (text : String) :
    (m.gatePrefix p text 0).output = (m.intake p text).accepted := by
  rw [Memory.gatePrefix,List.take_zero,m.from_gates]
  cases (m.intake p text).accepted <;> rfl

#print axioms StageOrder.unique
#print axioms StageOrder.destinations
#print axioms observed_eq
#print axioms Retained.supplied_order
#print axioms begin_walk
end No.TapeRevision
