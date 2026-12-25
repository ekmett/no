import ExactAllocation
import FieldAllocation

/- The exact allocator follows gates and releases a prefix of declarations.
   The Rust visitor follows declarations and advances through a prefix of
   gates. Identify the precise cursor at every publication, including the
   first durable prefix and declarations blocked by a later definition. -/
namespace No.ExactCursor
open ExactSweep AffineTape Boundary
open SlotSweep (Colors)

def ticks (es : List Event) := (es.filterMap Event.gate).length

private theorem ticks_append (xs ys : List Event) :
    ticks (xs ++ ys) = ticks xs + ticks ys := by simp [ticks]

private theorem ticks_emit (ids : List Nat) : ticks (ids.map Event.emit) = 0 := by
  induction ids <;> simp_all [ticks,Event.gate]

-- Locate a declaration in the batch released at one gate or in the
-- remaining suffix. A batch of declarations never advances the cursor.
private theorem split_batch {ids : List Nat} {es before i after}
    (order : ids.map Event.emit ++ es = before ++ .emit i :: after) :
    (i ∈ ids ∧ ticks before = 0) ∨
      ∃ prior, before = ids.map Event.emit ++ prior ∧ es = prior ++ .emit i :: after := by
  induction ids generalizing before with
  | nil => exact .inr ⟨before,rfl,order⟩
  | cons j ids ih =>
    cases before with
    | nil =>
      cases order
      exact .inl ⟨by simp,rfl⟩
    | cons e before =>
      obtain ⟨rfl,rest⟩ := List.cons.inj order
      rcases ih rest with ⟨mem,none⟩ | ⟨prior,rfl,hit⟩
      · exact .inl ⟨List.mem_cons_of_mem _ mem,none⟩
      · exact .inr ⟨prior,rfl,hit⟩

private def Ready (waiting : Blocked) (ids : List Nat) :=
  ∃ i rest, ids = i :: rest ∧ i ∉ waiting

private def free (waiting : Blocked) (i : Nat) := !(waiting.contains i)

private theorem locked (waiting : Blocked) (ids : List Nat) :
    ¬ Ready waiting (ids.dropWhile (free waiting)) := by
  induction ids with
  | nil => simp [Ready]
  | cons i ids ih =>
    by_cases clear : free waiting i
    · rwa [List.dropWhile_cons_of_pos clear]
    · rw [List.dropWhile_cons_of_neg clear]
      rintro ⟨j,tail,eq,absent⟩
      cases eq
      exact clear (by simp [free,← Bool.not_eq_true,Std.HashSet.contains_iff_mem,absent])

private def Latest (before : List Event) (i : Nat) :=
  ∃ first d tail, before = first ++ Event.define d :: tail ∧ ticks tail = 0 ∧ d.z ≤ i

-- Either a declaration was ready on entry and was published at the
-- first opportunity, or its final preceding gate defined a blocker.
private def Prompt (waiting : Blocked) (ids : List Nat) (es : List Event) :=
  ∀ before i after, es = before ++ .emit i :: after →
    (Ready waiting ids ∧ ticks before = min 1 (ticks es)) ∨ Latest before i

private theorem release {waiting next : Blocked} {ids : List Nat} {es : List Event}
    (e : Event) (gate : e.gate.isSome)
    (change : ∀ i ∈ waiting, i ∉ next → ∃ d, e = .define d ∧ d.z = i)
    (sorted : ids.Pairwise (· ≤ ·))
    (rest : Prompt next (ids.dropWhile (free next)) es) :
    Prompt waiting ids (e :: ((ids.takeWhile (free next)).map Event.emit ++ es)) := by
  intro before i after order
  cases before with
  | nil => cases order; contradiction
  | cons a before =>
    obtain ⟨rfl,eq⟩ := List.cons.inj order
    rcases split_batch eq with ⟨mem,none⟩ | ⟨prior,rfl,later⟩
    · cases ids with
      | nil => simp at mem
      | cons j ids =>
        by_cases blocked : j ∈ waiting
        · have done : free next j := by
            apply Decidable.byContradiction
            intro bad
            rw [List.takeWhile_cons_of_neg bad] at mem
            contradiction
          have clear : j ∉ next := by
            simpa [free,← Bool.not_eq_true,Std.HashSet.contains_iff_mem] using done
          obtain ⟨d,rfl,rfl⟩ := change j blocked clear
          refine .inr ⟨[],_,before,rfl,none,?_⟩
          rw [List.takeWhile_cons_of_pos done] at mem
          rcases List.mem_cons.mp mem with rfl | inside
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp sorted).1 _ ((List.takeWhile_sublist _).subset inside)
        · refine .inl ⟨⟨j,ids,rfl,blocked⟩,?_⟩
          obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp gate
          simp only [ticks,List.filterMap_cons,hg,List.length_cons] at none ⊢
          omega
    · obtain ⟨first,d,tail,rfl,ticks,le⟩ :=
        (rest _ _ _ later).resolve_left (fun h => locked next ids h.1)
      exact .inr ⟨e :: ((ids.takeWhile (free next)).map Event.emit ++ first),d,tail,
        by simp,ticks,le⟩

private def destinations (rows : List (Gate × Option Def)) :=
  (rows.filterMap Prod.snd).map Def.z

private theorem prompt_schedule (rows waiting pending acc)
    (sorted : List.Pairwise (· ≤ ·) pending)
    (future : ∀ i ∈ waiting, i ∈ destinations rows) :
    ∃ es, schedule rows waiting pending acc = acc.toList ++ es ∧ Prompt waiting pending es := by
  induction rows generalizing waiting pending acc with
  | nil =>
    refine ⟨_,rfl,?_⟩
    intro before i after order
    have split := split_batch (ids:=pending) (es:=[]) (before:=before) (i:=i) (after:=after)
      (by simpa using order)
    rcases split with ⟨mem,zero⟩ | ⟨_,_,bad⟩
    · cases pending with
      | nil => contradiction
      | cons j ids =>
        have ready : j ∉ waiting := fun h => by have := future _ h; contradiction
        exact .inl ⟨⟨_,_,rfl,ready⟩,by rw [zero,ticks_emit]; rfl⟩
    · simp at bad
  | cons row rows ih =>
    obtain ⟨g,d⟩ := row
    have step (w : Blocked) (e : Event) (gate : e.gate.isSome)
        (change : ∀ i ∈ waiting, i ∉ w → ∃ d, e = .define d ∧ d.z = i)
        (keep : ∀ i ∈ w, i ∈ destinations rows) :
        let out := (pending.takeWhile (free w)).map Event.emit
        ∃ es, schedule rows w (pending.dropWhile (free w)) (acc.push e ++ out.toArray) =
          acc.toList ++ es ∧ Prompt waiting pending es := by
      intro out
      obtain ⟨es,eq,ok⟩ := ih w _ (acc.push e ++ out.toArray)
        (sorted.sublist (List.dropWhile_sublist _)) keep
      exact ⟨_,by rw [eq]; simp [out],release e gate change sorted ok⟩
    cases d with
    | none =>
      exact step waiting (.test g) rfl (fun _ h ne => (ne h).elim) future
    | some d =>
      refine step (waiting.erase d.z) (.define d) rfl ?_ ?_
      · intro i mem gone
        exact ⟨_,rfl,by simpa [Std.HashSet.mem_erase,mem] using gone⟩
      · intro i mem
        obtain ⟨ne,old⟩ := Std.HashSet.mem_erase.mp mem
        exact (List.mem_cons.mp (future i old)).resolve_left
          (fun eq => by subst i; simp at ne)

theorem prompt (p : Record.Plan) {before i after}
    (order : events p = before ++ .emit i :: after) :
    ticks before = min 1 p.gates.length ∨
      ∃ first d tail, before = first ++ Event.define d :: tail ∧ ticks tail = 0 ∧ d.z ≤ i := by
  let rows := collectGates .opening p.slots.toArray (fun g d => some (g,d)) p.gates ∅
  have ids : destinations rows = (definitions .opening p).map Def.z := by
    unfold destinations rows
    rw [project_collect]
    rfl
  obtain ⟨es,eq,proof⟩ := prompt_schedule rows (blocked p) (List.range p.slots.length) #[]
    List.pairwise_le_range (fun j mem => by rw [ids]; simpa [blocked] using mem)
  change events p = es at eq
  subst es
  rcases proof _ _ _ order with ⟨_,h⟩ | late
  · exact .inl (by simpa [ticks,gate_order] using h)
  · exact .inr late

-- Rust stores only the first arithmetic read in its wire table.
-- A generated wire has no earlier use, even in an exact comparison.
theorem first_ring {p left d right}
    (order : events p = left ++ .define d :: right) :
    FieldAllocation.first p.gates d.z = ticks left := by
  have start := ExactAllocation.first_contact order
  have gates := gate_order p
  rw [order,List.filterMap_append,List.filterMap_cons] at gates
  change left.filterMap Event.gate ++ d.gate :: right.filterMap Event.gate = p.gates at gates
  rw [← gates,List.findIdx_append] at start
  have before : ¬ (left.filterMap Event.gate).findIdx
      (fun g => (SlotPeak.reads g).contains d.z) < ticks left := by
    intro bad
    obtain ⟨g,earlier,used⟩ := List.findIdx_lt_length.mp bad
    have plain : g.reads.contains d.z := by
      unfold SlotPeak.reads at used
      split at used <;> first | exact used | contradiction
    have early := (List.findIdx_lt_length (p:=fun g : Gate => g.reads.contains d.z)).mpr
      ⟨g,earlier,plain⟩
    rw [if_pos early] at start
    exact Nat.ne_of_lt early start
  have atGate : (SlotPeak.reads d.gate).contains d.z := by
    cases op : d.op <;> simp [SlotPeak.reads,Wiring.layout,Def.gate,op,Gate.reads]
  unfold ticks at before
  rw [FieldAllocation.first,← gates,List.findIdx_append,if_neg before,List.findIdx_cons,atGate]
  simp [ticks]

private theorem prior {p before i after j}
    (order : events p = before ++ .emit i :: after) (le : j ≤ i)
    (generated : j ∈ (definitions .opening p).map Def.z) :
    j ∈ before.flatMap Event.writes := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact scheduled_inputs p _ _ _ order _ List.mem_cons_self generated
  have all := (traversal p).2.2
  rw [order,List.filterMap_append,List.filterMap_cons] at all
  change before.filterMap Event.output ++ i :: after.filterMap Event.output =
    List.range p.slots.length at all
  have inside : i ∈ List.range p.slots.length := by rw [← all]; simp
  have mem := List.mem_range.mpr (Nat.lt_trans lt (List.mem_range.mp inside))
  have sorted : (List.range p.slots.length).Pairwise (· < ·) := List.pairwise_lt_range
  rw [← all] at mem sorted
  have old : j ∈ before.filterMap Event.output := by
    apply (List.mem_append.mp mem).resolve_right
    intro later
    rcases List.mem_cons.mp later with rfl | rest
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 j rest
      omega
  obtain ⟨e,seen,hit⟩ := List.mem_filterMap.mp old
  have emit : e = .emit j := by cases e <;> simp [Event.output] at hit <;> rw [hit]
  subst e
  obtain ⟨left,right,rfl⟩ := List.append_of_mem seen
  have early := scheduled_inputs p left (.emit j) (right ++ .emit i :: after)
    (by simpa using order) j List.mem_cons_self generated
  rw [List.flatMap_append]
  exact List.mem_append_left _ early

-- A durable word never waits for its own definition. Process one
-- initial gate when available, then stop at a generated word's first
-- arithmetic contact unless that gate has already been visited.
def advance (gates : Nat) (c : Colors) (first : Nat → Nat) (prior i : Nat) :=
  let prev := max prior (min 1 gates)
  if c.slot i < c.peak then max prev (first i + 1) else prev

-- Gate position after the first n publications.
def cursor (p : Record.Plan) (c : Colors) : Nat → Nat
  | 0 => 0
  | n+1 => advance p.gates.length c (FieldAllocation.first p.gates) (cursor p c n) n

theorem cursor_le {p c n m} :
    cursor p c n ≤ m ↔ (0 < n → min 1 p.gates.length ≤ m) ∧
      ∀ i < n, c.slot i < c.peak → FieldAllocation.first p.gates i < m := by
  induction n with
  | zero => simp [cursor]
  | succ n ih =>
    have next : cursor p c (n+1) ≤ m ↔
        cursor p c n ≤ m ∧ min 1 p.gates.length ≤ m ∧
        (c.slot n < c.peak → FieldAllocation.first p.gates n < m) := by
      rw [cursor,advance]
      split
      next live => simp [Nat.max_le,live,Nat.succ_le_iff]
      next durable => simp [Nat.max_le,durable]
    rw [next,ih]
    constructor
    · rintro ⟨⟨_,earlier⟩,base,now⟩
      refine ⟨fun _ => base,?_⟩
      intro i lt active
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | old
      · exact now active
      · exact earlier _ old active
    · rintro ⟨base,each⟩
      have init := base (Nat.zero_lt_succ _)
      exact ⟨⟨fun _ => init,fun i lt => each i (by omega)⟩,init,each n (by omega)⟩

-- No request advances the cursor before the first publication. With
-- no scratch, that initial gate is the only one a lazy walk can cross.
theorem zero_slots (p : Record.Plan) {c : Colors} (empty : c.peak = 0) (n) :
    cursor p c n = if n = 0 then 0 else min 1 p.gates.length := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false]
    apply Nat.le_antisymm
    · exact cursor_le.mpr ⟨fun _ => Nat.le_refl _,by simp [empty]⟩
    · exact (cursor_le.mp (Nat.le_refl _)).1 (Nat.zero_lt_succ _)

-- The gate-driven schedule used for allocation and the declaration-
-- driven visitor reach each wire at exactly the same gate position.
theorem publication {p c before i after} (safe : validate p c = true)
    (order : events p = before ++ .emit i :: after) :
    ticks before = cursor p c (i+1) := by
  have enabled := prompt p order
  have lower := cursor_le.mp (Nat.le_refl (cursor p c (i+1)))
  apply Nat.le_antisymm
  · rcases enabled with early | ⟨left,d,tail,rfl,empty,le⟩
    · exact early ▸ lower.1 (Nat.zero_lt_succ _)
    have atStep : events p = left ++ .define d :: (tail ++ .emit i :: after) := by
      simpa using order
    have generated : d.z ∈ (definitions .opening p).map Def.z := by
      rw [← (traversal p).1,atStep,List.filterMap_append,List.filterMap_cons]
      simp [Event.definition]
    have bound := lower.2 d.z (Nat.lt_succ_of_le le) (hidden_slot safe generated)
    rw [first_ring atStep] at bound
    rw [ticks_append]
    simp only [ticks,List.filterMap_cons,Event.gate,List.length_cons] at empty bound ⊢
    omega
  · apply cursor_le.mpr
    constructor
    · intro _
      rcases enabled with early | ⟨left,d,tail,rfl,_,_⟩
      · exact Nat.le_of_eq early.symm
      · rw [ticks_append]
        simp [ticks,Event.gate]
        omega
    intro j lt active
    have role := address safe j
    have hidden : j ∈ (definitions .opening p).map Def.z := by
      split at role
      · assumption
      · exact (Nat.ne_of_lt active role).elim
    have mem := prior order (Nat.le_of_lt_succ lt) hidden
    rw [writes_eq] at mem
    obtain ⟨d,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨e,mem,here⟩ := List.mem_filterMap.mp hit
    have defn : e = .define d := by cases e <;> simp [Event.definition] at here <;> rw [here]
    subst e
    obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
    have atStep : events p = left ++ .define d :: (right ++ .emit i :: after) := by
      simpa using order
    rw [first_ring atStep,ticks_append]
    simp [ticks,Event.gate]

#print axioms cursor_le
#print axioms zero_slots
#print axioms prompt
#print axioms first_ring
#print axioms publication
end No.ExactCursor
