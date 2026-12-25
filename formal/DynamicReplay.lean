import Replay

/- Dynamic dependencies of a permutation support query in src/db.rs.
   A cache is scoped to one immutable program, query and integer pool.
   Lists model the bits of masks, counting occurrences even for aliases.
   Stamps use unbounded revisions. Eviction may always fall back to a scan. -/
namespace No.DynamicReplay

abbrev Mask := List Nat
abbrev Observations := Nat → Mask

inductive Support where
  | stable
  | missing
  | forced (cell value : Nat)
  deriving DecidableEq, Repr

structure Query where
  goal : Nat
  size : Nat
  free : List Nat
  occupied : List Nat
  allows : Nat → Nat → Bool

def Query.key (q : Query) := (q.goal, q.size)

def Query.pending (q : Query) :=
  (List.range' 1 q.size).filter fun v => !q.occupied.contains v

def Query.observe (q : Query) : Observations :=
  fun i => (List.range' 1 q.size).filter (q.allows i)

-- Inspect unoccupied values in increasing order. The first with fewer
-- than two supports determines the result, including the forced cell ID.
def support (a : Observations) (ids : List Nat) : Mask → Support
  | [] => .stable
  | v :: vs =>
    match ids.filter (fun i => (a i).contains v) with
    | [] => .missing
    | [i] => .forced i v
    | _ :: _ :: _ => support a ids vs

def fresh (q : Query) := support q.observe q.free q.pending

theorem congruent {a b : Observations} {ids : List Nat}
    (same : ∀ i ∈ ids, a i = b i) (vs : Mask) :
    support a ids vs = support b ids vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : ids.filter (fun i => (a i).contains v) =
        ids.filter (fun i => (b i).contains v) := by
      apply List.filter_congr
      intro i hi
      rw [same i hi]
    rw [support, support, eq, ih]

theorem stable_append (a : Observations) (ids tail : List Nat) {vs : Mask}
    (ok : support a ids vs = .stable) :
    support a (ids ++ tail) vs = .stable := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [support] at ok
    split at ok
    · contradiction
    · contradiction
    next i j rest eq =>
      rw [support, List.filter_append, eq]
      exact ih ok

structure Probe where
  reads : List Nat
  answer : Support
  deriving DecidableEq, Repr

-- The executable specification rescans the growing prefix. The Rust
-- loop maintains the equivalent "once" and "pending" masks incrementally.
def scan (a : Observations) (vs : Mask) (seen : List Nat) : List Nat → Probe
  | [] => ⟨seen, support a seen vs⟩
  | x :: xs =>
    if support a seen vs = .stable then ⟨seen,.stable⟩
    else scan a vs (seen ++ [x]) xs

def Probe.fits (r : Probe) (ids : List Nat) :=
  r.reads.isPrefixOf ids && (r.answer == .stable || r.reads.length == ids.length)

theorem scan_ok (a : Observations) (vs : Mask) (seen ids : List Nat) :
    let r := scan a vs seen ids
    r.fits (seen ++ ids) = true ∧ support a r.reads vs = r.answer := by
  induction ids generalizing seen with
  | nil => simp [scan, Probe.fits]
  | cons i ids ih =>
    rw [scan]
    split
    · rename_i stable
      simp [Probe.fits, List.isPrefixOf_iff_prefix, stable]
    · simpa using ih (seen ++ [i])

theorem Probe.recover {r : Probe} {ids : List Nat} {a : Observations} {vs : Mask}
    (shape : r.fits ids = true) (ok : support a r.reads vs = r.answer) :
    support a ids vs = r.answer := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at shape
  obtain ⟨⟨tail,rfl⟩, stable | full⟩ := shape
  · rw [stable] at ok ⊢
    exact stable_append _ _ _ ok
  · have : tail = [] := by simpa using full
    simpa [this] using ok

structure Stamp (α : Type) where
  value : α
  changed : Nat

-- Rechecking the same answer preserves its revision, even if its inputs changed.
def Stamp.update [DecidableEq α] (s : Stamp α) (now : Nat) (x : α) : Stamp α :=
  ⟨x, if s.value = x then s.changed else now⟩

theorem Stamp.backdate [DecidableEq α] (s : Stamp α) (now : Nat) (x : α)
    (later : s.changed < now) :
    (s.update now x).changed = s.changed ↔ s.value = x := by
  simp [update, Nat.ne_of_gt later]

-- Cells are keyed by group size and stable cell identity. Stamps must
-- survive intervening queries that touch a different set of cells.
abbrev Bank := Nat → Nat → Stamp Mask

def observe (bank : Bank) (q : Query) (now : Nat) (ids : List Nat) : Bank :=
  fun size i =>
    let old := bank size i
    if size = q.size ∧ i ∈ ids then old.update now (q.observe i) else old

structure Entry where
  key : Nat × Nat
  pending : Mask
  probe : Probe
  verified : Nat

-- An entry can be dirty. Any cell that has not changed since the scan
-- still carries the mask that determined the cached answer.
def Entry.tracks (e : Entry) (bank : Bank) :=
  ∃ a : Observations, support a e.probe.reads e.pending = e.probe.answer ∧
    ∀ i ∈ e.probe.reads, (bank e.key.2 i).changed ≤ e.verified → (bank e.key.2 i).value = a i

theorem Entry.observe_tracks {e : Entry} {bank : Bank} (ok : e.tracks bank)
    (q : Query) {now : Nat} (later : e.verified < now) (ids : List Nat) :
    e.tracks (observe bank q now ids) := by
  obtain ⟨a,answer,h⟩ := ok
  refine ⟨a,answer,?_⟩
  intro i hi unchanged
  specialize h i hi
  simp only [observe] at unchanged ⊢
  split at *
  · simp only [Stamp.update] at unchanged ⊢
    split at unchanged <;> grind
  · grind

def Entry.hit (e : Entry) (bank : Bank) (q : Query) (now : Nat) :=
  e.key == q.key && e.pending == q.pending && e.probe.fits q.free &&
    e.probe.reads.all fun i => decide (((bank q.size i).update now (q.observe i)).changed ≤ e.verified)

theorem Entry.hit_ok {e : Entry} {bank : Bank} {q : Query} {now : Nat}
    (ok : e.tracks bank) (later : e.verified < now) (hit : e.hit bank q now = true) :
    fresh q = e.probe.answer := by
  simp only [Entry.hit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hit
  obtain ⟨⟨⟨key,vs⟩,shape⟩,same⟩ := hit
  obtain ⟨a,answer,h⟩ := ok
  rw [key] at h
  rw [vs] at answer
  apply Probe.recover shape
  rw [← answer]
  apply congruent
  intro i hi
  specialize same i hi
  specialize h i hi
  simp only [Stamp.update, Query.key] at same h
  split at same <;> grind

def collect (q : Query) (now : Nat) : Entry :=
  ⟨q.key, q.pending, scan q.observe q.pending [] q.free, now⟩

theorem collect_ok (q : Query) (now : Nat) :
    (collect q now).probe.answer = fresh q := by
  obtain ⟨fits,ok⟩ := scan_ok q.observe q.pending [] q.free
  exact (Probe.recover fits ok).symm

-- A failed validation can have read more cells than the new scan needs.
-- Those observations can refresh the shared bank. They do not belong to
-- the new entry's read set unless its own scan inspected them.
theorem collect_tracks (q : Query) (now : Nat) (bank : Bank) (extra : List Nat) :
    let e := collect q now
    e.tracks (observe bank q now (e.probe.reads ++ extra)) := by
  refine ⟨q.observe,(scan_ok q.observe q.pending [] q.free).2,?_⟩
  intro i hi _
  simp only [observe, collect, Query.key] at hi ⊢
  simp [hi, Stamp.update]

-- One group entry and the bank it shares with other goals. The additional
-- result stamp describes what a consumer caching this support answer may
-- safely backdate. The Rust implementation currently stamps cells only.
structure Cache where
  group : Entry
  cells : Bank
  now : Nat
  changed : Nat

def Entry.output (e : Entry) := (e.key, e.probe.answer)
def Cache.valid (c : Cache) :=
  c.group.tracks c.cells ∧ c.group.verified ≤ c.now ∧ c.changed ≤ c.now

def start (q : Query) : Cache :=
  let e := collect q 0
  ⟨e, observe (fun _ _ => ⟨[],0⟩) q 0 (e.probe.reads ++ []), 0, 0⟩

theorem start_ok (q : Query) :
    (start q).valid ∧ (start q).group.output = (q.key, fresh q) := by
  exact ⟨⟨collect_tracks q 0 _ [], Nat.le_refl _, Nat.le_refl _⟩,
    Prod.ext rfl (collect_ok q 0)⟩

def Cache.step (c : Cache) (q : Query) (extra : List Nat := []) : Cache :=
  let now := c.now + 1
  let e := if c.group.hit c.cells q now then c.group else collect q now
  let output : Stamp ((Nat × Nat) × Support) := ⟨c.group.output,c.changed⟩
  ⟨e, observe c.cells q now (e.probe.reads ++ extra), now,
    (output.update now e.output).changed⟩

theorem Cache.step_ok {c : Cache} (ok : c.valid) (q : Query) (extra : List Nat) :
    let n := c.step q extra
    n.valid ∧ n.group.output = (q.key, fresh q) ∧
      (n.changed = c.changed ↔ c.group.output = (q.key, fresh q)) := by
  obtain ⟨tracks, verified, changed⟩ := ok
  have later := Nat.lt_succ_of_le verified
  let now := c.now + 1
  let prior : Stamp ((Nat × Nat) × Support) := ⟨c.group.output,c.changed⟩
  let e := if c.group.hit c.cells q now then c.group else collect q now
  have result : e.tracks (observe c.cells q now (e.probe.reads ++ extra)) ∧
      e.verified ≤ now ∧ e.output = (q.key, fresh q) := by
    dsimp only [e]
    split
    · rename_i hit
      have correct := Entry.hit_ok tracks later hit
      simp only [Entry.hit, Bool.and_eq_true, beq_iff_eq] at hit
      exact ⟨Entry.observe_tracks tracks q later _, Nat.le_of_lt later, Prod.ext hit.1.1.1 correct.symm⟩
    · exact ⟨collect_tracks q now c.cells extra, Nat.le_refl _, Prod.ext rfl (collect_ok ..)⟩
  have clock : prior.changed < now := Nat.lt_succ_of_le changed
  have le : (prior.update now e.output).changed ≤ now := by
    simp only [Stamp.update]; split <;> omega
  refine ⟨⟨result.1,result.2.1,le⟩,result.2.2,?_⟩
  change (prior.update now e.output).changed = prior.changed ↔ prior.value = (q.key, fresh q)
  rw [Stamp.backdate _ _ _ clock, result.2.2]

-- A redundant domain edit outside the group size leaves the mask alone.
-- If a support moves from the second cell to the third, the answer still
-- backdates but the new dependency must be checked on a later edit.
section
private def test (xs : List Nat) (allow : Nat → Nat → Bool) : Query :=
  ⟨7, 2, xs, [], allow⟩
private def init := start (test [1,2,3] fun _ _ => true)
private def redundant := test [1,2,4] fun _ v => v != 9
private def moved := test [1,2,3] fun i v => v == 1 || i != 2
private def refreshed := init.step moved
private def lost := test [1,2,3] fun i v => v == 1 || i == 1

#guard init.group.probe.reads == [1,2]
#guard init.group.hit init.cells redundant 1
#guard !init.group.hit init.cells moved 1
#guard refreshed.changed == init.changed && refreshed.group.probe.reads == [1,2,3]
#guard (refreshed.step lost).group.probe.answer == .forced 1 2
#guard (refreshed.step lost).changed == 2
#guard !init.group.hit init.cells {redundant with goal := 8} 1
#guard !init.group.hit init.cells {redundant with size := 3} 1
#guard !init.group.hit init.cells {redundant with occupied := [1]} 1
#guard !init.group.hit init.cells {redundant with free := [2,1]} 1
#guard !(refreshed.step lost).group.hit (refreshed.step lost).cells {lost with free := [1,2,3,4]} 3
end

#print axioms stable_append
#print axioms scan_ok
#print axioms Entry.observe_tracks
#print axioms Entry.hit_ok
#print axioms start_ok
#print axioms Cache.step_ok
end No.DynamicReplay
