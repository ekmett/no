import Replay

/- Permutation support in src/db.rs and Constraints::support in src/solver.rs.
   A cache is scoped to one immutable program, query and integer pool.
   Cell masks denote lists of values. The packed scan counts each alias.
   Stamps use unbounded revisions. Eviction may always fall back to a scan. -/
namespace No.DynamicReplay

abbrev Mask := List Nat
abbrev Observations := Nat → Mask

inductive Support where
  | stable
  | missing
  | forced (cell value : Nat)
  deriving DecidableEq, Repr

abbrev Bounds := Nat → Nat → Bool

structure Group where
  goal : Nat
  size : Nat
  free : List Nat
  occupied : List Nat

def Group.key (q : Group) := (q.goal, q.size)

def Group.pending (q : Group) :=
  (List.range' 1 q.size).filter fun v => !q.occupied.contains v

def masks (b : Bounds) (size : Nat) : Observations :=
  fun i => (List.range' 1 size).filter (b i)

def hits (a : Observations) (seen : List Nat) (v : Nat) :=
  seen.filter fun i => (a i).contains v

-- Inspect unoccupied values in increasing order. The first with fewer
-- than two supports determines the result, including the forced cell ID.
def support (a : Observations) (ids : List Nat) : Mask → Support
  | [] => .stable
  | v :: vs =>
    match hits a ids v with
    | [] => .missing
    | [i] => .forced i v
    | _ :: _ :: _ => support a ids vs

def fresh (b : Bounds) (q : Group) := support (masks b q.size) q.free q.pending

-- Groups are ordered. A missing value or a forced assignment ends the
-- search even if a later group would have produced a different action.
def cold (b : Bounds) : List Group → Support
  | [] => .stable
  | q :: qs =>
    let action := fresh b q
    if action == .stable then cold b qs else action

theorem congruent {a b : Observations} {ids : List Nat}
    (same : ∀ i ∈ ids, a i = b i) (vs : Mask) :
    support a ids vs = support b ids vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : hits a ids v = hits b ids v := by
      apply List.filter_congr
      intro i hi
      rw [same i hi]
    rw [support, support, eq, ih]

theorem stable_iff (a : Observations) (seen : List Nat) (vs : Mask) :
    support a seen vs = .stable ↔ ∀ v ∈ vs, 2 ≤ (hits a seen v).length := by
  induction vs with
  | nil => simp [support]
  | cons v vs ih =>
    rw [support, List.forall_mem_cons]
    match hits a seen v with
    | [] | [_] => simp
    | _ :: _ :: _ => simpa using ih

theorem stable_append (a : Observations) (ids tail : List Nat) {vs : Mask}
    (ok : support a ids vs = .stable) :
    support a (ids ++ tail) vs = .stable := by
  rw [stable_iff] at ok ⊢
  intro v hv
  exact Nat.le_trans (ok _ hv) (by simp [hits,List.filter_append])

structure Probe where
  reads : List Nat
  answer : Support
  deriving DecidableEq, Repr

-- Reference scan by counting. Tally.probe_eq justifies replacing this
-- with the two incremental bit masks in the solver.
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

-- A group of at most w values fits in one w-bit word. Value 1 occupies
-- the low bit. The pending bit for a value clears at its second
-- occurrence, even when both occurrences are aliases of the same cell.
namespace Tally

def pack (w : Nat) (xs : Mask) : BitVec w :=
  BitVec.cast (by simp) (BitVec.ofBoolListLE ((List.range w).map fun i => xs.contains (i+1)))

def has (x : BitVec w) (v : Nat) := x.getLsbD (v-1)

theorem has_pack {v : Nat} (lo : 0 < v) (hi : v ≤ w) (xs : Mask) :
    has (pack w xs) v = xs.contains v := by
  simp [has,pack,List.getD_eq_getElem?_getD,List.getElem?_range (show v-1 < w by omega),
    Nat.sub_add_cancel lo]

structure Counts (w : Nat) where
  once : BitVec w
  pending : BitVec w

def push (t : Counts w) (word : BitVec w) : Counts w :=
  ⟨t.once ||| word, t.pending &&& ~~~(t.once &&& word)⟩

def Counts.correct (t : Counts w) (a : Observations) (seen : List Nat) (vs : Mask) :=
  ∀ v, 0 < v → v ≤ w →
    (has t.once v ↔ 0 < (hits a seen v).length) ∧
    (has t.pending v ↔ v ∈ vs ∧ (hits a seen v).length < 2)

def start (w : Nat) (q : Group) : Counts w :=
  ⟨0, (~~~(0 : BitVec w) >>> (w - q.size)) &&& ~~~(pack w q.occupied)⟩

theorem start_ok (w : Nat) (a : Observations) (q : Group) :
    (start w q).correct a [] q.pending := by
  intro v lo hi
  have bit := has_pack lo hi q.occupied
  have pending : v ∈ q.pending ↔ v ≤ q.size ∧ v ∉ q.occupied := by
    simp [Group.pending,List.mem_range'_1]
    grind
  unfold has at bit
  simp [start,hits,has,bit,pending]
  grind

theorem push_ok {a : Observations} {seen vs : List Nat} {t : Counts w}
    (ok : t.correct a seen vs) (i : Nat) :
    (push t (pack w (a i))).correct a (seen ++ [i]) vs := by
  intro v lo hi
  have bit := has_pack lo hi (a i)
  obtain ⟨once,pending⟩ := ok v lo hi
  simp only [push,hits,List.filter_append,has, BitVec.getLsbD_or,BitVec.getLsbD_and,
    BitVec.getLsbD_not,decide_eq_true (show v - 1 < w by omega)] at *
  simp only [bit, List.length_append, List.filter_cons, List.filter_nil]
  split <;> grind

theorem zero_iff {a : Observations} {seen vs : List Nat} {t : Counts w}
    (ok : t.correct a seen vs) (bound : ∀ v ∈ vs, 0 < v ∧ v ≤ w) :
    t.pending = 0 ↔ support a seen vs = .stable := by
  rw [stable_iff]
  constructor
  · intro h v hv
    obtain ⟨lo,hi⟩ := bound v hv
    have bit := (ok v lo hi).2
    simpa [h,hv,has] using bit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    specialize h (i+1)
    have bit := (ok (i+1) (by omega) hi).2
    simp [has] at bit ⊢
    grind

-- Test the least pending value first. A set once bit guarantees that
-- there is a first supporting cell.
def finish (words : Nat → BitVec w) (seen : List Nat) (t : Counts w) : Mask → Support
  | [] => .stable
  | v :: vs =>
    if has t.pending v then
      if has t.once v then
        match seen.find? (fun i => has (words i) v) with
        | some i => .forced i v
        | none => .missing
      else .missing
    else finish words seen t vs

private theorem finish_eq {a : Observations} {seen vs : List Nat} {t : Counts w}
    (ok : t.correct a seen vs) (bound : ∀ v ∈ vs, 0 < v ∧ v ≤ w)
    (rest : Mask) (incl : rest ⊆ vs) :
    finish (fun i => pack w (a i)) seen t rest = support a seen rest := by
  induction rest with
  | nil => rfl
  | cons v rest ih =>
    have hv := incl (List.mem_cons_self ..)
    obtain ⟨lo,hi⟩ := bound v hv
    obtain ⟨once,pending⟩ := ok v lo hi
    specialize ih (fun _ h => incl (List.mem_cons_of_mem _ h))
    have found : seen.find? (fun i => has (pack w (a i)) v) = (hits a seen v).head? := by
      simp [has_pack lo hi,hits]
    simp only [finish,found,support,once,pending,hv,true_and]
    match hits a seen v with
    | [] | [_] => simp
    | _ :: _ :: _ => simpa using ih

def read (words : Nat → BitVec w) (vs : Mask) (seen : List Nat) (t : Counts w) : List Nat → Probe
  | [] => ⟨seen,finish words seen t vs⟩
  | i :: ids =>
    if t.pending = 0 then ⟨seen,.stable⟩
    else read words vs (seen ++ [i]) (push t (words i)) ids

private theorem read_eq {a : Observations} {seen vs : List Nat} {t : Counts w}
    (ok : t.correct a seen vs) (bound : ∀ v ∈ vs, 0 < v ∧ v ≤ w) (ids : List Nat) :
    read (fun i => pack w (a i)) vs seen t ids = scan a vs seen ids := by
  induction ids generalizing seen t with
  | nil => simp only [read,scan,finish_eq ok bound vs (fun _ h => h)]
  | cons i ids ih =>
    simp only [read,scan,zero_iff ok bound,ih (push_ok ok i)]

def probe (w : Nat) (a : Observations) (q : Group) :=
  read (fun i => pack w (a i)) q.pending [] (start w q) q.free

theorem probe_eq {q : Group} (size : q.size ≤ w) (a : Observations) :
    probe w a q = scan a q.pending [] q.free := by
  apply read_eq (start_ok w a q)
  intro v hv
  simp only [Group.pending,List.mem_filter,List.mem_range'_1] at hv
  omega

end Tally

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

-- Word comparisons and equality in one immutable pool are interpreted
-- as Int order and equality. Word::small(v) represents v for 1 ≤ v ≤ 64.
structure Domain where
  low : Option Int
  high : Option Int
  excluded : List Int

namespace Domain

def allows (d : Domain) (v : Nat) :=
  d.low.all (· ≤ (v : Int)) && d.high.all ((v : Int) ≤ ·) && !d.excluded.contains (v : Int)

def bounds (d : Nat → Domain) : Bounds := fun i => (d i).allows

-- Every shift count must be in range before conversion to a machine index.
private def shift (n : Int) (_valid : 0 ≤ n ∧ n < 64) := n.toNat

private def clear {lo hi : Int} (lower : 1 ≤ lo) (upper : hi ≤ 64) (word : BitVec 64) (x : Int) :=
  if h : lo ≤ x ∧ x ≤ hi then word &&& ~~~(1#64 <<< shift (x - 1) (by omega)) else word

private def interval {lo hi : Int} (lower : 1 ≤ lo) (upper : hi ≤ 64) (ok : lo ≤ hi) :=
  let all := BitVec.allOnes 64
  (all <<< shift (lo - 1) (by omega)) &&& (all >>> shift (64 - hi) (by omega))

def project (d : Domain) (size : Nat) (fit : size ≤ 64) : BitVec 64 :=
  let lo := max 1 (d.low.getD 1)
  let hi := min (size : Int) (d.high.getD size)
  if empty : lo > hi then 0 else
  have lower : 1 ≤ lo := by omega
  have upper : hi ≤ 64 := by omega
  d.excluded.foldl (clear lower upper) (interval lower upper (by omega))

private theorem clear_iff {lo hi : Int} {j : Nat} (bit : j < 64) (lower : 1 ≤ lo) (upper : hi ≤ 64)
    (xs : List Int) (w : BitVec 64) (inside : w.getLsbD j → lo ≤ (j : Int) + 1 ∧ (j : Int) + 1 ≤ hi) :
    (xs.foldl (clear lower upper) w).getLsbD j ↔ w.getLsbD j ∧ (j : Int) + 1 ∉ xs := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    all_goals
      simp only [clear,shift,List.mem_cons]
      split <;> simp [bit] at inside ⊢ <;> grind

private theorem interval_iff {lo hi : Int} {j : Nat} (bit : j < 64)
    (lower : 1 ≤ lo) (upper : hi ≤ 64) (ok : lo ≤ hi) :
    (interval lower upper ok).getLsbD j ↔ lo ≤ (j : Int) + 1 ∧ (j : Int) + 1 ≤ hi := by
  simp only [interval,shift,BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes]
  simp
  omega

theorem project_eq {size : Nat} (fit : size ≤ 64) (d : Nat → Domain) (i : Nat) :
    (d i).project size fit = Tally.pack 64 (masks (bounds d) size i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j bit
  have packed := Tally.has_pack (v := j+1) (by omega) bit
  simp only [Tally.has, Nat.add_sub_cancel] at packed
  rw [packed, Bool.eq_iff_iff, List.contains_iff_mem]
  have spec : j+1 ∈ masks (bounds d) size i ↔
      (max 1 ((d i).low.getD 1) ≤ (j : Int) + 1 ∧
        (j : Int) + 1 ≤ min (size : Int) ((d i).high.getD size)) ∧
          (j : Int) + 1 ∉ (d i).excluded := by
    cases h : (d i).low <;> cases k : (d i).high <;>
      simp [bounds,masks,List.mem_range'_1,allows,h,k] <;> grind
  rw [spec]
  simp only [project]
  split
  · simp; omega
  · rw [clear_iff bit, interval_iff bit]
    exact (interval_iff bit _ _ _).mp

-- Assume index_value succeeds exactly on [0,limit] and negative
-- detects the sign when it fails. Rust saturates endpoints by sign
-- and skips holes with no machine index.
def indexed (d : Domain) (limit : Int) : Domain :=
  let clamp := fun x => min limit (max 0 x)
  ⟨d.low.map clamp, d.high.map clamp, d.excluded.filter fun x => 0 ≤ x && x ≤ limit⟩

theorem indexed_eq {size : Nat} (fit : size ≤ 64) (d : Nat → Domain) (i : Nat)
    {limit : Int} (wide : 64 < limit) :
    ((d i).indexed limit).project size fit = (d i).project size fit := by
  rw [project_eq fit (fun j => (d j).indexed limit) i, project_eq fit d]
  apply congrArg (Tally.pack 64)
  apply List.filter_congr
  intro v hv
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hv
  cases h : (d i).low <;> cases k : (d i).high <;>
    simp [bounds,indexed,allows,h,k] <;> grind

-- Filtering a shared all_distinct batch preserves membership for
-- every integer, including values outside the group. Both bounds
-- must be explicit. No enumeration origin is assumed.
theorem filter_batch {lo hi : Int} (lower : 1 ≤ lo) (upper : hi ≤ 64)
    (prior batch : List Int) (x : Int) :
    (lo ≤ x ∧ x ≤ hi ∧ x ∉ prior ++ (batch.filter fun v => 1 ≤ v && v ≤ 64)) ↔
    (lo ≤ x ∧ x ≤ hi ∧ x ∉ prior ++ batch) := by
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  grind

-- Packing is injective on masks filtered from the same ascending range.
theorem backdate {size now : Nat} (fit : size ≤ 64) (old new : Nat → Domain) (i : Nat)
    (s : Stamp (Option Mask)) (prior : s.value = some (masks (bounds old) size i))
    (later : s.changed < now) :
    (s.update now (some (masks (bounds new) size i))).changed = s.changed ↔
      (old i).project size fit = (new i).project size fit := by
  rw [Stamp.backdate _ _ _ later, prior, Option.some.injEq, project_eq fit old, project_eq fit new]
  refine ⟨congrArg (Tally.pack 64), ?_⟩
  intro same
  apply List.filter_congr
  intro v hv
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hv
  have bit := congrArg (fun word => Tally.has word v) same
  simp [Tally.has_pack lo (show v ≤ 64 by omega), masks, bounds, hv] at bit
  exact bit

#guard project ⟨some 63, none, [-1,63,65,63]⟩ 64 (by decide) == 1#64 <<< 63
#guard project ⟨none, some (-1), []⟩ 64 (by decide) == 0

end Domain

-- Cells are shared across goals of the same size. An unobserved cell
-- starts without a mask, even if it will turn out to allow no values.
abbrev Bank := Nat → Nat → Stamp (Option Mask)

def observe (bank : Bank) (b : Bounds) (now size : Nat) (ids : List Nat) : Bank :=
  fun s i =>
    let old := bank s i
    if s = size ∧ i ∈ ids then old.update now (some (masks b s i)) else old

structure Entry where
  pending : Mask
  probe : Probe
  verified : Nat

-- An older entry can be dirty. Any unchanged dependency still has the
-- mask from its scan. An entry scanned in this revision already knows its
-- inputs, since every group in the revision sees the same bounds.
def Entry.tracks (e : Entry) (bank : Bank) (b : Bounds) (now size : Nat) :=
  e.verified ≤ now ∧
  ∃ a : Observations, support a e.probe.reads e.pending = e.probe.answer ∧
    ∀ i ∈ e.probe.reads,
      ((bank size i).changed ≤ e.verified → (bank size i).value = some (a i)) ∧
      (e.verified = now → masks b size i = a i)

theorem Entry.observe_tracks {e : Entry} {bank : Bank} {b : Bounds} {now size : Nat}
    (ok : e.tracks bank b now size) (s : Nat) (ids : List Nat) :
    e.tracks (observe bank b now s ids) b now size := by
  obtain ⟨le,a,answer,h⟩ := ok
  refine ⟨le,a,answer,?_⟩
  intro i hi
  obtain ⟨unchanged,current⟩ := h i hi
  refine ⟨?_,current⟩
  simp only [observe, Stamp.update]
  split <;> grind

-- Validation can read more cells than the replacement scan. Record the
-- prefix through the first change so even a miss updates the shared bank.
def Entry.validate (e : Entry) (bank : Bank) (b : Bounds) (now : Nat) (q : Group) :=
  if e.pending == q.pending && e.probe.fits q.free then
    let reads := e.probe.reads
    let n := reads.findIdx fun i =>
      decide (e.verified < ((bank q.size i).update now (some (masks b q.size i))).changed)
    (n == reads.length, reads.take (n+1))
  else (false, [])

theorem Entry.hit_ok {e : Entry} {bank : Bank} {q : Group} {b : Bounds} {now : Nat}
    (ok : e.tracks bank b now q.size) (hit : (e.validate bank b now q).1 = true) :
    fresh b q = e.probe.answer := by
  simp only [validate] at hit
  split at hit
  · rename_i shape
    simp only [Bool.and_eq_true, beq_iff_eq] at shape
    simp only [beq_iff_eq, List.findIdx_eq_length, decide_eq_false_iff_not] at hit
    obtain ⟨le,a,answer,h⟩ := ok
    rw [shape.1] at answer
    apply Probe.recover shape.2
    rw [← answer]
    apply congruent
    intro i hi
    specialize hit i hi
    specialize h i hi
    simp only [Stamp.update] at hit
    split at hit <;> grind
  · contradiction

private def collect (b : Bounds) (now : Nat) (q : Group) : Entry :=
  ⟨q.pending, Tally.probe 64 (masks b q.size) q, now⟩

private theorem collect_ok (b : Bounds) (now : Nat) (q : Group) (fit : q.size ≤ 64) :
    let r := (collect b now q).probe
    r.answer = fresh b q ∧ support (masks b q.size) r.reads q.pending = r.answer := by
  simp only [collect,Tally.probe_eq fit]
  obtain ⟨fits,ok⟩ := scan_ok (masks b q.size) q.pending [] q.free
  exact ⟨(Probe.recover fits ok).symm,ok⟩

structure Db where
  cells : Bank
  groups : Nat × Nat → Option Entry

def Db.valid (d : Db) (b : Bounds) (now : Nat) :=
  ∀ k e, d.groups k = some e → e.tracks d.cells b now k.2

theorem Db.next {d : Db} {b : Bounds} {now : Nat} (ok : d.valid b now) (b' : Bounds) :
    d.valid b' (now+1) := by
  intro k e hit
  obtain ⟨le,a,answer,h⟩ := ok k e hit
  exact ⟨by omega,a,answer,fun i hi => ⟨(h i hi).1, by omega⟩⟩

private def Db.refresh (d : Db) (b : Bounds) (now : Nat) (q : Group) (extra : List Nat) : Db × Support :=
  let e := collect b now q
  let cells := observe d.cells b now q.size (e.probe.reads ++ extra)
  let groups := fun k => if k = q.key then some e else d.groups k
  (⟨cells, groups⟩, e.probe.answer)

private theorem Db.refresh_ok {d : Db} {b : Bounds} {now : Nat} (ok : d.valid b now)
    (q : Group) (extra : List Nat) (fit : q.size ≤ 64) :
    let r := d.refresh b now q extra
    r.1.valid b now ∧ r.2 = fresh b q := by
  refine ⟨?_,(collect_ok b now q fit).1⟩
  intro k e hit
  simp only [refresh] at hit ⊢
  split at hit
  · rename_i key
    cases hit
    subst k
    refine ⟨Nat.le_refl _,masks b q.size,(collect_ok b now q fit).2,?_⟩
    intro i hi
    exact ⟨by simp [observe,Group.key,Stamp.update,hi],fun _ => rfl⟩
  · exact Entry.observe_tracks (ok k e hit) _ _

def Db.query (d : Db) (b : Bounds) (now : Nat) (q : Group) : Db × Support :=
  if q.size == 0 || q.size > 64 then (d, fresh b q) else
  match d.groups q.key with
  | none => d.refresh b now q []
  | some e =>
    let v := e.validate d.cells b now q
    if v.1 then
      ({ d with cells := observe d.cells b now q.size v.2 }, e.probe.answer)
    else d.refresh b now q v.2

theorem Db.query_ok {d : Db} {b : Bounds} {now : Nat} (ok : d.valid b now) (q : Group) :
    let r := d.query b now q
    r.1.valid b now ∧ r.2 = fresh b q := by
  simp only [query]
  split
  · exact ⟨ok,rfl⟩
  rename_i eligible
  have fit : q.size ≤ 64 := by simp at eligible; omega
  split
  · exact refresh_ok ok _ _ fit
  next e found =>
    split
    · rename_i hit
      exact ⟨fun k entry h => Entry.observe_tracks (ok k entry h) _ _,
        (Entry.hit_ok (ok q.key e found) hit).symm⟩
    · exact refresh_ok ok _ _ fit

-- The validation order is acyclic. Each group reads only cell stamps.
-- The outer fold inspects only results of validated or recomputed groups.
def Db.search (d : Db) (b : Bounds) (now : Nat) : List Group → Db × Support
  | [] => (d,.stable)
  | q :: qs =>
    let r := d.query b now q
    if r.2 == .stable then r.1.search b now qs else r

theorem Db.search_ok {d : Db} {b : Bounds} {now : Nat} (ok : d.valid b now) (qs : List Group) :
    let r := d.search b now qs
    r.1.valid b now ∧ r.2 = cold b qs := by
  induction qs generalizing d with
  | nil => exact ⟨ok,rfl⟩
  | cons q qs ih =>
    obtain ⟨valid,answer⟩ := query_ok ok q
    simp only [search,cold,← answer]
    split
    · exact ih valid
    · exact ⟨valid,rfl⟩

-- One revision per call to Constraints::support. The result stamp
-- describes what a consumer could safely retain. Rust stamps cells only.
structure Cache where
  db : Db
  now : Nat
  result : Stamp Support

def Cache.valid (c : Cache) :=
  c.result.changed ≤ c.now ∧ ∃ b, c.db.valid b c.now

def initial : Cache :=
  ⟨⟨fun _ _ => ⟨none,0⟩, fun _ => none⟩,0,⟨.stable,0⟩⟩

theorem initial_ok : initial.valid := by
  exact ⟨Nat.le_refl _,fun _ _ => true,fun _ _ h => by contradiction⟩

-- Rust evicts both maps at the start of a revision when its retention
-- limit is exceeded. Clearing them together is safe at any such boundary.
theorem Cache.evict {c : Cache} (ok : c.valid) :
    { c with db := initial.db }.valid := by
  exact ⟨ok.1,fun _ _ => true,fun _ _ h => by contradiction⟩

def Cache.step (c : Cache) (b : Bounds) (qs : List Group) : Cache :=
  let now := c.now + 1
  let r := c.db.search b now qs
  ⟨r.1,now,c.result.update now r.2⟩

theorem Cache.step_ok {c : Cache} (ok : c.valid) (b : Bounds) (qs : List Group) :
    let n := c.step b qs
    n.valid ∧ n.result.value = cold b qs ∧
      (n.result.changed = c.result.changed ↔ c.result.value = cold b qs) := by
  obtain ⟨clock,_,valid⟩ := ok
  obtain ⟨updated,answer⟩ := Db.search_ok (Db.next valid b) qs
  refine ⟨⟨?_,b,updated⟩,answer,?_⟩
  · simp only [step,Stamp.update]
    split <;> omega
  · simp only [step,Stamp.backdate _ _ _ (Nat.lt_succ_of_le clock),answer]

def Cache.run (c : Cache) : List (Bounds × List Group) → List Support
  | [] => []
  | (b,qs) :: rest =>
    let n := c.step b qs
    n.result.value :: n.run rest

theorem Cache.run_eq {c : Cache} (ok : c.valid) (edits : List (Bounds × List Group)) :
    c.run edits = edits.map fun (b,qs) => cold b qs := by
  induction edits generalizing c with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b,qs⟩ := e
    obtain ⟨valid,answer,_⟩ := step_ok ok b qs
    simp [run,answer,ih valid]

-- At the high bit a repeated cell can provide two occurrences. A
-- different cell supporting that bit alone still forces an assignment.
section
private def high : Group := ⟨9,64,[1,1,2],List.range' 1 61⟩
#guard Tally.probe 64 (fun _ => [62,63,64]) high == ⟨[1,1],.stable⟩
#guard Tally.probe 64 (fun i => if i == 2 then [62,63,64] else [62,63]) high ==
  ⟨[1,1,2],.forced 2 64⟩
end

-- Both groups share cell 1. Its loss of value 3 changes both read sets
-- while preserving the answer. A later edit forces different cells in
-- each group. Whichever appears second can be skipped, then revisited.
section
private def left : Group := ⟨7,3,[0,1,2],[]⟩
private def right : Group := ⟨8,3,[1,3,4],[]⟩
private def full : Bounds := fun _ _ => true
private def moved : Bounds := fun i v => v != 3 || i != 1
private def lost : Bounds := fun i v => v != 3 || i == 0 || i == 3
private def both := initial.step full [left,right]
private def refreshed := both.step moved [left,right]
private def forced := refreshed.step lost [left,right]

private def hit (c : Cache) (b : Bounds) (q : Group) :=
  (c.db.groups q.key).any fun e => (e.validate c.db.cells b (c.now+1) q).1

#guard hit both (fun _ v => v != 9) {left with free := [0,1,4]}
#guard !hit both full {left with goal := 9}
#guard !hit both full {left with size := 2}
#guard !hit both full {left with occupied := [1]}
#guard !hit both full {left with free := [1,0,2]}
#guard !hit both moved left
#guard refreshed.result.changed == both.result.changed
#guard hit refreshed moved left && hit refreshed moved right
#guard !hit refreshed moved {right with free := [1,3,2]}
#guard forced.result.value == .forced 0 3 && forced.result.changed == forced.now
#guard !hit forced lost {left with free := [0,1,2,4]}
#guard (forced.step lost [right,left]).result.value == .forced 3 3
end

#print axioms Domain.project_eq
#print axioms Domain.indexed_eq
#print axioms Domain.filter_batch
#print axioms Domain.backdate
#print axioms Tally.push_ok
#print axioms Tally.probe_eq
#print axioms stable_append
#print axioms scan_ok
#print axioms Entry.observe_tracks
#print axioms Entry.hit_ok
#print axioms Db.search_ok
#print axioms initial_ok
#print axioms Cache.evict
#print axioms Cache.step_ok
#print axioms Cache.run_eq
end No.DynamicReplay
