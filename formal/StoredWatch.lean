import FrontierEdits
import PickLayout

/- Use the same ordered keys for frontier cuts and the same physical
   rows for picking. Their only interface is the inverse slot law. -/
namespace No.FrontierCut.Store
open No.FrontierPick

private def rows (s : Store) := s.levels.toList.map Array.toList

private def occupied (xs : List Leaves) : Layout :=
  ⟨(xs.takeWhile List.isEmpty).length,xs.dropWhile List.isEmpty⟩

def layout (s : Store) : Layout := occupied (rows s)

private theorem offsets (xs : List Leaves) :
    (occupied xs).levels.flatten = xs.flatten ∧
    ((occupied xs).levels = [] ∨
      ∃ row rest, (occupied xs).levels = row::rest ∧ row ≠ []) ∧
    ∀ d, (occupied xs).levels[d]? = xs[(occupied xs).first+d]? := by
  induction xs with
  | nil => simp [occupied]
  | cons row xs ih =>
    cases row with
    | nil =>
      obtain ⟨eq,shape,atRow⟩ := ih
      simp only [occupied,List.takeWhile_cons,List.dropWhile_cons,List.isEmpty_nil,
        ↓reduceIte,List.length_cons,List.flatten_cons,List.nil_append]
      refine ⟨eq,shape,?_⟩
      intro d
      rw [Nat.succ_add,List.getElem?_cons_succ]
      exact atRow d
    | cons => simp [occupied]

variable {s : Store} {ks : Leaves} {k : Key} {i d : Nat}

private theorem at_depth (ok : s.Correct) :
    ((rows s)[d]?.bind (·[i]?)) = some k ↔ k.length = d ∧ s.live[k]? = some i := by
  rw [←ok]
  cases seen : s.levels[d]? <;> simp [rows,read,seen]

private theorem listed (ok : s.Correct) :
    k ∈ (rows s).flatten ↔ k ∈ s.live := by
  rw [List.mem_flatten,Std.TreeMap.mem_iff_isSome_getElem?,Option.isSome_iff_exists]
  constructor
  · rintro ⟨row,h,mem⟩
    obtain ⟨d,hit⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨i,((at_depth ok).mp (Option.bind_eq_some_iff.mpr ⟨_,hit,idx⟩)).2⟩
  · rintro ⟨i,h⟩
    obtain ⟨row,hit,idx⟩ := Option.bind_eq_some_iff.mp
      ((at_depth ok (k:=k) (d:=k.length)).mpr ⟨rfl,h⟩)
    exact ⟨row,List.mem_iff_getElem?.mpr ⟨_,hit⟩,List.mem_iff_getElem?.mpr ⟨_,idx⟩⟩

private theorem flat_nodup (ok : s.Correct) : (rows s).flatten.Nodup := by
  have next {row : Leaves} {k : Key} {i d}
      (atRow : (rows s)[d]? = some row) (idx : row[i]? = some k) :
      k.length = d ∧ s.live[k]? = some i :=
    (at_depth ok).mp (Option.bind_eq_some_iff.mpr ⟨_,atRow,idx⟩)
  rw [List.Nodup,List.pairwise_flatten]
  constructor
  · intro row mem
    obtain ⟨d,h⟩ := List.mem_iff_getElem?.mp mem
    rw [List.pairwise_iff_getElem]
    intro i j lt gt ord eq
    have left := (next h (List.getElem?_eq_getElem lt)).2
    have right := (next h (List.getElem?_eq_getElem gt)).2
    rw [eq] at left
    exact Nat.ne_of_lt ord (Option.some.inj (left.symm.trans right))
  · rw [List.pairwise_iff_getElem]
    intro i j lt gt ord left mem right hit same
    obtain ⟨a,u⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨b,v⟩ := List.mem_iff_getElem?.mp hit
    have l := (next (List.getElem?_eq_getElem lt) u).1
    have r := (next (List.getElem?_eq_getElem gt) v).1
    rw [same] at l
    exact Nat.ne_of_lt ord (l.symm.trans r)

theorem Correct.levels (ok : s.Correct) (order : s.live.keys.Perm ks) (busy : ks ≠ []) :
    s.layout.Valid ks := by
  obtain ⟨eq,shape,offset⟩ := offsets (rows s)
  have same : s.layout.levels.flatten.Perm ks := by
    rw [layout,eq]
    exact (keys_perm (flat_nodup ok) Std.TreeMap.nodup_keys
      (fun _ => (listed ok).trans Std.TreeMap.mem_keys.symm)).trans order
  refine ⟨?_,same,?_⟩
  · exact shape.resolve_left fun empty => busy (by
      have size := same.length_eq
      rw [layout,empty] at size
      exact List.eq_nil_of_length_eq_zero size.symm)
  intro d row atRow k mem
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp mem
  rw [layout,offset] at atRow
  exact ((at_depth ok).mp (Option.bind_eq_some_iff.mpr ⟨_,atRow,idx⟩)).1

theorem Correct.reverse (ok : s.Correct) (hit : s.layout.key? d i = some k) :
    s.live[k]? = some i := by
  rw [Layout.key?,layout,(offsets _).2.2] at hit
  exact ((at_depth ok).mp hit).2

theorem lookup (s : Store) (d i) :
    (read s.levels (s.layout.first+d))[i]? = s.layout.key? d i := by
  rw [Layout.key?,layout,(offsets _).2.2]
  unfold rows
  rw [List.getElem?_map,Array.getElem?_toList]
  unfold read
  cases s.levels[(occupied (List.map Array.toList s.levels.toList)).first + d]? <;> simp

theorem Holds.layout (h : s.Holds ks) (busy : ks ≠ []) : s.layout.Valid ks :=
  h.correct.levels h.order busy

#print axioms Holds.layout
#print axioms lookup
#print axioms Correct.levels
#print axioms Correct.reverse
end No.FrontierCut.Store

/- The observer, picker, and range mutations share the same map
   and level arrays. Only the map keys carry the interval semantics.
   A retry restores the caller-visible slots as well. -/
namespace No.FrontierCut
open DyadicExposure BitTape List

def Store.draw (s : Store) (t : Tape) : Option (Key × Tape) := do
  let ((d,i),u) ← FrontierPick.pick s.layout.sizes t
  return (← (Store.read s.levels (s.layout.first + d))[i]?,u)

namespace Watch

def root : Watch Store := ⟨Store.root,Store.root⟩

def keys (s : Watch Store) : Watch Leaves := ⟨s.persistent.live.keys,s.active.live.keys⟩

structure Stored (s : Watch Store) {α : Type} (xs : List (Observation α)) : Prop where
  valid : s.keys.Valid xs
  active : s.active.Correct
  persistent : s.persistent.Correct

def suspend (s : Watch Store) (lo hi : Endpoint) : Option (Watch Store) := do
  return {s with active := ← s.active.remove lo hi}

def commit (s : Watch Store) {α : Type} (e : Observation α) : Option (Watch Store) := do
  let active ← s.active.remove e.low e.high
  let persistent ← s.persistent.remove e.low e.high
  return ⟨persistent,active⟩

variable {s : Watch Store} {α : Type} {xs : List (Observation α)}

theorem begin : root.Stored ([] : List (Observation α)) :=
  ⟨start.reorder Store.root_ok.order Store.root_ok.order,
    Store.root_ok.correct,Store.root_ok.correct⟩

theorem Stored.suspend (h : s.Stored xs) (lo hi : Endpoint) :
    ∃ t, s.suspend lo hi = some t ∧ t.Stored xs := by
  obtain ⟨next,done,ok⟩ := Store.Holds.remove ⟨h.active,.refl _⟩ h.valid.free.2 lo hi
  refine ⟨{s with active := next},by simp [Watch.suspend,done],?_,ok.correct,h.persistent⟩
  exact (h.valid.park lo hi).reorder (.refl _) ok.order

theorem Stored.retry (h : s.Stored xs) : s.retry.Stored xs :=
  ⟨h.valid.retry,h.persistent,h.persistent⟩

theorem Stored.commit (h : s.Stored xs) (e : Observation α) :
    ∃ t, s.commit e = some t ∧ t.Stored (xs ++ [e]) := by
  obtain ⟨a,first,act⟩ := Store.Holds.remove ⟨h.active,.refl _⟩ h.valid.free.2 e.low e.high
  obtain ⟨p,second,all⟩ := Store.Holds.remove ⟨h.persistent,.refl _⟩ h.valid.free.1 e.low e.high
  exact ⟨⟨p,a⟩,by simp [Watch.commit,first,second],
    (h.valid.finish e).reorder all.order act.order,act.correct,all.correct⟩

theorem Stored.layout (h : s.Stored xs) (busy : s.active.live.isEmpty = false) :
    s.active.layout.Valid s.keys.active := by
  apply Store.Holds.layout ⟨h.active,.refl _⟩
  intro nil
  rw [←Std.TreeMap.isEmpty_keys] at busy
  rw [show s.active.live.keys = [] from nil] at busy
  contradiction

-- A successful pick from a nonempty active frontier cannot fault
-- on its row lookup, or recover a different slot after a swap.
theorem Stored.available (h : s.Stored xs) (busy : s.active.live.isEmpty = false)
    {t u : Tape} {i d : Nat} (valid : t.Valid)
    (chosen : FrontierPick.pick s.active.layout.sizes t = some ((d,i),u)) :
    ∃ k, s.active.draw t = some (k,u) ∧ s.active.live[k]? = some i ∧
      k.length = s.active.layout.first+d ∧ s.active.layout.slot k = i := by
  have live := h.layout busy
  have legal := ((FrontierPick.pick_iff valid).mp ⟨_,chosen,rfl⟩).1
  obtain ⟨k,found⟩ := FrontierPick.Layout.eligible.mp legal
  have here := live.located.mpr ⟨_,_,found⟩
  have same := (live.unique h.valid.free.2 (live.index here) found).2
  exact ⟨k,by simp [Store.draw,chosen,Store.lookup,found],h.active.reverse found,
    live.length found,same⟩

-- During a watchdog round a chosen leaf may be a strict descendant
-- of a persistent key. The selected slot belongs to its active row.
theorem Stored.chosen (h : s.Stored xs) {a b k} (draw : s.active.draw a = some (k,b)) :
    (∃ d i, FrontierPick.pick s.active.layout.sizes a = some ((d,i),b) ∧
      s.active.layout.key? d i = some k ∧ s.active.live[k]? = some i) ∧
    ∃ p ∈ s.persistent.live, p <+: k := by
  obtain ⟨⟨⟨d,i⟩,t⟩,pick,rest⟩ := Option.bind_eq_some_iff.mp draw
  obtain ⟨leaf,atRow,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [Store.lookup] at atRow
  have back := h.active.reverse atRow
  refine ⟨⟨d,i,pick,atRow,back⟩,?_⟩
  have present : k ∈ s.active.live.keys := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?,back]
    rfl
  have hit : 0 < visits k s.keys.active :=
    countP_pos_iff.mpr ⟨k,present,isPrefixOf_iff_prefix.mpr prefix_rfl⟩
  obtain ⟨p,mem,pre⟩ := countP_pos_iff.mp (Nat.lt_of_lt_of_le hit (h.valid.2 k))
  exact ⟨p,Std.TreeMap.mem_keys.mp mem,isPrefixOf_iff_prefix.mp pre⟩

open PathMass

theorem Stored.coverage {cs : List (Callback α)} (h : s.Stored (frames cs))
    (live : ∀ c ∈ cs, c.ok) :
    (s.persistent.live.isEmpty && (collect (fun _ => true) cs).any isOne) = true ↔
      Exposure.closed (precision (frames cs)) (normalize (frames cs)) = true := by
  rw [←Std.TreeMap.isEmpty_keys]
  exact release_iff h.valid live

-- Parking the first three quarters vacates slot 0 at depth two.
-- Its surviving sibling moves from slot 1 to slot 0. A watchdog
-- restart must recover the original unsplit root.
#guard Id.run do
  let p := [true,true]
  let some parked := root.suspend (some []) (some p) | return false
  let some (only,_) := parked.active.draw (fromWords []) | return false
  let some (again,_) := parked.retry.active.draw (fromWords []) | return false
  let some done := parked.suspend (some p) none | return false
  return parked.active.live[p]? == some 0 && parked.active.levels.size == 3 &&
    only == p && again == [] && done.active.levels.isEmpty && !done.persistent.live.isEmpty

#print axioms begin
#print axioms Stored.suspend
#print axioms Stored.retry
#print axioms Stored.commit
#print axioms Stored.layout
#print axioms Stored.available
#print axioms Stored.chosen
#print axioms Stored.coverage
end Watch
end No.FrontierCut
