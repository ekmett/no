import StoredWatch

/- Retaining a prefix restricts the next root draw to its.permits part.
   Local rows inherit key order from the map. An unavailable prefix
   falls back to the original physical rows, including prior swaps. -/
namespace No.FrontierCut.Store
open List No.FrontierPick BitTape

def registered (s : Store) (a : LivePrefix.Address) :=
  ∃ k ∈ s.live.keys, bytes k = a

def permits (s : Store) (p : Key) := LivePrefix.Live s.registered (bytes p)

def descendants (s : Store) (p : Key) :=
  (s.live.keys.filter fun k => decide (bytes p ≤ bytes k)).takeWhile p.isPrefixOf

def ancestor (s : Store) (p : Key) := (s.previous p).any (·.isPrefixOf p)

-- Temporary levels start at the first occupied absolute depth. Their
-- sizes are the same after dropping the empty levels above the base.
def focus (s : Store) (p : Key) : Store :=
  if p = [] then s else
  let localKeys := s.descendants p
  if localKeys = [] then
    if s.ancestor p then empty.add p else s
  else localKeys.foldl add empty

variable {s : Store} {p k x : Key}

private theorem contiguous (p : Key) (ks : Leaves)
    (ordered : ks.Pairwise fun a b => bytes a ≤ bytes b) :
    (ks.filter fun k => decide (bytes p ≤ bytes k)).takeWhile p.isPrefixOf =
      ks.filter p.isPrefixOf := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨lower,tail⟩ := pairwise_cons.mp ordered
    rw [filter_cons,filter_cons]
    by_cases prior : bytes p ≤ bytes k
    · rw [if_pos (decide_eq_true prior)]
      by_cases seen : p.isPrefixOf k
      · rw [takeWhile_cons_of_pos seen,if_pos seen,ih tail]
      · rw [takeWhile_cons_of_neg seen,if_neg seen]
        symm
        apply filter_eq_nil_iff.mpr
        intro a mem hit
        apply seen
        have prefixA := (bytes_prefix p a).mpr (isPrefixOf_iff_prefix.mp hit)
        exact isPrefixOf_iff_prefix.mpr ((bytes_prefix p k).mp
          (LivePrefix.convex prefix_rfl prefixA prior (lower a mem)))
    · have miss : ¬ p.isPrefixOf k :=
        fun h => prior ((bytes_prefix p k).mpr (isPrefixOf_iff_prefix.mp h)).le
      simp [prior,miss,ih tail]

theorem range_exact (s : Store) (p : Key) :
    s.descendants p = s.live.keys.filter p.isPrefixOf :=
  contiguous _ _ (Std.TreeMap.ordered_keys.imp fun h => earlier h)

theorem child : k ∈ s.descendants p ↔ k ∈ s.live.keys ∧ p <+: k := by
  rw [range_exact,mem_filter,isPrefixOf_iff_prefix]

theorem covered (ok : s.Correct) (free : Free s.live.keys) :
    s.ancestor p = true ↔ ∃ k ∈ s.live.keys, k <+: p := by
  have keys : s.Holds s.live.keys := ⟨ok,.refl _⟩
  rw [ancestor,Option.any_eq_true]
  constructor
  · rintro ⟨k,hit,pre⟩
    exact ⟨k,(located keys hit).1,isPrefixOf_iff_prefix.mp pre⟩
  · rintro ⟨k,mem,pre⟩
    have base := (bytes_prefix k p).mpr pre
    obtain ⟨b,found,le⟩ := nearest keys mem base.le
    obtain ⟨here,above⟩ := located keys found
    have rev := predecessor free mem pre b here ((bytes_le ..).mp above)
    have eq := Std.le_antisymm le ((bytes_le ..).mpr rev)
    refine ⟨b,found,isPrefixOf_iff_prefix.mpr ((bytes_prefix ..).mp ?_)⟩
    rwa [←eq]

theorem live_iff : s.permits p ↔
    (∃ k ∈ s.live.keys, k <+: p) ∨ s.descendants p ≠ [] := by
  constructor
  · rintro ⟨a,⟨k,h,rfl⟩,pre|pre⟩
    · exact .inl ⟨k,h,(bytes_prefix ..).mp pre⟩
    · exact .inr (ne_nil_of_mem (child.mpr ⟨h,(bytes_prefix ..).mp pre⟩))
  · rintro (⟨k,h,pre⟩|nonempty)
    · exact ⟨_,⟨k,h,rfl⟩,.inl ((bytes_prefix ..).mpr pre)⟩
    · obtain ⟨k,mem⟩ := exists_mem_of_ne_nil _ nonempty
      obtain ⟨h,pre⟩ := child.mp mem
      exact ⟨_,⟨k,h,rfl⟩,.inr ((bytes_prefix ..).mpr pre)⟩

private theorem one (p : Key) : (empty.add p).Holds [p] :=
  Holds.add (s:=empty) (ks:=[]) ⟨initial,.refl []⟩ (by simp)

private theorem single {a : Store} (ok : a.Holds [p]) (t : Tape) :
    a.draw t = some (p,t) := by
  have fitted := ok.layout (by simp)
  obtain ⟨row,rest,eq,nz⟩ := fitted.begins
  have exactly := fitted.same
  cases row with
  | nil => contradiction
  | cons head tail =>
    rw [eq,flatten_cons,cons_append,perm_singleton] at exactly
    simp only [List.cons.injEq,append_eq_nil_iff] at exactly
    obtain ⟨rfl,rfl,gone⟩ := exactly
    have cap := seat_bound (rest.map List.length)
    rw [←length_flatten,gone] at cap
    have zero := Nat.eq_zero_of_le_zero cap
    have sizes : a.layout.sizes = 1 :: rest.map List.length := by rw [Layout.sizes,eq];rfl
    have hit : a.layout.key? 0 0 = some head := by rw [Layout.key?,eq];rfl
    simp [draw,sizes,only zero,lookup,hit]

theorem no_bits (p : Key) (t : Tape) (held : p ≠ [])
    (none : s.descendants p = []) (above : s.ancestor p) :
    (s.focus p).draw t = some (p,t) := by
  simpa [focus,held,none,above] using single (one p) t

theorem fallback (ok : s.Correct) (free : Free s.live.keys)
    (gone : ¬ s.permits p) : s.focus p = s := by
  rw [live_iff,←covered ok free] at gone
  simp at gone
  simp [focus,gone.1,gone.2]

-- The native local vector indexes from the retained prefix. The
-- absolute rows used here preserve each ordinal after that shift.
theorem relative_row (held : p ≠ []) (many : s.descendants p ≠ []) (d : Nat) :
    (read (s.focus p).levels (p.length+d)).toList =
      (s.descendants p).filter (fun k => decide (k.length-p.length = d)) := by
  rw [focus,if_neg held]
  simp only [if_neg many,appended]
  have none (i : Nat) : read empty.levels i = #[] := by simp [read,empty]
  rw [none,Array.toList_empty,List.nil_append]
  apply List.filter_congr
  intro k member
  have bound := (child.mp member).2.length_le
  rw [decide_eq_decide]
  omega

#print axioms relative_row

private theorem under (free : Free s.live.keys)
    (above : k ∈ s.live.keys) (pre : k <+: p) (ne : k ≠ p) :
    s.descendants p = [] := by
  apply eq_nil_iff_forall_not_mem.mpr
  intro a mem
  obtain ⟨here,sub⟩ := child.mp mem
  have eq := owner_unique free above here (pre.trans sub) prefix_rfl
  subst a
  exact ne (pre.eq_of_length_le sub.length_le)

theorem ancestor_draw (ok : s.Correct) (free : Free s.live.keys)
    (above : k ∈ s.live.keys) (pre : k <+: p) (ne : k ≠ p) (t : Tape) :
    (s.focus p).draw t = some (p,t) := by
  have held : p ≠ [] := fun h => ne (pre.eq_of_length_le (by simp [h]))
  exact no_bits _ _ held (under free above pre ne) ((covered ok free).mpr ⟨_,above,pre⟩)

private theorem prepared (s : Store) (p : Key) :
    ((s.descendants p).foldl Store.add empty).Holds (s.descendants p) := by
  have distinct : (s.descendants p ++ []).Nodup := by
    rw [append_nil,range_exact]
    exact Std.TreeMap.nodup_keys.filter _
  exact (Holds.inserted (s:=empty) (ks:=[]) ⟨initial,.refl []⟩ distinct).perm
    (by rw [append_nil])

theorem built (ok : s.Correct) (free : Free s.live.keys) (p : Key) :
    (s.focus p).Correct ∧ Free (s.focus p).live.keys ∧
      (s.live.keys ≠ [] → (s.focus p).live.keys ≠ []) := by
  rw [focus]
  split
  · exact ⟨ok,free,id⟩
  dsimp only
  split
  · split
    · have eq := perm_singleton.mp (one p).order
      rw [eq]
      exact ⟨(one p).correct,fun _ => by simp [visits]; split <;> omega,by simp⟩
    · exact ⟨ok,free,id⟩
  next nonempty =>
    have h := prepared s p
    refine ⟨h.correct,fun x => ?_,fun _ eq => nonempty ?_⟩
    · rw [visits,h.order.countP_eq,range_exact]
      exact Nat.le_trans (filter_sublist.countP_le) (free x)
    · have same := h.order
      rw [eq] at same
      exact same.symm.eq_nil

private theorem live_cell {ks : Leaves} :
    0 < visits x ks ↔ ∃ a ∈ ks, a <+: x := by
  simp only [visits,countP_pos_iff,isPrefixOf_iff_prefix]

-- A supported prefix cuts the entire live set down to that cylinder.
-- Stale prefixes leave the old physical order and all live cells intact.
theorem restriction (ok : s.Correct) (free : Free s.live.keys) (p x : Key) :
    0 < visits x (s.focus p).live.keys ↔
      0 < visits x s.live.keys ∧ (s.permits p → p <+: x) := by
  by_cases emptyBase : p = []
  · simp [focus,emptyBase]
  by_cases usable : s.permits p
  · rw [live_cell,live_cell]
    by_cases all : s.descendants p = []
    · obtain ⟨k,hit,pre⟩ := (live_iff.mp usable).resolve_right (fun ne => ne all)
      have yes := (covered ok free).mpr ⟨k,hit,pre⟩
      have state : s.focus p = empty.add p := by simp [focus,emptyBase,all,yes]
      rw [state,perm_singleton.mp (one p).order]
      simp only [mem_singleton,exists_eq_left,usable,true_implies]
      exact ⟨fun h => ⟨⟨k,hit,pre.trans h⟩,h⟩,And.right⟩
    · have state : s.focus p = (s.descendants p).foldl Store.add empty := by
        simp [focus,emptyBase,all]
      rw [state]
      simp only [(prepared s p).order.mem_iff,child,usable,true_implies]
      constructor
      · rintro ⟨k,⟨hit,pre⟩,sub⟩
        exact ⟨⟨k,hit,sub⟩,pre.trans sub⟩
      · rintro ⟨⟨k,hit,sub⟩,pre⟩
        refine ⟨k,⟨hit,?_⟩,sub⟩
        rcases prefix_or_prefix_of_prefix pre sub with good|rev
        · exact good
        · have eq : k = p := Classical.byContradiction fun ne => all (under free hit rev ne)
          exact eq ▸ prefix_rfl
  · rw [fallback ok free usable]
    simp [usable]

-- The geometric prefix choice uses exactly the same live keys as the
-- decoder. Any positive length that choice retains is supported.
theorem retained {path : Key} (free : Free s.live.keys)
    (n : LivePrefix.Neighbours s.registered (bytes path)) {i}
    (pos : 0 < i) (fits : i ≤ LivePrefix.choose n) :
    s.permits (path.take i) := by
  have unique : ∀ a b, s.registered a → s.registered b → a <+: b → a = b := by
    rintro a b ⟨u,left,rfl⟩ ⟨v,right,rfl⟩ pre
    have eq := owner_unique free left right ((bytes_prefix ..).mp pre) prefix_rfl
    rw [eq]
  obtain ⟨_,live⟩ := ((LivePrefix.choose_iff unique n _).mp fits).resolve_left (by omega)
  simpa [permits,bytes,List.map_take] using live

open DyadicExposure

-- A retry uses the restored persistent keys. At any common precision,
-- the result is the live part of the retained cylinder if present.
theorem resumed {w : Watch Store} {α} {xs : List (Observation α)}
    (h : w.Stored xs) (p x : Key) (ready : precision xs ≤ x.length) :
    x ∈ addresses (w.retry.active.focus p).live.keys x.length ↔
      ((xs.map (aligned x.length)).any (Exposure.owns (number x))) = false ∧
        (w.persistent.permits p → p <+: x) := by
  rw [members rfl]
  change 0 < visits x (w.persistent.focus p).live.keys ↔ _
  rw [restriction h.persistent h.valid.free.1]
  have same := FrontierPick.resumed h.valid ready (x:=x) rfl
  rw [members rfl] at same
  exact and_congr same Iff.rfl

-- The local request uses the same physical picker. A returned key
-- can extend the active leaf, which in turn can extend the persistent
-- leaf when another part of that cylinder is parked for the round.
theorem chosen {w : Watch Store} {α} {xs : List (Observation α)}
    (h : w.Stored xs) {u v} (draw : (w.active.focus p).draw u = some (k,v)) :
    (w.active.permits p → p <+: k) ∧ ∃ old ∈ w.persistent.live, old <+: k := by
  obtain ⟨⟨⟨d,i⟩,t⟩,_,rest⟩ := Option.bind_eq_some_iff.mp draw
  obtain ⟨leaf,slot,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [lookup] at slot
  have correct := (built h.active h.valid.free.2 p).1
  have back := correct.reverse slot
  have mem : k ∈ (w.active.focus p).live.keys := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?,back];rfl
  have here : 0 < visits k (w.active.focus p).live.keys := live_cell.mpr ⟨k,mem,prefix_rfl⟩
  obtain ⟨live,held⟩ := (restriction h.active h.valid.free.2 p k).mp here
  obtain ⟨a,atKey,pre⟩ := live_cell.mp (Nat.lt_of_lt_of_le live (h.valid.2 k))
  exact ⟨held,a,Std.TreeMap.mem_keys.mp atKey,pre⟩

-- With a fixed base and fresh uniform bits the successful strings
-- have one common factor per live cell. Reusing an old tape instead
-- preserves the deterministic choice law, with no randomness premise.
theorem conditional (ok : s.Correct) (free : Free s.live.keys) (busy : s.live.keys ≠ [])
    (p : Key) {D} (fit : ∀ k ∈ (s.focus p).live.keys, k.length ≤ D) (r) :
    let view := (s.focus p).layout
    let leaves := (s.focus p).live.keys
    let offers := leaves.flatMap (view.fresh D r)
    view.Valid leaves ∧ offers.Nodup ∧
      offers.length = factor view.sizes r * (addresses leaves D).length := by
  obtain ⟨correct,nd,someKey⟩ := built ok free p
  have valid := correct.levels (.refl _) (someKey busy)
  exact ⟨valid,total valid nd fit r⟩

-- Exactly matching a key, extending one and missing the frontier
-- exercise different paths through the retained-base policy.
#guard Id.run do
  let a := [false]
  let b := [true]
  let u := [false,true]
  let s := empty.add a
  let t := fromWords []
  let some (seen,left) := (s.focus a).draw t | return false
  let some (held,middle) := (s.focus u).draw t | return false
  let some (fallback,right) := (s.focus b).draw t | return false
  return seen == a && held == u && fallback == a &&
    stream left == [] && stream middle == [] && stream right == []

-- Restricting to a populated prefix uses map order. A stale prefix
-- retries on the original (here reversed) root order.
#guard Id.run do
  let a := [true,true]
  let b := [true,false]
  let s := (empty.add a).add b
  let t : Tape := ⟨#[false],0,0,0,[]⟩
  let some (ordered,left) := (s.focus [true]).draw t | return false
  let some (original,right) := (s.focus [false]).draw t | return false
  return ordered == b && original == a && left.used == 1 && right.used == 1

#print axioms retained
#print axioms resumed
#print axioms chosen
#print axioms conditional
#print axioms range_exact
#print axioms covered
#print axioms live_iff
#print axioms no_bits
#print axioms ancestor_draw
#print axioms fallback
#print axioms built
#print axioms restriction
end No.FrontierCut.Store
