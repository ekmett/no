import FrontierSlots

/- Apply a cut in map order. First remove the ancestor, then insert
   its siblings in descent order and finally the endpoint. Remove
   covered keys in the order of their original range snapshot. -/
namespace No.FrontierCut.Store
open List DyadicExposure

structure Holds (s : Store) (ks : Leaves) : Prop where
  correct : s.Correct
  order : s.live.keys.Perm ks

variable {s : Store} {ks xs ys : Leaves} {k p : Key}

theorem Holds.mem (h : s.Holds ks) : k ∈ s.live ↔ k ∈ ks :=
  Std.TreeMap.mem_keys.symm.trans h.order.mem_iff

theorem Holds.perm (h : s.Holds ks) (move : ks.Perm xs) : s.Holds xs :=
  ⟨h.correct,h.order.trans move⟩

theorem keys_perm {xs ys : Leaves} (left : xs.Nodup) (right : ys.Nodup)
    (same : ∀ k, k ∈ xs ↔ k ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro k
  simp only [left.count,right.count,same]

theorem Holds.add (h : s.Holds ks) (absent : k ∉ ks) : (s.add k).Holds (k::ks) := by
  refine ⟨h.correct.add (mt h.mem.mp absent),keys_perm Std.TreeMap.nodup_keys
    (nodup_cons.mpr ⟨absent,h.order.nodup Std.TreeMap.nodup_keys⟩) ?_⟩
  intro x
  simp only [Store.add,Std.TreeMap.mem_keys,Std.TreeMap.mem_insert,Std.compare_eq_iff_eq,
    h.mem,mem_cons,eq_comm (a:=x) (b:=k)]

theorem Holds.drop (h : s.Holds (k::ks)) :
    ∃ t, s.drop k = some t ∧ t.Holds ks := by
  obtain ⟨t,done,ok,keys⟩ := h.correct.drop (h.mem.mpr (mem_cons_self ..))
  obtain ⟨absent,nd⟩ := nodup_cons.mp (h.order.nodup Std.TreeMap.nodup_keys)
  refine ⟨t,done,ok,keys_perm Std.TreeMap.nodup_keys nd ?_⟩
  intro x
  rw [Std.TreeMap.mem_keys,keys,h.mem,mem_cons]
  grind

theorem Holds.inserted (h : s.Holds ks) (distinct : (xs ++ ks).Nodup) :
    (xs.foldl Store.add s).Holds (xs ++ ks) := by
  induction xs generalizing s ks with
  | nil => exact h
  | cons a xs ih =>
    rw [cons_append,nodup_cons] at distinct
    have next := h.add (k:=a) (fun here => distinct.1 (mem_append_right _ here))
    exact (ih next (perm_middle.symm.nodup (nodup_cons.mpr distinct))).perm perm_middle

theorem Holds.erased (h : s.Holds (xs ++ ys)) :
    ∃ t, xs.foldlM Store.drop s = some t ∧ t.Holds ys := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons a xs ih =>
    obtain ⟨u,drop,ok⟩ := Holds.drop (k:=a) (ks:=xs++ys) h
    obtain ⟨t,done,post⟩ := ih ok
    exact ⟨t,by simp [drop,done],post⟩

def root : Store := empty.add []

theorem root_ok : root.Holds [[]] :=
  Holds.add (s:=empty) (ks:=[]) ⟨initial,List.Perm.refl []⟩ (by simp)

-- The ordered lookup reads the last key at or below a boundary.
private def previous (s : Store) (p : Key) :=
  (s.live.keys.filter fun a => decide (bytes a ≤ bytes p)).getLast?

private theorem earlier {a b : Key} (order : compare a b = .lt) : bytes a ≤ bytes b := by
  apply Std.le_of_lt
  rw [bytes_lt]
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at order
    | cons b bs =>
      rw [List.compare_cons_cons] at order
      rw [List.cons_lt_cons_iff]
      cases a <;> cases b
      · exact .inr ⟨rfl,ih order⟩
      · exact .inl (by decide)
      · contradiction
      · exact .inr ⟨rfl,ih order⟩

private theorem located (h : s.Holds ks) (got : s.previous p = some k) :
    k ∈ ks ∧ bytes k ≤ bytes p := by
  obtain ⟨prior,eq⟩ := getLast?_eq_some_iff.mp got
  obtain ⟨here,le⟩ := mem_filter.mp (show k ∈ _ by rw [eq];simp)
  exact ⟨h.order.mem_iff.mp here,of_decide_eq_true le⟩

private theorem nearest (h : s.Holds ks) (here : k ∈ ks) (le : bytes k ≤ bytes p) :
    ∃ b, s.previous p = some b ∧ bytes k ≤ bytes b := by
  let test := fun a => decide (bytes a ≤ bytes p)
  have inRange : k ∈ s.live.keys.filter test :=
    mem_filter.mpr ⟨h.order.mem_iff.mpr here,decide_eq_true le⟩
  cases got : s.previous p with
  | none =>
    rw [getLast?_eq_none_iff.mp got] at inRange
    contradiction
  | some b =>
    obtain ⟨prior,eq⟩ := getLast?_eq_some_iff.mp got
    have sorted := (Std.TreeMap.ordered_keys (t:=s.live)).filter test
    rw [show s.live.keys.filter test = prior ++ [b] from eq] at inRange sorted
    refine ⟨b,rfl,?_⟩
    rcases mem_append.mp inRange with earlierKey | last
    · exact earlier ((pairwise_append.mp sorted).2.2 _ earlierKey _ (by simp))
    · rw [mem_singleton.mp last]; exact Std.le_refl _

def split (s : Store) (e : Endpoint) : Option Store := do
  let some p := e | return s
  let some k := s.previous p | return s
  if k <+: p ∧ k ≠ p then
    let t ← s.drop k
    return (splitLeaf p k).foldl Store.add t
  else return s

private theorem ahead (miss : k ∉ xs) (p) :
    cutAt p (some k) (k::xs) = splitLeaf p k ++ xs := by
  have same : xs.map (fun a => if some k = some a then splitLeaf p a else [a]) =
      xs.map (fun a => [a]) := by
    apply List.map_congr_left
    intro a mem
    simp [show k ≠ a from fun h => miss (h ▸ mem)]
  rw [cutAt,flatMap_cons,if_pos rfl,flatMap_def,same,←flatMap_def]
  simp

theorem Holds.split (h : s.Holds ks) (free : Free ks) (e : Endpoint) :
    ∃ t, s.split e = some t ∧ t.Holds (cut e ks) := by
  cases e with
  | none => exact ⟨s,rfl,h⟩
  | some p =>
    have view := cutAt_eq (last:=s.previous p) (p:=p) free
      (fun _ found => located h found) (fun _ seen le => nearest h seen le)
    cases got : s.previous p with
    | none =>
      rw [got] at view
      have unchanged : ks = cut (some p) ks := by simpa [cutAt] using view
      exact ⟨s,by simp [Store.split,got],unchanged ▸ h⟩
    | some k =>
      rw [got] at view
      have here := (located h got).1
      have moved := perm_cons_erase here
      have absent := (nodup_cons.mp (moved.nodup free.nodup)).1
      have order : (cut (some p) ks).Perm (splitLeaf p k ++ ks.erase k) := by
        rw [←view,←ahead absent]
        exact moved.flatMap_right _
      by_cases proper : k <+: p ∧ k ≠ p
      · obtain ⟨u,done,ok⟩ := (h.perm moved).drop
        exact ⟨_,by simp [Store.split,got,proper,done],
          (ok.inserted (order.nodup (free.cut _).nodup)).perm order.symm⟩
      · rw [split_same (by grind : ¬ k <+: p ∨ k = p),singleton_append] at order
        exact ⟨s,by simp [Store.split,got,proper],h.perm (moved.trans order.symm)⟩

def remove (s : Store) (lo hi : Endpoint) : Option Store := do
  let left ← s.split lo
  let both ← left.split hi
  (both.live.keys.filter (inside lo hi)).foldlM Store.drop both

theorem Holds.remove (h : s.Holds ks) (free : Free ks) (lo hi : Endpoint) :
    ∃ t, s.remove lo hi = some t ∧ t.Holds (FrontierCut.remove lo hi ks) := by
  obtain ⟨u,first,mid⟩ := h.split free lo
  obtain ⟨v,second,after⟩ := mid.split (free.cut lo) hi
  have order := filter_append_perm (inside lo hi) v.live.keys
  obtain ⟨t,done,ok⟩ := (Holds.erased ⟨after.correct,order.symm⟩)
  exact ⟨t,by simp [Store.remove,first,second,done],ok.perm (after.order.filter _)⟩

#print axioms root_ok
#print axioms keys_perm
#print axioms Holds.add
#print axioms Holds.drop
#print axioms Holds.inserted
#print axioms Holds.erased
#print axioms Holds.split
#print axioms Holds.remove
end No.FrontierCut.Store
