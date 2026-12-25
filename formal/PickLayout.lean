import FrontierRelease
import PickTickets

/- A level table may swap slots when a leaf is removed. Its row order
   can affect a deterministic trace. Under fresh uniform input a live
   leaf gets one ticket per completion at a common depth, multiplied
   by the same packet factor as every other live leaf. -/
namespace No.FrontierPick
open BitTape FrontierCut DyadicExposure

-- Keep the offset of the first nonempty level. Only rows at and below
-- that level participate in the proposal.
structure Layout where
  first : Nat
  levels : List Leaves

def Layout.sizes (l : Layout) := l.levels.map List.length

def Layout.key? (l : Layout) (d i : Nat) := l.levels[d]?.bind (·[i]?)

structure Layout.Valid (l : Layout) (ks : Leaves) : Prop where
  begins : ∃ row rest, l.levels = row::rest ∧ row ≠ []
  same : l.levels.flatten.Perm ks
  depth : ∀ d row, l.levels[d]? = some row → ∀ k ∈ row, k.length = l.first+d

variable {ks : Leaves} {k x : Key} {d i D : Nat} {l : Layout}

theorem Layout.Valid.bounded (ok : l.Valid ks) :
    0 < seats l.sizes ∧ seats l.sizes ≤ ks.length := by
  obtain ⟨row,rest,shape,occupied⟩ := ok.begins
  have pos := List.length_pos_iff.mpr occupied
  refine ⟨?_,Nat.le_trans (seat_bound l.sizes) ?_⟩
  · rw [Layout.sizes,shape,List.map_cons,seats]
    omega
  · rw [←ok.same.length_eq,List.length_flatten,Layout.sizes]
    exact Nat.le_refl _

theorem Layout.Valid.located (ok : l.Valid ks) :
    k ∈ ks ↔ ∃ d i, l.key? d i = some k := by
  rw [←ok.same.mem_iff,List.mem_flatten]
  constructor
  · rintro ⟨row,mem,here⟩
    obtain ⟨d,pos⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp here
    exact ⟨d,i,by simp [Layout.key?,pos,idx]⟩
  · rintro ⟨d,i,atSlot⟩
    obtain ⟨row,h,idx⟩ := Option.bind_eq_some_iff.mp atSlot
    exact ⟨row,List.mem_iff_getElem?.mpr ⟨_,h⟩,List.mem_iff_getElem?.mpr ⟨_,idx⟩⟩

theorem Layout.eligible : legal l.sizes d i ↔ ∃ k, l.key? d i = some k := by
  cases pos : l.levels[d]? with
  | none => simp [Layout.sizes,legal,Layout.key?,pos]
  | some row =>
    simp only [Layout.sizes,legal,Layout.key?,List.getElem?_map,pos,Option.map_some,
      Option.getD_some,Option.bind_some]
    exact ⟨fun h => ⟨_,List.getElem?_eq_getElem h⟩,fun ⟨_,h⟩ => (List.getElem?_eq_some_iff.mp h).choose⟩

theorem Layout.Valid.length (ok : l.Valid ks) (atSlot : l.key? d i = some k) :
    k.length = l.first+d := by
  obtain ⟨row,h,idx⟩ := Option.bind_eq_some_iff.mp atSlot
  exact ok.depth d row h k (List.mem_iff_getElem?.mpr ⟨_,idx⟩)

private theorem nodup (free : Free ks) : ks.Nodup := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have head : visits k ks = 0 := by
      simpa [visits] using free k
    have tail : Free ks := by
      intro x
      have bound := free x
      rw [visits,List.countP_cons] at bound
      rw [visits]
      omega
    exact List.nodup_cons.mpr
      ⟨fun h => List.countP_eq_zero.mp head k h (List.isPrefixOf_iff_prefix.mpr List.prefix_rfl),
        ih tail⟩

theorem Layout.Valid.unique {e j} (ok : l.Valid ks) (free : Free ks)
    (left : l.key? d i = some k) (right : l.key? e j = some k) :
    d = e ∧ i = j := by
  have de := Nat.add_left_cancel ((ok.length left).symm.trans (ok.length right))
  subst e
  obtain ⟨row,h,li⟩ := Option.bind_eq_some_iff.mp left
  rw [Layout.key?,h,Option.bind_some] at right
  have rows := ok.same.symm.nodup (nodup free)
  rw [List.Nodup,List.pairwise_flatten] at rows
  have distinct := rows.1 row (List.mem_iff_getElem?.mpr ⟨_,h⟩)
  exact ⟨rfl,List.getElem?_inj (List.getElem?_eq_some_iff.mp li).choose
    distinct (li.trans right.symm)⟩

def addresses (ks : Leaves) (D : Nat) :=
  ks.flatMap fun k => completions k (D-k.length)

theorem unique_addresses (free : Free ks) (D : Nat) :
    (addresses ks D).Nodup := by
  rw [addresses,List.Nodup,List.pairwise_flatMap]
  refine ⟨fun _ _ => (completion_count ..).1,?_⟩
  apply (nodup free).imp_of_mem
  intro a b ha hb ne u hu v hv same
  obtain ⟨left,_,rfl⟩ := completes.mp hu
  obtain ⟨right,_,rfl⟩ := completes.mp hv
  have l := List.prefix_append a left
  have r := List.prefix_append b right
  rw [←same] at r
  exact ne (owner_unique free ha hb l r)

private theorem members (size : x.length = D) :
    x ∈ addresses ks D ↔ 0 < visits x ks := by
  rw [addresses,List.mem_flatMap,visits,List.countP_pos_iff]
  constructor
  · rintro ⟨k,mem,hit⟩
    obtain ⟨bits,_,rfl⟩ := completes.mp hit
    exact ⟨k,mem,List.isPrefixOf_iff_prefix.mpr (List.prefix_append ..)⟩
  · rintro ⟨k,mem,pref⟩
    obtain ⟨bits,rfl⟩ := List.isPrefixOf_iff_prefix.mp pref
    rw [List.length_append] at size
    exact ⟨k,mem,completes.mpr ⟨bits,by omega,rfl⟩⟩

variable {α : Type} {xs : List (Observation α)} {s : Watch}

theorem resumed (watch : s.Valid xs) (ready : precision xs ≤ D)
    (size : x.length = D) :
    x ∈ addresses s.retry.active D ↔
      ((xs.map (aligned D)).any (Exposure.owns (number x))) = false := by
  rw [members size]
  change 0 < visits x s.persistent ↔ _
  rw [watch.1,live_at (by omega)]
  rw [size]
  split <;> simp_all

-- A physical address is distinct from an answer slot. Each level's
-- fresh completions scale with its cylinder width even after swaps.
theorem weighted (ok : l.Valid ks) (atSlot : l.key? d i = some k)
    (deep : k.length ≤ D) (r : Nat) :
    let offered := tickets l.sizes (D-l.first) r d i
    offered.Nodup ∧ offered.length =
      factor l.sizes r * (completions k (D-k.length)).length ∧
      ∀ raw ∈ offered, raw.length = (r+1)*width (seats l.sizes) + (D-l.first) := by
  have legal := Layout.eligible.mpr ⟨k,atSlot⟩
  obtain ⟨unique,cnt⟩ := number_tickets legal (D-l.first) r
  have length := ok.length atSlot
  refine ⟨unique,?_,fun _ h => (ticket legal (by omega : d ≤ D-l.first) .nil h).1⟩
  rw [cnt,(completion_count ..).2,length,Nat.sub_sub]

-- A mathematical inverse to the row table. The native map stores
-- this ordinal explicitly and updates it after swap removal.
def Layout.slot (l : Layout) (k : Key) :=
  (l.levels[k.length-l.first]?.getD []).idxOf k

theorem Layout.Valid.index (ok : l.Valid ks) (here : k ∈ ks) :
    l.key? (k.length-l.first) (l.slot k) = some k := by
  obtain ⟨d,i,hit⟩ := ok.located.mp here
  have height := ok.length hit
  obtain ⟨row,present,idx⟩ := Option.bind_eq_some_iff.mp hit
  have mem := List.mem_iff_getElem?.mpr ⟨_,idx⟩
  have fit := List.idxOf_lt_length_of_mem mem
  have found := List.findIdx_getElem (xs:=row) (p:=fun a => a == k) (w:=fit)
  simp only [Layout.key?,Layout.slot,height,Nat.add_sub_cancel_left,present,
    Option.getD_some,Option.bind_some,List.getElem?_eq_getElem fit]
  exact congrArg some (beq_iff_eq.mp found)

def Layout.fresh (l : Layout) (D r : Nat) (k : Key) :=
  tickets l.sizes (D-l.first) r (k.length-l.first) (l.slot k)

theorem Layout.Valid.selected (ok : l.Valid ks) (here : k ∈ ks) (deep : k.length ≤ D)
    {r raw before} (noise : Noise l.sizes before) (mem : raw ∈ l.fresh D r k)
    {s : Tape} {tail} (valid : s.Valid) (data : stream s = before ++ raw ++ tail) :
    ∃ d i t, pick l.sizes s = some ((d,i),t) ∧ l.key? d i = some k ∧
      stream t = raw.drop ((r+1)*width (seats l.sizes) + d) ++ tail := by
  have h := ok.index here
  obtain ⟨t,hit,left⟩ := (ticket (Layout.eligible.mpr ⟨_,h⟩)
    (by omega : k.length-l.first ≤ D-l.first) noise mem).2 s valid tail data
  exact ⟨_,_,t,hit,h,left⟩

-- Every observed success recovers a ticket for the very same key.
-- Extend a short suffix only for counting. The reader already stopped.
theorem Layout.Valid.recovered (ok : l.Valid ks) (free : Free ks)
    (atSlot : l.key? d i = some k) {s t : Tape} (valid : s.Valid)
    (hit : pick l.sizes s = some ((d,i),t)) {extra : Bits}
    (long : D-k.length ≤ (stream t ++ extra).length) :
    ∃ history r raw, Noise l.sizes history ∧ raw ∈ l.fresh D r k ∧
      stream s ++ extra = history ++ raw ++ (stream t ++ extra).drop (D-k.length) := by
  have here := ok.located.mpr ⟨_,_,atSlot⟩
  obtain ⟨row,slot⟩ := ok.unique free (ok.index here) atSlot
  have width : D-l.first-d = D-k.length := by rw [Nat.sub_sub,ok.length atSlot]
  obtain ⟨_,hist,r,raw,noise,mem,data⟩ := accounted valid hit (D-l.first)
    (extra:=extra) (by rw [width];exact long)
  rw [width] at data
  exact ⟨hist,r,raw,noise,by rwa [Layout.fresh,row,slot],data⟩

-- At this same depth and after the same retry history, all live
-- leaves together receive the same factor times the live cell count.
theorem total (ok : l.Valid ks) (free : Free ks) (deep : ∀ k ∈ ks, k.length ≤ D) (r) :
    let offered := ks.flatMap (l.fresh D r)
    offered.Nodup ∧ offered.length = factor l.sizes r * (addresses ks D).length := by
  have weight (a) (h : a ∈ ks) := weighted ok (ok.index h) (deep a h) r
  refine ⟨?_,?_⟩
  · rw [List.Nodup,List.pairwise_flatMap]
    refine ⟨fun a h => (weight a h).1,?_⟩
    apply (nodup free).imp_of_mem
    intro a b ha hb ne u left v right same
    subst v
    have atA := ok.index ha
    have atB := ok.index hb
    have la := deep a ha
    have lb := deep b hb
    obtain ⟨row,col⟩ := exclusive (Layout.eligible.mpr ⟨_,atA⟩) (Layout.eligible.mpr ⟨_,atB⟩)
      (by omega : a.length-l.first ≤ D-l.first) (by omega) left right
    rw [row,col] at atA
    exact ne (Option.some.inj (atA.symm.trans atB))
  · rw [List.length_flatMap,addresses,List.length_flatMap]
    suffices ∀ as : Leaves, as ⊆ ks →
        (as.map (fun k => (l.fresh D r k).length)).sum =
          factor l.sizes r * (as.map (fun k => (completions k (D-k.length)).length)).sum from
      this ks (by exact fun _ h => h)
    intro as sub
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact congr (congrArg Nat.add (weight a (sub (by simp))).2.1)
        (ih fun _ h => sub (List.mem_cons_of_mem _ h))

-- One empty level separates the short key from three deeper keys.
-- Ticket 111 lands in the unpaired half. The next 0 starts at the
-- first occupied row, leaving the final two bits unread.
#guard Id.run do
  let ns := [1,0,3]
  let s : Tape := ⟨#[true,true,true,false,true,true],0,0,0,[]⟩
  let some ((d,i),t) := pick ns s | return false
  return d == 0 && i == 0 && stream t == [true,true] &&
    (tickets ns 2 0 0 0).length == 4 && (tickets ns 2 0 2 2).length == 1

#print axioms Layout.Valid.bounded
#print axioms Layout.Valid.recovered
#print axioms Layout.Valid.located
#print axioms Layout.eligible
#print axioms Layout.Valid.unique
#print axioms Layout.Valid.index
#print axioms Layout.Valid.selected
#print axioms unique_addresses
#print axioms resumed
#print axioms weighted
#print axioms total
end No.FrontierPick
