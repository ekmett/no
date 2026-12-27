import ChoiceRanks
import LFExactReplay

/- Follow the producer's rank table, writes to the flat incidence array
   and extraction of the original rows. Column counts apply to the
   selected ordinals even when two reads land in the same cell. -/
namespace No.ChoiceRelation.Cover
set_option autoImplicit false
open ChoiceTape (Within)
open LFRelative
open Std (TreeMap)
variable {ns js : List Nat} {ts : List Observation} {a : Reads} {k base i j n : Nat}

-- The two for-loops in emit reduce to ordinary left folds. This
-- step uses the executable loop bodies, including the default rank.
private theorem branch {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then pure (.yield x) else pure (.yield y) : Id (ForInStep α)) =
    pure (.yield (if p then x else y)) := by split <;> rfl

private def bitStep (rank start pos : Nat) (flip : Bool) (a : Reads) (bit : Nat) :=
  if contributes rank bit flip then a.modify pos ((start+bit)::·) else a

private def put (m : TreeMap Nat Nat) (c w : Nat) (b : Bool)
    (state : MProd Reads Nat) (label : Nat) : MProd Reads Nat :=
  ⟨(List.range' 0 w).foldl (bitStep (m.getD label 0) c state.snd b) state.fst, state.snd+1⟩

private theorem emit_eq (m : TreeMap Nat Nat) (offsets : Array Nat)
    (c w : Nat) (e : Endpoint) (b : Bool) (a : Reads) :
    emit m offsets c w e b a =
      (e.labels.foldl (put m c w b) ⟨a,offsets[e.row]?.getD 0⟩).fst := by
  simp [emit,Std.Range.forIn_eq_forIn_range',branch]
  rfl

-- Count incidences over any collection of flat addresses. Applying
-- this at a singleton will also bound the unselected alternatives.
private def total (xs : List Nat) (a : Reads) (k : Nat) :=
  ((xs.map fun i => a[i]?.getD []).flatten).count k

private theorem modify (xs : List Nat) (pos : Nat) (valid : pos < a.size) (col k : Nat) :
    total xs (a.modify pos (col::·)) k =
      total xs a k + if col = k then xs.count pos else 0 := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    unfold total at *
    simp only [List.map_cons,List.flatten_cons,List.count_append,List.count_cons,beq_iff_eq,ih]
    rw [Array.getElem?_modify]
    by_cases eq : pos = i
    · subst i
      simp [Array.getElem?_eq_getElem valid,List.count_cons,beq_iff_eq]
      split <;> omega
    simp [eq,Ne.symm eq]
    split <;> omega

private def addresses : Nat → List Nat → List Nat → List Nat
  | base,n::ns,j::js => (base+j) :: addresses (base+n) ns js
  | _,_,_ => []

private theorem above (base : Nat) (ns js : List Nat) {x : Nat}
    (h : x ∈ addresses base ns js) : base ≤ x := by
  induction ns generalizing base js with
  | nil => contradiction
  | cons n ns ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      rw [addresses] at h
      rcases List.mem_cons.mp h with rfl|mem
      · omega
      · exact Nat.le_trans (Nat.le_add_right ..) (ih _ _ mem)

-- Each original position is selected once or never, independently
-- of its label, its reads and all prior observations.
private theorem position (chosen : Within ns js) (base : Nat)
    (fit : ns[i]? = some n) :
    ∃ off j, (starts base ns)[i]? = some off ∧ js[i]? = some j ∧ j < n ∧
      base ≤ off ∧ off+n ≤ base+ns.sum ∧
      ∀ k < n, (addresses base ns js).count (off+k) = if k = j then 1 else 0 := by
  induction chosen generalizing base i with
  | nil => contradiction
  | @cons x w ns js small _ ih =>
    cases i with
    | zero =>
      cases fit
      refine ⟨base,x,rfl,rfl,small,Nat.le_refl _,by simp,?_⟩
      intro k lt
      have miss : base+k ∉ addresses (base+n) ns js :=
        fun h => by have := above _ _ _ h; omega
      rw [addresses,List.count_cons,List.count_eq_zero.mpr miss]
      simp only [beq_iff_eq,Nat.add_left_cancel_iff, Nat.zero_add,eq_comm (a:=x)]
    | succ i =>
      obtain ⟨off,j,loc,hit,lt,low,high,rest⟩ := ih (base+w) fit
      refine ⟨off,j,loc,hit,lt,by omega,by rw [List.sum_cons]; omega,?_⟩
      intro k hk
      simp [addresses,rest k hk,show base+x ≠ off+k by omega]

private def hit (rank c w k : Nat) (flip : Bool) : Nat :=
  if c ≤ k ∧ k < c+w then (contributes rank (k-c) flip).toNat else 0

private theorem bits_eq (xs : List Nat) (pos : Nat) (valid : pos < a.size)
    (rank c w k : Nat) (b : Bool) :
    let out := (List.range' 0 w).foldl (bitStep rank c pos b) a
    out.size = a.size ∧ total xs out k = total xs a k + hit rank c w k b * xs.count pos := by
  induction w with
  | zero => simp [hit,show ¬ (c ≤ k ∧ k < c) by omega]
  | succ w ih =>
    simp only [List.range'_concat,List.foldl_append,Nat.one_mul,Nat.zero_add,List.foldl_cons,
      List.foldl_nil]
    let prev := (List.range' 0 w).foldl (bitStep rank c pos b) a
    change prev.size = _ ∧ total xs prev k = _ at ih
    change (bitStep rank c pos b prev w).size = _ ∧ total xs (bitStep rank c pos b prev w) k = _
    have room : pos < prev.size := by rw [ih.1]; exact valid
    by_cases last : c+w=k
    · subst k
      cases e : contributes rank w b <;>
        simp [bitStep,e,modify xs pos room,ih.1,ih.2,hit]
    have unchanged : hit rank c (w+1) k b = hit rank c w k b := by
      unfold hit; split <;> split <;> first | omega | rfl
    cases e : contributes rank w b <;>
      simp [bitStep,e,modify xs pos room,ih.1,ih.2,last,unchanged]

private def addends (m : TreeMap Nat Nat) (c w k : Nat) (b : Bool)
    (xs : List Nat) : Nat → List Nat → Nat
  | _,[] => 0
  | pos,x::rest =>
      hit (m.getD x 0) c w k b * xs.count pos + addends m c w k b xs (pos+1) rest

private theorem put_many (m : TreeMap Nat Nat) (c w k : Nat) (b : Bool)
    (xs labels : List Nat) (pos : Nat) (room : pos + labels.length ≤ a.size) :
    let out := (labels.foldl (put m c w b) ⟨a,pos⟩).fst
    out.size = a.size ∧ total xs out k = total xs a k + addends m c w k b xs pos labels := by
  induction labels generalizing a pos with
  | nil => simp [addends]
  | cons x labels ih =>
    rw [List.length_cons] at room
    let next := (put m c w b ⟨a,pos⟩ x).fst
    have step := bits_eq xs pos (a:=a) (by omega) (m.getD x 0) c w k b
    have fits : next.size = a.size := step.1
    have paid : total xs next k = _ := step.2
    obtain ⟨len,count⟩ := ih (a:=next) (pos+1) (by rw [fits]; omega)
    exact ⟨len.trans fits, count.trans (by rw [paid,addends,Nat.add_assoc])⟩

private theorem one (m : TreeMap Nat Nat) (c w k : Nat) (b : Bool)
    (xs labels : List Nat) (pos j : Nat)
    (counts : ∀ i < labels.length, xs.count (pos+i) = if i=j then 1 else 0) :
    addends m c w k b xs pos labels =
      ((labels[j]?).map fun v => hit (m.getD v 0) c w k b).getD 0 := by
  induction labels generalizing pos j with
  | nil => simp [addends]
  | cons x labels ih =>
    have first := counts 0 (by simp)
    rw [Nat.add_zero] at first
    cases j with
    | zero =>
      have tail := ih (pos+1) labels.length (by
        intro i lt
        rw [show pos+1+i=pos+(i+1) by omega,counts _ (by simpa)]
        simp [Nat.ne_of_lt lt])
      simp [addends,first,tail]
    | succ j =>
      have tail := ih (pos+1) j (by
        intro i lt
        rw [show pos+1+i=pos+(i+1) by omega,counts _ (by simpa)]
        simp)
      simp [addends,first,tail]

private theorem emit_count (m : TreeMap Nat Nat) (c w : Nat) (e : Endpoint) (b : Bool)
    (fits : e.Fits ns) (size : a.size = ns.sum) (chosen : Within ns js) :
    let out := emit m (starts 0 ns).toArray c w e b a
    ∃ v ∈ e.labels, e.lookup js = some v ∧ ∀ k,
      total (addresses 0 ns js) out k =
        total (addresses 0 ns js) a k + hit (m.getD v 0) c w k b := by
  obtain ⟨off,j,loc,read,lt,_,room,counts⟩ := position chosen 0 fits
  have cell := List.getElem?_eq_getElem lt
  refine ⟨_,List.mem_of_getElem? cell,by simp [Endpoint.lookup,read,cell],fun k => ?_⟩
  rw [emit_eq,List.getElem?_toArray,loc,Option.getD_some]
  have result := (put_many m c w k b (addresses 0 ns js) e.labels off
    (a:=a) (by omega)).2
  simpa [one _ _ _ _ _ _ _ _ j counts,cell] using result

private theorem emit_bound (m : TreeMap Nat Nat) (c w : Nat) (e : Endpoint) (b : Bool)
    (fits : e.Fits ns) (size : a.size = ns.sum) :
    let out := emit m (starts 0 ns).toArray c w e b a
    out.size = ns.sum ∧ ∀ xs k, c+w ≤ k → total xs out k = total xs a k := by
  obtain ⟨off,loc,room⟩ := location fits 0
  rw [emit_eq,List.getElem?_toArray,loc,Option.getD_some]
  have measured := fun xs k => put_many m c w k b xs e.labels off (a:=a) (by omega)
  refine ⟨(measured [] 0).1.trans size,fun xs k ge => ?_⟩
  have zero : ∀ ls pos, addends m c w k b xs pos ls = 0 := by
    intro ls
    induction ls <;> simp [addends,hit,Nat.not_lt_of_ge ge, *]
  exact (measured xs k).2.trans (by rw [zero,Nat.add_zero])

private abbrev Board := MProd Nat Reads

private def add (ns : List Nat) (state : Board) (t : Observation) : Board :=
  let m := ranks (t.left.labels ++ t.right.labels)
  let w := width m.size
  let offsets := (starts 0 ns).toArray
  let first := emit m offsets state.fst w t.left false state.snd
  ⟨state.fst + w,emit m offsets state.fst w t.right true first⟩

private def full (c : Nat) (a : Reads) (xs : List Nat) :=
  ∀ k < c, total xs a k = 1

private structure Good (ns : List Nat) (ts : List Observation) (s : Board) : Prop where
  size : s.snd.size = ns.sum
  bound : ∀ xs k, s.fst ≤ k → total xs s.snd k = 0
  exact : ∀ js, Within ns js → (full s.fst s.snd (addresses 0 ns js) ↔
    ∀ t ∈ ts, t.Agrees js)

-- A new observation leaves all old columns alone. At each new
-- column the two writes add, even when the right write modifies
-- the same cell just visited by the left write.
private theorem extend {s : Board} {t : Observation} (good : Good ns ts s)
    (l : t.left.Fits ns) (r : t.right.Fits ns) :
    Good ns (ts ++ [t]) (add ns s t) := by
  let labels := t.left.labels ++ t.right.labels
  let m := ranks labels
  let w := width m.size
  let mid := emit m (starts 0 ns).toArray s.fst w t.left false s.snd
  let out := emit m (starts 0 ns).toArray s.fst w t.right true mid
  have ⟨sz,noL⟩ := emit_bound m s.fst w t.left false l good.size
  have ⟨sz',noR⟩ := emit_bound m s.fst w t.right true r sz
  refine ⟨sz',?_,?_⟩
  · intro xs k beyond
    change s.fst+w ≤ k at beyond
    exact (noR xs k beyond).trans ((noL xs k beyond).trans (good.bound xs k (by omega)))
  intro js chosen
  let xs := addresses 0 ns js
  have ⟨u,hu,lu,left⟩ := emit_count m s.fst w t.left false l good.size chosen
  have ⟨v,hv,rv,right⟩ := emit_count m s.fst w t.right true r sz chosen
  have low (k) (lt : k < s.fst) : total xs out k = total xs s.snd k := by
    exact (right k).trans (by rw [left]; simp [hit,Nat.not_le_of_gt lt,xs])
  have high (i) (lt : i < w) : total xs out (s.fst+i) =
      (contributes (m.getD u 0) i false).toNat + (contributes (m.getD v 0) i true).toNat := by
    exact (right _).trans (by rw [left,good.bound _ _ (by omega)]; simp [hit,lt])
  have seenU : u ∈ labels := List.mem_append_left _ hu
  have seenV : v ∈ labels := List.mem_append_right _ hv
  have agree : t.Agrees js ↔ ∀ i < w,
      (contributes (m.getD u 0) i false).toNat + (contributes (m.getD v 0) i true).toNat = 1 := by
    rw [once (rank_lt seenU) (rank_lt seenV),rank_eq seenU seenV]
    simp [Observation.Agrees,lu,rv,eq_comm]
  rw [List.forall_mem_append,List.forall_mem_singleton,← good.exact js chosen,agree]
  change full (s.fst+w) out xs ↔ _
  constructor
  · intro all
    exact ⟨fun k hk => (low k hk).symm.trans (all k (by omega)),
      fun i hi => (high i hi).symm.trans (all _ (by omega))⟩
  · rintro ⟨prev,bits⟩ k lt
    by_cases early : k < s.fst
    · exact (low k early).trans (prev k early)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    exact (high i (by omega)).trans (bits i (by omega))

private def built (ns : List Nat) (ts : List Observation) : Board :=
  ts.foldl (add ns) ⟨0,Array.replicate ns.sum []⟩

private theorem built_ok (ok : WellFormed ns ts) : Good ns ts (built ns ts) := by
  suffices ∀ xs : List Observation, WellFormed ns xs.reverse → Good ns xs.reverse (built ns xs.reverse) by
    simpa using this ts.reverse (by simpa)
  intro xs
  induction xs with
  | nil =>
    intro _
    have none (xs : List Nat) (k : Nat) : total xs (Array.replicate ns.sum []) k = 0 := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        unfold total at *
        simp only [List.map_cons,List.flatten_cons,List.count_append,ih]
        rw [Array.getElem?_replicate]
        split <;> rfl
    exact ⟨Array.size_replicate,fun xs k _ => none xs k,by simp [built,full]⟩
  | cons t ts ih =>
    rw [List.reverse_cons]
    intro ok
    have prev := ih ⟨ok.1,fun u hu => ok.2 u (List.mem_append_left _ hu)⟩
    have fit := ok.2 t (by simp)
    simpa [built,List.foldl_append] using extend prev fit.1 fit.2

private def slices (a : Reads) : Nat → List Nat → ExactCover.Ports
  | _,[] => []
  | base,n::ns => (a.extract base (base+n)).toList :: slices a (base+n) ns

private def sliceStep (a : Reads) (s : MProd (Array (List (List Nat))) Nat) (n : Nat) :=
  MProd.mk (s.fst.push (a.extract s.snd (s.snd+n)).toList) (s.snd+n)

private theorem slices_eq (a : Reads) (ns : List Nat) (base : Nat) (acc : Array (List (List Nat))) :
    (ns.foldl (sliceStep a) ⟨acc,base⟩).fst.toList = acc.toList ++ slices a base ns := by
  induction ns generalizing acc base with
  | nil => simp [slices]
  | cons n ns ih => simp only [List.foldl_cons,sliceStep,ih,Array.toList_push,List.append_assoc,
      slices,List.singleton_append]

-- Relate the final mutable port array to the slices in caller order.
private theorem matrix_eq (ns : List Nat) (ts : List Observation) :
    matrix ns ts = ((built ns ts).fst,slices (built ns ts).snd 0 ns) := by
  have split := slices_eq (built ns ts).snd ns 0 #[]
  rw [Array.toList_empty,List.nil_append] at split
  rw [← split]
  simp [matrix,-Array.toList_extract]
  exact ⟨rfl,rfl⟩

-- The estimate reserves bits for all occurrences, whereas the matrix
-- needs bits for distinct labels only. Price the same emit loops at
-- their actual widths, keeping the same support and cell allowances.
def rankedCost (ns : List Nat) (ts : List Observation) :=
  ts.foldl (fun cost t =>
    let bits := width (ranks (t.left.labels ++ t.right.labels)).size
    cost + 1 + bits + t.width ns.toArray * (8 + 3*bits)) (3*ns.length + 5*ns.sum)

private theorem rank_width (xs : List Nat) : width (ranks xs).size ≤ width xs.length := by
  have le : (ranks xs).size ≤ xs.length := by
    suffices ∀ ys : List Nat, (ranks ys.reverse).size ≤ ys.length by simpa using this xs.reverse
    intro ys
    induction ys with
    | nil => simp [ranks]
    | cons k ys ih =>
      simp only [ranks,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
        TreeMap.size_insertIfNew,List.length_cons] at *
      split <;> omega
  unfold width
  split
  · omega
  rw [if_neg (by omega)]
  exact Nat.add_le_add_right ((Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.sub_le_sub_right le 1))) 1

theorem scan_paid (ok : WellFormed ns ts)
    (room : (estimate ns ts).scan ≤ 7*((estimate ns ts).columns - (matrix ns ts).1)) :
    rankedCost ns ts + (ts.length + budget ns ts) ≤ preparation ns ts := by
  have aux (xs : List Observation) (valid : WellFormed ns xs.reverse) :
      let e := estimate ns xs.reverse
      e.scan = xs.length + budget ns xs.reverse ∧
      (built ns xs.reverse).fst ≤ e.columns ∧
      rankedCost ns xs.reverse + 7*e.columns ≤ e.cost + 7*(built ns xs.reverse).fst := by
    induction xs with
    | nil => simp [estimate,rankedCost,built,budget]
    | cons t xs ih =>
      rw [List.reverse_cons] at valid ⊢
      have prev := ih ⟨valid.1,fun u hu => valid.2 u (List.mem_append_left _ hu)⟩
      obtain ⟨a,b⟩ := valid.2 t (by simp)
      have two : 2 ≤ t.left.labels.length + t.right.labels.length :=
        Nat.add_le_add (valid.1 _ (List.mem_of_getElem? a)) (valid.1 _ (List.mem_of_getElem? b))
      have occ : t.width ns.toArray = t.left.labels.length + t.right.labels.length := by
        simp [Observation.width,Endpoint.Fits] at a b ⊢
        rw [a,b]; rfl
      have bits := rank_width (t.left.labels ++ t.right.labels)
      rw [List.length_append,← occ] at bits
      rw [← occ] at two
      have enough := Nat.mul_le_mul_left (t.width ns.toArray - 2) (Nat.mul_le_mul_left 3 bits)
      have high := Nat.mul_le_mul_right (3*width (t.width ns.toArray)) two
      rw [Nat.sub_mul,Nat.sub_mul] at enough
      simp only [estimate,budget,built,add,rankedCost,List.foldl_append,List.foldl_cons,
        List.foldl_nil,List.length_cons,Nat.mul_add] at prev ⊢
      omega
  have priced := aux ts.reverse (by simpa)
  simp only [List.reverse_reverse,List.length_reverse] at priced
  rw [matrix_eq] at room
  unfold preparation
  omega

#print axioms scan_paid

private theorem cell {rs : List Nat} (room : base+n ≤ a.size) :
    (a.extract base (base+n)).toList[j]? = some rs ↔
      j < n ∧ a[base+j]?.getD [] = rs := by
  rw [Array.getElem?_toList,Array.getElem?_extract,Nat.min_eq_left room,Nat.add_sub_cancel_left]
  by_cases h : j < n
  · simp [h,Array.getElem?_eq_getElem (show base+j < a.size by omega)]
  · simp [h]

private theorem selected_iff {rs : List (List Nat)} (room : base + ns.sum ≤ a.size) :
    Select.selected (slices a base ns) js = some rs ↔
      Within ns js ∧ (addresses base ns js).map (fun i => a[i]?.getD []) = rs := by
  induction ns generalizing base js rs with
  | nil =>
    cases js with
    | nil => simp [Select.selected,slices,addresses,Within.nil]
    | cons => exact iff_of_false (by simp [slices,Select.selected]) (by intro h; cases h.1)
  | cons n ns ih =>
    rw [List.sum_cons] at room
    cases js with
    | nil => exact iff_of_false (by simp [slices,Select.selected]) (by intro h; cases h.1)
    | cons j js =>
      have fits (v : List Nat) := cell (rs:=v) (a:=a) (base:=base) (n:=n) (j:=j) (by omega)
      have rest (r : List (List Nat)) := ih (rs:=r) (base:=base+n) (js:=js) (by omega)
      rw [slices,Select.selected]
      constructor
      · intro hit
        obtain ⟨v,read,more⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨tail,paid,done⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨lt,head⟩ := (fits _).mp read
        obtain ⟨ok,e⟩ := (rest _).mp paid
        cases done
        exact ⟨.cons lt ok,by rw [addresses,List.map_cons,head,e]⟩
      · rintro ⟨ok,rfl⟩
        cases ok with
        | cons first tail =>
          rw [addresses,List.map_cons,(fits _).mpr ⟨first,rfl⟩,(rest _).mpr ⟨tail,rfl⟩]
          rfl

private theorem slices_inside {c : Nat} (bound : ∀ xs k, c ≤ k → total xs a k = 0)
    (room : base + ns.sum ≤ a.size) : ExactCover.inside c (slices a base ns) := by
  induction ns generalizing base with
  | nil => rfl
  | cons n ns ih =>
    rw [List.sum_cons] at room
    rw [slices,ExactCover.inside,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih (base:=base+n) (by omega)⟩
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro rs mem k used
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp mem
    have entry := ((cell (a:=a) (base:=base) (n:=n) (by omega)).mp read).2
    apply Nat.lt_of_not_ge
    intro high
    have impossible := bound [base+j] k high
    simp [total,entry,List.count_eq_zero,used] at impossible

theorem in_range (ok : WellFormed ns ts) :
    ExactCover.inside (matrix ns ts).1 (matrix ns ts).2 := by
  rw [matrix_eq]
  exact slices_inside (built_ok ok).bound (by simp [(built_ok ok).size])

theorem selected (ok : WellFormed ns ts) :
    Valid ns ts js ↔ ∃ rs, Select.selected (matrix ns ts).2 js = some rs ∧
      rs.flatten.Perm (List.range (matrix ns ts).1) := by
  rw [matrix_eq]
  have good := built_ok ok
  have room : 0 + ns.sum ≤ (built ns ts).snd.size := by simp [good.size]
  constructor
  · rintro ⟨chosen,agrees⟩
    refine ⟨_,(selected_iff room).mpr ⟨chosen,rfl⟩,List.perm_iff_count.mpr ?_⟩
    intro k
    rw [List.count_range]
    split
    · exact (good.exact js chosen).mpr agrees k (by assumption)
    · exact good.bound _ k (Nat.le_of_not_lt (by assumption))
  · rintro ⟨rs,read,used⟩
    obtain ⟨chosen,rfl⟩ := (selected_iff room).mp read
    refine ⟨chosen,(good.exact js chosen).mp ?_⟩
    intro k hk
    exact (List.perm_iff_count.mp used k).trans (by rw [List.count_range,if_pos hk])

-- Exactness for each vector of caller ordinals. Even two identical
-- read lists can be recovered as different original choices.
theorem exact_iff (ok : WellFormed ns ts) :
    Valid ns ts js ↔
      ∃ xs, ExactCover.Covers (matrix ns ts).1
        (List.range ((matrix ns ts).1 + (matrix ns ts).2.length))
        (ExactCover.matrix (matrix ns ts).2) xs ∧ ExactCover.recover xs = js := by
  rw [selected ok]
  constructor
  · rintro ⟨rs,read,used⟩
    exact ExactCover.realize_cover read used
  · rintro ⟨xs,cover,rfl⟩
    exact ExactCover.recover_ok (by simpa [ExactCover.inside,List.all_eq_true] using in_range ok) cover

#print axioms in_range
#print axioms selected
#print axioms exact_iff

open ExactCover (Covers recover Replay walk initial replay_subset)

private theorem checked (ok : Valid ns ts js) :
    Propagation.checked ns ts js = .found js ok := by
  have active : inRange ns js && ts.all (agrees js.toArray) := by
    simpa [Valid,List.all_eq_true,range_iff,agrees_iff] using ok
  simp [Propagation.checked,active]

private theorem approved {ps : ExactCover.Ports} (ok : WellFormed ns ts)
    (builtAt : matrix ns ts = (n,ps)) {xs}
    (cover : Covers n (List.range (n+ps.length)) (ExactCover.matrix ps) xs) :
    Valid ns ts (recover xs) := by
  rw [exact_iff ok,builtAt]
  exact ⟨_,cover,rfl⟩

private theorem positions_eq {α : Type} (step : α → Nat → Nat → α)
    (ks : List Nat) (pos : Nat) (acc : α) :
    foldPositions step ks pos acc =
      (ks.zipIdx pos).foldl (fun a x => step a x.1 x.2) acc := by
  induction ks generalizing pos acc with
  | nil => rfl
  | cons k ks ih => rw [foldPositions,List.zipIdx_cons,List.foldl_cons,ih]

-- Protect the entire selection. Each chosen position supplies
-- the matching label when it is consulted from the other side.
private def Keeps (js : List Nat) (bad : Blocked) :=
  ∀ {i j}, js[i]? = some j → (i,j) ∉ bad

private theorem live {e : Endpoint} {bad : Blocked}
    (hit : e.lookup js = some k) (safe : Keeps js bad) : k ∈ liveKeys e bad := by
  simp only [Endpoint.lookup,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨j,row,cell⟩ := hit
  obtain ⟨pre,post,split⟩ := List.append_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr cell)
  rw [liveKeys,positions_eq,split,List.foldl_append,List.foldl_cons]
  apply List.foldlRecOn (motive := fun keys => k ∈ keys)
  · simp [Std.HashSet.contains_iff_mem,safe row,Std.HashSet.mem_insert]
  · intro keys mem x _
    split
    · exact mem
    · exact Std.HashSet.mem_insert.mpr (.inr mem)

private theorem exclude_keeps {e f : Endpoint} {bad : Blocked}
    (left : e.lookup js = some k) (right : f.lookup js = some k)
    (safe : Keeps js bad) : Keeps js (exclude e f bad) := by
  have mate := live right safe
  simp only [Endpoint.lookup,Option.bind_eq_bind,Option.bind_eq_some_iff] at left
  obtain ⟨a,row,cell⟩ := left
  intro i j chosen
  rw [exclude,positions_eq]
  apply List.foldlRecOn (motive := fun acc => (i,j) ∉ acc) _ _ (safe chosen)
  rintro acc before ⟨label,pos⟩ mem
  split
  · exact before
  · rename_i missed
    intro added
    rcases Std.HashSet.mem_insert.mp added with same|old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_beq same)
      have := Option.some.inj (chosen.symm.trans row)
      subst a
      have val := List.mk_mem_zipIdx_iff_getElem?.mp mem
      apply missed
      rw [Std.HashSet.contains_iff_mem]
      exact Option.some.inj (cell.symm.trans val) ▸ mate
    · exact before old

theorem supported_at (ok : Valid ns ts js) (chosen : js[i]? = some j) :
    (i,j) ∉ blocked ts := by
  unfold blocked
  suffices Keeps js (ts.foldl (fun acc t =>
      exclude t.right t.left (exclude t.left t.right acc)) ∅) from this chosen
  apply List.foldlRecOn (motive := Keeps js)
  · intro i j _
    simp
  · intro bad safe t mem
    obtain ⟨k,left,right⟩ := ok.2 t mem
    exact exclude_keeps right left (exclude_keeps left right safe)

-- The mask applies to the initial search board only. Every full
-- cover of the unchanged source matrix is still present verbatim.
theorem preserved {ps : ExactCover.Ports} (ok : WellFormed ns ts)
    (builtAt : matrix ns ts = (n,ps)) {xs}
    (cover : Covers n (List.range (n+ps.length)) (ExactCover.matrix ps) xs) :
    xs ⊆ (supported n ps ts).rows := by
  have live := in_range ok
  rw [builtAt] at live
  have bound : ∀ p ∈ ps, ∀ rs ∈ p, ∀ i ∈ rs, i < n := by
    simpa [ExactCover.inside,List.all_eq_true] using live
  intro r mem
  have clean := ExactCover.initial_includes cover mem
  have hit := ExactCover.recover_at bound cover mem
  have safe := supported_at (approved ok builtAt cover) hit
  simp only [supported,filtered]
  split
  · exact clean
  · exact List.mem_filter.mpr ⟨clean,by simpa [Bool.eq_false_iff,Std.HashSet.contains_iff_mem] using safe⟩

#print axioms preserved

open ExactCover (Visited charge setup board_billed)

-- The outer two charges pay for the producer and its single branch.
-- The trace then counts every visited task and every terminal replay.
-- It is a proof witness. The executable never constructs this list.
theorem billed (ok : WellFormed ns ts) :
    let (n,ps) := matrix ns ts
    let r := review ns ts
    ∃ trace out, Visited n r [.split (supported n ps ts)] trace out ∧
      (match out with
       | some xs => Covers n (List.range (n+ps.length)) (ExactCover.matrix ps) xs ∧
           Valid ns ts (recover xs)
       | none => ¬ ∃ js, Valid ns ts js) ∧
      ∀ fuel, propose ns ts fuel =
        if preparation ns ts + setup n ps + charge r trace ≤ fuel then
          match out with
          | some xs => Propagation.checked ns ts (recover xs)
          | none => .failed
        else .exhausted := by
  cases eq : matrix ns ts with
  | mk n ps =>
    let r := review ns ts
    obtain ⟨trace,out,seen,run⟩ := board_billed n (supported n ps ts) r
    have sub : (supported n ps ts).rows ⊆ (initial n ps).rows := by
      simp only [supported,filtered]
      split
      · exact List.Subset.refl _
      · exact fun _ h => (List.mem_filter.mp h).1
    have accepts (xs) (cover : Covers n (List.range (n+ps.length)) (ExactCover.matrix ps) xs) :
        r.accept xs := by
      simp [r,review,checked (approved ok eq cover)]
    refine ⟨trace,out,seen,?_,?_⟩
    · have funded := run (charge r trace)
      rw [if_pos (Nat.le_refl _)] at funded
      have correct := (replay_subset r _ sub (fun _ h => preserved ok eq h) accepts funded).2
      cases out with
      | some xs => exact ⟨correct,approved ok eq correct⟩
      | none =>
        rintro ⟨js,valid⟩
        rw [exact_iff ok,eq] at valid
        obtain ⟨xs,cover,_⟩ := valid
        exact correct ⟨xs,cover⟩
    · intro fuel
      have live := in_range ok
      rw [eq] at live
      unfold supported at run
      simp only [propose,resume,eq,ExactCover.searchWith,live,Bool.and_true,decide_eq_true_eq]
      by_cases prepared : preparation ns ts ≤ fuel
      · rw [if_pos prepared]
        by_cases ready : setup n ps ≤ fuel - preparation ns ts
        · rw [if_pos ready,run]
          by_cases paid : charge r trace ≤ fuel - preparation ns ts - setup n ps
          · rw [if_pos paid,if_pos (show preparation ns ts + setup n ps + charge r trace ≤ fuel by omega)]
            cases out <;> rfl
          · rw [if_neg paid,if_neg (show ¬ preparation ns ts + setup n ps + charge r trace ≤ fuel by omega)]
        · rw [if_neg ready,if_neg (show ¬ preparation ns ts + setup n ps + charge r trace ≤ fuel by omega)]
      · rw [if_neg prepared,if_neg (show ¬ preparation ns ts + setup n ps + charge r trace ≤ fuel by omega)]

#print axioms billed

-- This result is limited to the exact-cover producer. The separate
-- propagation procedure and budget exhaustion are outside its scope.
theorem complete {fuel : Nat} (ok : WellFormed ns ts)
    (finished : propose ns ts fuel ≠ .exhausted) :
    (∃ js h, propose ns ts fuel = .found js h) ↔ ∃ js, Valid ns ts js := by
  constructor
  · rintro ⟨js,h,_⟩; exact ⟨js,h⟩
  rintro yes
  have paid := billed ok
  cases eq : matrix ns ts with
  | mk n ps =>
    rw [eq] at paid
    obtain ⟨trace,out,_,valid,run⟩ := paid
    rw [run] at finished ⊢
    split at finished <;> try contradiction
    rename_i room
    rw [if_pos room]
    cases out with
    | none => exact False.elim (valid yes)
    | some xs => exact ⟨_,valid.2,checked valid.2⟩

#print axioms complete

end No.ChoiceRelation.Cover
