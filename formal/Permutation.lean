import UseCount

/- Supplied and demanded labels may repeat. The addresses keep the
   original linear ranks, even when one label picks a sparse subset. -/
namespace No.Permutation

variable {α : Type} {supply demand : List α} {order : List Nat}

inductive Matches (supply : List α) : List α → List Nat → Prop where
  | nil : Matches supply [] []
  | cons : supply[j]? = some a → Matches supply xs js → Matches supply (a::xs) (j::js)

def Assigned (supply demand : List α) (order : List Nat) :=
  Matches supply demand order ∧ order.Perm (List.range supply.length)

theorem Matches.length_eq (h : Matches supply demand order) :
    order.length = demand.length := by
  induction h <;> simp_all

theorem Matches.append {a b : List α} {x y : List Nat}
    (left : Matches supply a x) (right : Matches supply b y) :
    Matches supply (a ++ b) (x ++ y) := by
  induction left with
  | nil => exact right
  | cons hit _ ih => exact .cons hit ih

theorem Matches.append_iff {a b : List α} :
    Matches supply (a ++ b) order ↔
      ∃ x y, order = x ++ y ∧ Matches supply a x ∧ Matches supply b y := by
  constructor
  · intro h
    induction a generalizing order with
    | nil => exact ⟨[],order,rfl,.nil,h⟩
    | cons _ _ ih =>
      cases h with
      | cons hit rest =>
        obtain ⟨x,y,rfl,left,right⟩ := ih rest
        exact ⟨_::x,y,rfl,.cons hit left,right⟩
  · rintro ⟨x,y,rfl,l,r⟩
    exact l.append r

theorem matches_iff {supply xs : List α} {js} :
    Matches supply xs js ↔ js.map (fun j => supply[j]?) = xs.map some := by
  induction xs generalizing js with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · simp; rintro rfl; exact .nil
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons hit rest => simp only [List.map_cons,hit,ih.mp rest]
    · cases js with
      | nil => simp
      | cons j js => simp; exact fun hit tail => .cons hit (ih.mpr tail)

-- Beneath a binder every previous address shifts by one. Reading the
-- new rank zero inserts the new label at precisely its demand position.
private theorem shift_insert (a : α) (xs : List α) (js : List Nat) (j : Nat) :
    ((js.map Nat.succ).insertIdx j 0).map (fun i => (a::xs)[i]?) =
      (js.map (fun i => xs[i]?)).insertIdx j (some a) := by
  induction j generalizing js with
  | zero => simp [List.map_map,Function.comp_def]
  | succ j ih =>
    cases js <;> simp [List.insertIdx_succ_cons,ih]

private theorem insert_label {a : α} {xs : List α} {j k : Nat} (h : j ≤ k) :
    ((List.replicate k a ++ xs).map some).insertIdx j (some a) =
      (a :: (List.replicate k a ++ xs)).map some := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ,List.cons_append,List.map_cons,List.insertIdx_succ_cons,
        ih (Nat.le_of_succ_le_succ h)]
      rfl

theorem Matches.bind {a : α} {xs : List α} {k j : Nat} {js}
    (h : Matches supply (List.replicate k a ++ xs) js) (lt : j ≤ k) :
    Matches (a::supply) (a :: (List.replicate k a ++ xs)) ((js.map Nat.succ).insertIdx j 0) := by
  rw [matches_iff,shift_insert,matches_iff.mp h,insert_label lt]

private theorem split_zero {ys : List Nat} {n}
    (p : ys.Perm (List.range (n+1))) :
    ∃ (j : Nat) (js : List Nat), j ≤ js.length ∧ js.Perm (List.range n) ∧ ys = (js.map Nat.succ).insertIdx j 0 := by
  rw [List.range_succ_eq_map] at p
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (p.mem_iff.mpr List.mem_cons_self)
  have tail := (List.perm_middle.symm.trans p).cons_inv
  refine ⟨l.length,(l++r).map Nat.pred,by simp,?_,?_⟩
  · simpa [List.map_map,Function.comp_def] using tail.map Nat.pred
  · have undo : ((l++r).map Nat.pred).map Nat.succ = l++r := by
      rw [List.map_map]
      refine (List.map_congr_left ?_).trans (List.map_id _)
      intro j mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (tail.mem_iff.mp mem)
      rfl
    rw [undo]
    clear p tail undo
    induction l <;> simp_all [List.insertIdx_succ_cons]

-- After the demands of the new label have been grouped at the front,
-- exactly one of these positions uses the new binder. Deleting it
-- recovers an assignment in the original coordinates.
theorem bind_iff {a : α} {xs : List α} {k : Nat} {ys : List Nat} (rest : a ∉ xs) :
    Assigned (a::supply) (a :: (List.replicate k a ++ xs)) ys ↔
      ∃ j js, j ≤ k ∧ Assigned supply (List.replicate k a ++ xs) js ∧
        ys = (js.map Nat.succ).insertIdx j 0 := by
  constructor
  · rintro ⟨matched,perm⟩
    obtain ⟨j,js,pos,prior,rfl⟩ := split_zero perm
    rw [matches_iff,shift_insert] at matched
    have hit := congrArg (fun l => l[j]?) matched
    simp only [List.getElem?_insertIdx_self,List.length_map,if_pos pos,
      List.getElem?_map] at hit
    have le : j ≤ k := by
      apply Nat.le_of_not_lt
      intro gt
      rw [← List.cons_append,List.getElem?_append_right (by simp; omega)] at hit
      apply rest
      exact List.mem_of_getElem? (by simpa using hit.symm)
    refine ⟨j,js,le,⟨?_,prior⟩,rfl⟩
    rw [← insert_label le] at matched
    simpa [matches_iff] using congrArg (·.eraseIdx j) matched
  · rintro ⟨j,js,le,⟨matched,perm⟩,rfl⟩
    rw [Assigned,List.length_cons,List.range_succ_eq_map]
    exact ⟨matched.bind le,(List.perm_insertIdx _ _ (by simp [matched.length_eq]; omega)).trans
      ((perm.map Nat.succ).cons 0)⟩

def powerSum (xs : List Nat) := (xs.map (fun i => 2^i)).sum

private theorem sum_cons (x : Nat) (xs) : powerSum (x::xs) = 2^x + powerSum xs := by
  simp [powerSum]

theorem sum_perm {xs ys} (p : List.Perm xs ys) : powerSum xs = powerSum ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [sum_cons,sum_cons,ih]
  | swap => simp only [sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem powerSum_succ (xs : List Nat) : powerSum (xs.map Nat.succ) = 2 * powerSum xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons,sum_cons,sum_cons,Nat.pow_succ',ih,Nat.mul_add]

theorem sum_range (n : Nat) : powerSum (List.range n) = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,sum_cons,powerSum_succ,ih,Nat.pow_succ']
    have := Nat.two_pow_pos n
    omega

theorem weight (h : Assigned supply demand order) :
    (order.map (fun i => 2^i)).sum = 2^supply.length-1 :=
  (sum_perm h.2).trans (sum_range _)

def positions [DecidableEq α] (xs : List α) (a : α) :=
  let data := xs.toArray
  (List.range xs.length).filter (fun j => decide (data[j]? = some a))

theorem positions_nodup [DecidableEq α] (xs : List α) (a : α) :
    (positions xs a).Nodup := List.Pairwise.filter _ List.nodup_range

theorem mem_positions [DecidableEq α] {j a} {xs : List α} :
    j ∈ positions xs a ↔ xs[j]? = some a := by
  simp only [positions,List.mem_filter,List.mem_range,decide_eq_true_eq,List.getElem?_toArray]
  exact ⟨And.right,fun h => ⟨(List.getElem?_eq_some_iff.mp h).choose,h⟩⟩

theorem positions_subset [DecidableEq α] {j a} {xs : List α} (hit : j ∈ positions xs a) :
    j < xs.length := (List.getElem?_eq_some_iff.mp (mem_positions.mp hit)).choose

def mask : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| mask is

theorem lookup (xs : List Nat) (j : Nat) : (mask xs).testBit j = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm]

open UseCount

private theorem bit_one (w i : Nat) : bits w i = 1 ↔ w.testBit i = true := by
  induction i generalizing w with
  | zero => simp [bits,Nat.testBit_zero]
  | succ i ih => rw [bits,Nat.testBit_succ,ih]

theorem population_le (xs : List Nat) : population (powerSum xs) ≤ xs.length := by
  induction xs with
  | nil => simp [powerSum]
  | cons x xs ih =>
    rw [sum_cons,List.length_cons]
    have ub := (addition (2^x) (powerSum xs)).1
    rw [pop_pow] at ub
    omega

-- Every address in a distinct list contributes one set bit. There is
-- no density bound and no renumbering across missing ranks.
theorem sparse {xs : List Nat} (nd : xs.Nodup) :
    population (powerSum xs) = xs.length ∧
      ∀ i, bits (powerSum xs) i = xs.count i := by
  induction xs with
  | nil =>
    change population 0 = 0 ∧ ∀ i, bits 0 i = ([] : List Nat).count i
    simp [Footprint.zero]
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨total,seen⟩ := ih tail
    obtain ⟨_,tight,plus⟩ := addition (2^x) (powerSum xs)
    have sep : Footprint.disjoint (bits (2^x)) (bits (powerSum xs)) := by
      rw [bits_pow]
      intro i
      by_cases e : i = x
      · subst i
        exact .inr ((seen x).trans (List.count_eq_zero_of_not_mem absent))
      · exact .inl (by simp [Footprint.singleton,e])
    rw [sum_cons,tight.mpr sep,pop_pow,total,plus sep,bits_pow]
    refine ⟨by simp [Nat.add_comm],?_⟩
    intro i
    by_cases e : i = x
    · subst i
      simp [Footprint.merge,Footprint.singleton,seen,tail.count,absent]
    · simp [Footprint.merge,Footprint.singleton,seen,e,Ne.symm e]

-- Conversely a repeated rank would cause a carry at some bit. Such
-- a carry creates a deficit which no later addition can undo.
theorem no_carry (xs : List Nat) : population (powerSum xs) = xs.length ↔ xs.Nodup := by
  refine ⟨?_,fun nd => (sparse nd).1⟩
  induction xs with
  | nil => exact fun _ => .nil
  | cons x xs ih =>
    rw [sum_cons,List.length_cons]
    intro exactCount
    obtain ⟨bound,eq,_⟩ := addition (2^x) (powerSum xs)
    have := population_le xs
    rw [pop_pow] at bound eq
    have tail := ih (by omega)
    have sep := (eq.mp (by omega)) x
    rw [bits_pow,(sparse tail).2] at sep
    simp [Footprint.singleton] at sep
    exact List.nodup_cons.mpr ⟨List.count_eq_zero.mp sep,tail⟩

theorem mask_eq {xs : List Nat} (nd : xs.Nodup) : mask xs = powerSum xs := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [lookup,←bit_one,(sparse nd).2,nd.count]
  split <;> simp_all

theorem permutation {supply demand : List Nat} (distinct : supply.Nodup) :
    (powerSum demand = mask supply ∧ demand.length = supply.length) ↔
      demand.Perm supply := by
  rw [mask_eq distinct]
  constructor
  · rintro ⟨same,len⟩
    have exactCount : population (powerSum demand) = demand.length := by
      rw [same,len,(sparse distinct).1]
    have nd := (no_carry demand).mp exactCount
    apply List.perm_iff_count.mpr
    intro i
    rw [← (sparse nd).2,← (sparse distinct).2,same]
  · exact fun p => ⟨sum_perm p,p.length_eq⟩

private theorem unique [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup ∧ ∀ a, a ∈ xs.eraseDups ↔ a ∈ xs := by
  cases xs with
  | nil => simp
  | cons x xs =>
    let ys := xs.filter (fun b => !(b == x))
    have shorter : ys.length < (x::xs).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨nd,ih⟩ := unique ys
    rw [List.eraseDups_cons]
    change (x::ys.eraseDups).Nodup ∧ ∀ a, a ∈ x::ys.eraseDups ↔ a ∈ x::xs
    constructor
    · refine List.nodup_cons.mpr ⟨?_,nd⟩
      rw [ih]; simp [ys]
    · intro a
      rw [List.mem_cons,ih,List.mem_cons]
      by_cases e : a = x <;> simp [ys,e]
termination_by xs.length

theorem nodup_eraseDups [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := (unique xs).1

theorem mem_eraseDups [BEq α] [LawfulBEq α] {a : α} {xs : List α} :
    a ∈ xs.eraseDups ↔ a ∈ xs := (unique xs).2 a

-- A class contains a rank exactly once iff that rank has the class's
-- label. Concatenating the classes of a covering set reorders the ranks.
private theorem count_positions [DecidableEq α] (xs labels : List α) (i : Nat) :
    (labels.flatMap (positions xs)).count i =
      match xs[i]? with | some a => labels.count a | none => 0 := by
  induction labels with
  | nil => simp; cases xs[i]? <;> simp
  | cons a labels ih =>
    simp only [List.flatMap_cons,List.count_append,(positions_nodup xs a).count,mem_positions,ih]
    cases xs[i]? with
    | none => simp
    | some b =>
      simp only [List.count_cons]
      by_cases e : a = b
      · simp [e,Nat.add_comm]
      · simp [e,Ne.symm e]

theorem partition [DecidableEq α] {xs labels : List α} (nd : labels.Nodup)
    (cover : ∀ a ∈ xs, a ∈ labels) :
    (labels.flatMap (positions xs)).Perm (List.range xs.length) := by
  apply List.perm_iff_count.mpr
  intro i
  simp only [count_positions,List.nodup_range.count,List.mem_range]
  by_cases lt : i < xs.length
  · rw [List.getElem?_eq_getElem lt]
    simp [nd.count,cover _ (List.getElem_mem lt),lt]
  · rw [List.getElem?_eq_none (by omega)]
    simp [lt]

theorem total_positions [DecidableEq α] (supply demand : List α) :
    (((supply ++ demand).eraseDups.map (fun a => (positions demand a).length))).sum =
      demand.length := by
  have all := partition (xs:=demand) (unique (supply ++ demand)).1
    (fun a h => mem_eraseDups.mpr (List.mem_append_right _ h))
  simpa only [List.length_flatMap,List.length_range] using all.length_eq

private theorem restore (len : order.length = demand.length) :
    (List.range demand.length).map (fun j => order[j]?.getD 0) = order := by
  apply List.ext_getElem (by simp [len])
  intro i _ inside
  simp [List.getElem?_eq_getElem inside]

private theorem from_positions (len : order.length = demand.length)
    (valid : ∀ (i : Nat) a, demand[i]? = some a → supply[order[i]?.getD 0]? = some a) :
    Matches supply demand order := by
  induction demand generalizing order with
  | nil => cases order <;> first | exact .nil | contradiction
  | cons a xs ih =>
    cases order with
    | nil => contradiction
    | cons i is =>
      exact .cons (valid 0 a rfl)
        (ih (Nat.succ.inj len) (fun j b h => valid (j+1) b h))

private theorem grouped {f g : α → List Nat} {labels : List α}
    (each : ∀ a ∈ labels, (f a).Perm (g a)) :
    (labels.flatMap f).Perm (labels.flatMap g) := by
  induction labels with
  | nil => exact .nil
  | cons a rest ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (each a (by simp)).append (ih (fun b hb => each b (by simp [hb])))

-- Disjoint classes are checked separately. Neither a missing label nor
-- an extra occurrence of an equal label can be hidden by another class.
theorem assigned [DecidableEq α] (len : order.length = demand.length)
    (ok : ∀ a ∈ supply ++ demand,
      ((positions demand a).map (fun j => order[j]?.getD 0)).Perm (positions supply a)) :
    Assigned supply demand order := by
  constructor
  · apply from_positions len
    intro i a hit
    have subset := (ok a (List.mem_append_right _ (List.mem_of_getElem? hit))).subset
    exact mem_positions.mp (subset (List.mem_map_of_mem (mem_positions.mpr hit)))
  · let labels := (supply ++ demand).eraseDups
    have nd : labels.Nodup := (unique _).1
    have left := partition (xs:=demand) nd
      (fun _ h => mem_eraseDups.mpr (List.mem_append_right _ h))
    have right := partition (xs:=supply) nd
      (fun _ h => mem_eraseDups.mpr (List.mem_append_left _ h))
    have mapped := left.map (fun j => order[j]?.getD 0)
    rw [restore len] at mapped
    refine mapped.symm.trans (List.Perm.trans ?_ right)
    rw [List.map_flatMap]
    have each : ∀ a ∈ labels,
        ((positions demand a).map (fun j => order[j]?.getD 0)).Perm (positions supply a) :=
      fun a h => ok a (mem_eraseDups.mp h)
    exact grouped each

theorem Matches.hit (h : Matches supply demand order) {i : Nat} {a}
    (atRank : demand[i]? = some a) : supply[order[i]?.getD 0]? = some a := by
  induction h generalizing i with
  | nil => simp at atRank
  | cons found _ ih =>
    cases i with
    | zero => cases atRank; exact found
    | succ i => exact ih atRank

-- A valid global assignment restricts to a permutation at every label.
theorem Assigned.class_perm [DecidableEq α] (h : Assigned supply demand order) (a : α) :
    ((positions demand a).map (fun j => order[j]?.getD 0)).Perm (positions supply a) := by
  let keep (j : Nat) := decide (supply[j]? = some a)
  let read (i : Nat) := order[i]?.getD 0
  have filter : positions demand a = (List.range demand.length).filter (keep ∘ read) := by
    apply List.filter_congr
    intro i hi
    have atRank := List.getElem?_eq_getElem (List.mem_range.mp hi)
    simp only [keep,read,Function.comp_apply,h.1.hit atRank,List.getElem?_toArray,atRank]
  rw [filter,←List.filter_map]
  have same : (List.range demand.length).map read = order := restore h.1.length_eq
  rw [same]
  simpa only [positions,List.getElem?_toArray] using h.2.filter keep

theorem assigned_iff [DecidableEq α] : Assigned supply demand order ↔
    order.length = demand.length ∧ ∀ a ∈ supply ++ demand,
      powerSum ((positions demand a).map (fun j => order[j]?.getD 0)) = mask (positions supply a) ∧
      (positions demand a).length = (positions supply a).length := by
  constructor
  · intro h
    refine ⟨h.1.length_eq,fun a _ => ?_⟩
    simpa only [List.length_map] using
      (permutation (positions_nodup supply a)).mpr (h.class_perm a)
  · rintro ⟨len,checks⟩
    exact assigned len (fun a ha => (permutation (positions_nodup supply a)).mp
      (by simpa only [List.length_map] using checks a ha))

-- A sparse footprint can be shared across additive alternatives. Each
-- arm must independently certify its weight and occurrence count.
theorem footprint {ranks : List Nat} {f} (nd : ranks.Nodup)
    (ok : Cert f ⟨mask ranks,ranks.length⟩) :
    Footprint.Uses f (fun i => ranks.count i) := by
  obtain ⟨total,seen⟩ := sparse nd
  rw [mask_eq nd] at ok
  rw [← funext seen]
  exact ok.tight total

theorem additive {ranks : List Nat} {f g} (nd : ranks.Nodup)
    (left : Cert f ⟨mask ranks,ranks.length⟩) (right : Cert g ⟨mask ranks,ranks.length⟩) :
    Footprint.Uses (.alt f g) (fun i => ranks.count i) :=
  footprint nd (.alt left right)

-- Repeated labels retain their original ranks, including the highest
-- address in a 256-bit opening.
#guard positions [2,1,2,1,2] 2 == [0,2,4]
#guard mask [0,9,255] == 2^255 + 2^9 + 1
#guard !(mask [0,9,255]).testBit 1
#guard (mask [0,9,255]).testBit 255

-- A carry can preserve the weight when the number of reads changes.
example : powerSum [0,0,4] = mask [1,4] ∧ ¬ [0,0,4].Perm [1,4] := by decide

-- A permutation of all ranks can still assign the wrong labels.
example : Assigned [7,4,7] [7,7,4] [2,0,1] := by rw [assigned_iff]; decide
example : ¬ Assigned [7,4,7] [7,7,4] [0,1,2] := by rw [assigned_iff]; decide
example : ¬ Assigned [7,4,7] [7,7,4] [2,2,1] := by rw [assigned_iff]; decide

-- Different read orders can consume exactly the same sparse slots.
example : Footprint.Uses
    (.alt (.seq (.read 0) (.read 3)) (.seq (.read 3) (.read 0)))
    (fun i => [0,3].count i) :=
  additive (by decide : [0,3].Nodup)
    (.seq (.read 0) (.read 3)) (.seq (.read 3) (.read 0))

-- Pooling the sums would accept two invalid alternatives. Each arm
-- reads its own rank twice and ignores the other one.
example : powerSum [0,0] + powerSum [3,3] = 2 * mask [0,3] ∧
    ¬ [0,0].Perm [0,3] ∧ ¬ [3,3].Perm [0,3] := by decide

#print axioms matches_iff
#print axioms Matches.bind
#print axioms bind_iff
#print axioms powerSum_succ
#print axioms weight
#print axioms lookup
#print axioms no_carry
#print axioms permutation
#print axioms total_positions
#print axioms assigned
#print axioms assigned_iff
#print axioms additive
end No.Permutation
