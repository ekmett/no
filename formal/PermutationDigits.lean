import ChoiceTape

/- At each demand, enumerate the remaining matching supply positions
   in their original order. The suffix of the demand list fixes each
   radix independently of the preceding digits. -/
namespace No.Permutation.Digits
set_option autoImplicit false
open ChoiceTape (Within)

variable {α : Type} [DecidableEq α] {supply demand : List α} {js ds : List Nat}

def bases : List α → List Nat
  | [] => []
  | a::rest => (rest.count a + 1) :: bases rest

private def available (table : Array α) (live : List Nat) (a : α) :=
  live.filter fun j => decide (table[j]? = some a)

private def read (table : Array α) : List Nat → List α → List Nat → List Nat
  | live,a::rest,d::ds =>
    let j := ((available table live a)[d]?).getD 0
    j :: read table (live.erase j) rest ds
  | _,_,_ => []

private def write (table : Array α) : List Nat → List α → List Nat → List Nat
  | live,a::rest,j::js =>
    ((available table live a).idxOf? j).getD 0 :: write table (live.erase j) rest js
  | _,_,_ => []

def unrank (supply demand : List α) (digits : List Nat) :=
  read supply.toArray (List.range supply.length) demand digits

def rank (supply demand : List α) (order : List Nat) :=
  write supply.toArray (List.range supply.length) demand order

theorem bounds (demand : List α) :
    (bases demand).length = demand.length ∧ ∀ n ∈ bases demand, 0 < n ∧ n ≤ demand.length := by
  induction demand with
  | nil => simp [bases]
  | cons a rest ih =>
    refine ⟨by simp [bases,ih.1],?_⟩
    intro n h
    rcases List.mem_cons.mp h with rfl|mem
    · exact ⟨Nat.zero_lt_succ _,Nat.succ_le_succ List.count_le_length⟩
    · obtain ⟨pos,le⟩ := ih.2 _ mem
      exact ⟨pos,Nat.le_succ_of_le le⟩

variable {live : List Nat} {a : α}

private def Balance (supply demand : List α) (live : List Nat) :=
  (live.map (fun j => supply[j]?)).Perm (demand.map some)

private theorem width (ok : Balance supply (a::demand) live) :
    (available supply.toArray live a).length = demand.count a + 1 := by
  have eq := (List.Perm.filter (fun x => decide (x = some a)) ok).length_eq
  rw [← List.count_cons_self,List.count_eq_length_filter]
  simpa only [List.filter_map,Function.comp_def,List.length_map,available,List.getElem?_toArray,
    Option.some.injEq] using eq

private theorem write_ok (matchesRow : Matches supply demand js) (perm : js.Perm live)
    (unique : live.Nodup) :
    Within (bases demand) (write supply.toArray live demand js) ∧
    read supply.toArray live demand (write supply.toArray live demand js) = js := by
  induction matchesRow generalizing live with
  | nil => exact ⟨.nil,rfl⟩
  | @cons j a rest tail hit matchesRest ih =>
    have mem := perm.subset List.mem_cons_self
    have many : Balance supply (a::rest) live := by
      unfold Balance
      have h := perm.symm.map (fun i => supply[i]?)
      rwa [matches_iff.mp (.cons hit matchesRest)] at h
    have good : j ∈ available supply.toArray live a :=
      List.mem_filter.mpr ⟨mem,by simp [hit]⟩
    obtain ⟨d,here⟩ := List.mem_iff_getElem?.mp good
    have digit := ChoiceTape.rank (row := available supply.toArray live a)
      (List.Pairwise.filter _ unique) here
    have h := (List.getElem?_eq_some_iff.mp here).choose
    rw [width many] at h
    have further := (perm.trans (List.perm_cons_erase mem)).cons_inv
    obtain ⟨fit,back⟩ := ih further (unique.erase j)
    rw [write,digit,Option.getD_some,read,here,Option.getD_some,back]
    exact ⟨.cons h fit,rfl⟩

theorem ranked (ok : Assigned supply demand js) :
    Within (bases demand) (rank supply demand js) ∧
    unrank supply demand (rank supply demand js) = js :=
  write_ok ok.1 ok.2 List.nodup_range

private theorem read_ok (same : Balance supply demand live) (unique : live.Nodup)
    (ok : Within (bases demand) ds) :
    let js := read supply.toArray live demand ds
    Matches supply demand js ∧ js.Perm live ∧ write supply.toArray live demand js = ds := by
  induction demand generalizing live ds with
  | nil =>
    cases ok
    have len := List.Perm.length_eq same
    simp at len
    subst live
    exact ⟨.nil,.refl _,rfl⟩
  | cons a rest ih =>
    rw [bases] at ok
    cases ok with
    | @cons d _ _ digits lt more =>
      rw [← width same] at lt
      let j := (available supply.toArray live a)[d]
      have here : (available supply.toArray live a)[d]? = some j := List.getElem?_eq_getElem lt
      obtain ⟨mem,hit⟩ := List.mem_filter.mp (List.mem_of_getElem? here)
      have atSlot : supply[j]? = some a := by simpa using hit
      have moved := List.perm_cons_erase mem
      have balance : Balance supply rest (live.erase j) := by
        have h := (moved.symm.map (fun i => supply[i]?)).trans same
        rw [List.map_cons,atSlot,List.map_cons] at h
        exact h.cons_inv
      obtain ⟨typed,perm,back⟩ := ih balance (unique.erase j) more
      have digit := ChoiceTape.rank (row := available supply.toArray live a)
        (List.Pairwise.filter _ unique) here
      simp only [read,here,Option.getD_some,write,digit,back]
      exact ⟨.cons atSlot typed,(List.Perm.cons _ perm).trans moved.symm,trivial⟩

omit [DecidableEq α] in
private theorem initial : (List.range supply.length).map (fun i => supply[i]?) =
    supply.map some := by
  apply List.ext_getElem (by simp)
  intro i _ h
  simp [List.getElem?_eq_getElem (show i < supply.length by simpa using h)]

theorem unranked (same : supply.Perm demand) (ok : Within (bases demand) ds) :
    Assigned supply demand (unrank supply demand ds) ∧
    rank supply demand (unrank supply demand ds) = ds := by
  have balance : Balance supply demand (List.range supply.length) := by
    rw [Balance,initial]
    exact same.map some
  obtain ⟨typed,perm,back⟩ := read_ok balance List.nodup_range ok
  exact ⟨⟨typed,perm⟩,back⟩

-- A multiset check on the two source lists is enough for admission.
theorem assigned_iff : (∃ js, Assigned supply demand js) ↔ supply.Perm demand := by
  constructor
  · rintro ⟨js,typed,perm⟩
    have h := perm.symm.map (fun i => supply[i]?)
    rw [initial,matches_iff.mp typed] at h
    simpa [List.filterMap_map,Function.comp_def] using h.filterMap id
  intro same
  have zero : Within (bases demand) (ChoiceTape.zeros (bases demand)) := by
    clear same
    induction demand with
    | nil => exact .nil
    | cons a rest ih =>
      rw [bases,ChoiceTape.zeros,List.length_cons,List.replicate_succ]
      exact .cons (Nat.zero_lt_succ _) ih
  exact ⟨_,(unranked same zero).1⟩

-- Selecting the middle 7 leaves supply slots 1 and 4, in that order.
#guard bases [7,3,7,7,3] == [3,2,2,1,1]
#guard unrank [3,7,7,3,7] [7,3,7,7,3] [1,1,0,0,0] == [2,3,1,4,0]
#guard rank [3,7,7,3,7] [7,3,7,7,3] [2,3,1,4,0] == [1,1,0,0,0]
#guard unrank ([] : List Nat) [] [] == []

#print axioms bounds
#print axioms ranked
#print axioms unranked
#print axioms assigned_iff
end No.Permutation.Digits
