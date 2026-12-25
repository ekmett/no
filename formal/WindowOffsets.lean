import Std

/- Preserve the original position order when rebasing an interval
   with holes. Only the distances stored as offsets need to fit. -/
namespace No.WindowOffsets

-- One representative per adjacent run, shared with the residue scan.
def heads {α : Type} [DecidableEq α] (prior : Option α) : List α → List α
  | [] => []
  | w::ws =>
    let rest := heads (some w) ws
    if prior = some w then rest else w::rest

theorem heads_mem {α : Type} [DecidableEq α] (x : α) (ws : List α) (prior : Option α) :
    (prior = some x ∨ x ∈ heads prior ws) ↔ (prior = some x ∨ x ∈ ws) := by
  induction ws generalizing prior with
  | nil => simp [heads]
  | cons w ws ih =>
    have next := ih (some w)
    simp only [heads,List.mem_cons]
    split <;> grind

private theorem heads_order {xs : List Nat} (sorted : xs.Pairwise (· ≤ ·))
    (prior : Option Nat) (bound : ∀ i ∈ prior, ∀ x ∈ xs, i ≤ x) :
    (heads prior xs).Pairwise (· < ·) ∧ ∀ i ∈ prior, ∀ x ∈ heads prior xs, i < x := by
  induction xs generalizing prior with
  | nil => simp [heads]
  | cons x xs ih =>
    obtain ⟨lower,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨strict,after⟩ := ih rest (some x) (by simpa)
    rw [heads]
    split
    · next same => exact ⟨strict,same.symm ▸ after⟩
    · next diff =>
      refine ⟨List.pairwise_cons.mpr ⟨after x rfl,strict⟩,?_⟩
      intro i hit y chosen
      have lo := bound i hit x List.mem_cons_self
      have early : i < x := by
        have ne : i ≠ x := fun eq => diff (eq ▸ hit)
        omega
      rcases List.mem_cons.mp chosen with rfl|later
      · exact early
      · exact Nat.lt_trans early (after x rfl _ later)

private def le (x y : Nat) := decide (x ≤ y)

def sorted (xs : List Nat) := heads none (xs.mergeSort le)

theorem member (xs : List Nat) (i : Nat) : i ∈ sorted xs ↔ i ∈ xs := by
  simpa [sorted,(List.mergeSort_perm xs le).mem_iff] using heads_mem i (xs.mergeSort le) none

theorem ordered (xs : List Nat) : (sorted xs).Pairwise (· < ·) := by
  have ordered : (xs.mergeSort le).Pairwise (· ≤ ·) := by
    simpa [le] using List.sorted_mergeSort (le:=le)
      (fun a b c => by simp [le];omega) (fun a b => by simp [le];omega) xs
  exact (heads_order ordered none (by simp)).1

-- Append the half-open gap before each hole, then the inclusive tail.
private def fill (high : Nat) : Nat → List Nat → List Nat
  | next, [] => List.range' next (high+1-next)
  | next, hole::holes => List.range' next (hole-next) ++ fill high (hole+1) holes

def offsets (high : Nat) (holes : List Nat) := fill high 0 holes

def Ready (high : Nat) (holes : List Nat) :=
  holes.Pairwise (· < ·) ∧ ∀ i ∈ holes, i ≤ high

private theorem filled {high next : Nat} {holes : List Nat}
    (ok : Ready high holes) (before : next ≤ high+1) (after : ∀ i ∈ holes, next ≤ i) :
    let result := fill high next holes
    result.length + holes.length = high + 1 - next ∧
      result.Pairwise (· < ·) ∧
      ∀ i, i ∈ result ↔ next ≤ i ∧ i ≤ high ∧ i ∉ holes := by
  induction holes generalizing next with
  | nil =>
    simp only [fill,List.length_range',List.length_nil,Nat.add_zero,true_and]
    refine ⟨List.pairwise_lt_range' 1,fun i => ?_⟩
    simp;omega
  | cons h hs ih =>
    obtain ⟨later,rest⟩ := List.pairwise_cons.mp ok.1
    have cap := ok.2 _ List.mem_cons_self
    have low := after _ List.mem_cons_self
    obtain ⟨len,order,inside⟩ := ih (next:=h+1) ⟨rest,fun i hit => ok.2 i (List.mem_cons_of_mem _ hit)⟩
      (by omega) (fun i hit => later _ hit)
    dsimp only [fill]
    refine ⟨by simp only [List.length_append,List.length_cons,List.length_range'];omega,?_,?_⟩
    · refine List.pairwise_append.mpr ⟨List.pairwise_lt_range' 1,order,?_⟩
      intro i before j after
      rw [List.mem_range'_1] at before
      rw [inside] at after
      omega
    · intro i
      have skip : i ∈ hs → h < i := later i
      rw [List.mem_append,List.mem_range'_1,inside,List.mem_cons]
      grind

theorem offsets_ok {high : Nat} {holes : List Nat} (ready : Ready high holes) :
    (offsets high holes).length + holes.length = high+1 ∧
    (offsets high holes).Pairwise (· < ·) ∧
    ∀ i, i ∈ offsets high holes ↔ i ≤ high ∧ i ∉ holes := by
  simpa only [offsets,Nat.sub_zero,Nat.zero_le,true_and] using
    filled (next:=0) ready (Nat.zero_le _) (fun _ _ => Nat.zero_le _)

def values (base : Int) (high : Nat) (holes : List Nat) :=
  (offsets high holes).map fun (i : Nat) => base + i

variable {base next : Int} {high limit shift : Nat} {holes more : List Nat}

theorem contains (ok : Ready high holes) (base x : Int) :
    x ∈ values base high holes ↔
      base ≤ x ∧ x ≤ base + high ∧ (x-base).toNat ∉ holes := by
  rw [values,List.mem_map]
  constructor
  · rintro ⟨i,hit,rfl⟩
    obtain ⟨bound,free⟩ := (offsets_ok ok).2.2 i |>.mp hit
    rw [show (base + i - base).toNat = i by omega]
    exact ⟨by omega,by omega,free⟩
  · rintro ⟨low,up,free⟩
    exact ⟨(x-base).toNat,((offsets_ok ok).2.2 _).mpr ⟨by omega,free⟩,by omega⟩

theorem increasing (ok : Ready high holes) (base : Int) :
    (values base high holes).Pairwise (· < ·) :=
  List.pairwise_map.mpr ((offsets_ok ok).2.1.imp (fun lt => by omega))

-- Checked subtraction drops points to the left before clipping to
-- the new upper endpoint. A repeated old or newly mapped hole is one
-- missing coordinate, never an additional decrement in the count.
private def move (shift limit i : Nat) : Option Nat :=
  if shift ≤ i then
    let y := i - shift
    if y ≤ limit then some y else none
  else none

def rebase (shift limit : Nat) (holes more : List Nat) :=
  sorted (more ++ holes.filterMap (move shift limit))

theorem rebased (shift : Nat) (holes : List Nat) (ok : Ready limit more) :
    Ready limit (rebase shift limit holes more) := by
  refine ⟨ordered _,?_⟩
  intro i hit
  rw [rebase,member,List.mem_append] at hit
  rcases hit with fresh|old
  · exact ok.2 _ fresh
  obtain ⟨x,_,moved⟩ := List.mem_filterMap.mp old
  unfold move at moved
  split at moved <;> try contradiction
  dsimp only at moved
  split at moved <;> first | contradiction | cases moved;assumption

private theorem marked (shift : Nat) (holes more : List Nat) {i : Nat} (fits : i ≤ limit) :
    i ∈ rebase shift limit holes more ↔ i ∈ more ∨ shift+i ∈ holes := by
  rw [rebase,member,List.mem_append,List.mem_filterMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨x,old,step⟩
    unfold move at step
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rw [show shift+i=x by cases step;omega]
    exact old
  · intro old
    exact ⟨_,old,by simp [move,fits]⟩

theorem filtered (prior : Ready high holes) (fresh : Ready limit more) (origin : next = base+shift)
    (keep : Int → Bool) (inside : ∀ x, x ∈ values next limit more ↔
      base ≤ x ∧ x ≤ base+high ∧ keep x) :
    values next limit (rebase shift limit holes more) = (values base high holes).filter keep := by
  have left := increasing (rebased shift holes fresh) next
  have right := (increasing prior base).filter keep
  apply List.Perm.eq_of_sorted (fun _ _ _ _ h g => (Int.lt_asymm h g).elim) left right
  apply List.perm_iff_count.mpr
  intro x
  have exact : x ∈ values next limit (rebase shift limit holes more) ↔
      x ∈ (values base high holes).filter keep := by
    rw [List.mem_filter,contains prior,contains (rebased shift holes fresh)]
    have applies := inside x
    rw [contains fresh] at applies
    by_cases bounded : next ≤ x ∧ x ≤ next + limit
    · rw [marked shift holes more (by omega : (x-next).toNat ≤ limit),
        show shift + (x-next).toNat = (x-base).toNat by omega]
      grind
    · grind
  have nd {xs : List Int} (order : xs.Pairwise (· < ·)) : xs.Nodup :=
    order.imp (fun lt => Int.ne_of_lt lt)
  rw [List.Nodup.count (nd left),List.Nodup.count (nd right)]
  split <;> split <;> grind

#print axioms heads_mem
#print axioms ordered
#print axioms member
#print axioms offsets_ok
#print axioms contains
#print axioms rebased
#print axioms filtered
end No.WindowOffsets
