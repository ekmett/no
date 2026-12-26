import LaneSupport
import JointOpening

/- Allocate lane randomness from the public byte layout and reserve
   length only. The calculation never tests the contents of a word. -/
namespace No.SupportOpening
open PaddingMask LaneSupport
variable {p : Rows} {d h i : Nat}

def live (p : Rows) :=
  (List.range p.plan.slots.length).filter fun i => p.blockSize i != 0

theorem live_retained (P : Record.Plan) (c : RetainedRecord.Profile P) :
    live (.retained P c) =
      (RetainedRecord.idsFor P c.allow).filter (fun i => c.bytes i != 0) := by
  let slots := Boundary.mask P.slots (AffinePartition.definitions P c.allow)
  have len : slots.length = P.slots.length := by simp [slots,Boundary.mask]
  let keep := fun i : Nat => slots[i]? == some none
  change (List.range P.slots.length).filter _ =
    ((List.range slots.length).filter keep).filter _
  rw [len,List.filter_filter]
  apply List.filter_congr
  intro i hi
  have key : i ∈ RetainedRecord.idsFor P c.allow ↔ keep i := by
    change i ∈ (List.range slots.length).filter keep ↔ _
    simp [len,hi]
  simp only [Rows.blockSize,Rows.retained,key]
  cases keep i <;> simp

-- The first quarter uses original slot IDs. The other three always
-- include every reserve position in X, then Y, then Z order.
def addresses (p : Rows) (d h : Nat) :=
  let n := 2^d
  live p ++ List.range' n h ++ List.range' (2*n) h ++ List.range' (3*n) h

theorem address_iff : i ∈ addresses p d h ↔
    (i < p.plan.slots.length ∧ p.blockSize i ≠ 0) ∨
    (2^d ≤ i ∧ i < 2^d+h) ∨ (2*2^d ≤ i ∧ i < 2*2^d+h) ∨
    (3*2^d ≤ i ∧ i < 3*2^d+h) := by
  simp [addresses,live]

theorem ordered (fits : p.plan.slots.length ≤ 2^d) (room : h ≤ 2^d) :
    (addresses p d h).Pairwise (· < ·) := by
  simp only [addresses,List.pairwise_append]
  refine ⟨⟨⟨List.pairwise_lt_range.filter _,List.pairwise_lt_range' 1,?_⟩,
    List.pairwise_lt_range' 1,?_⟩,List.pairwise_lt_range' 1,?_⟩
  all_goals
    intro i hi j hj
    simp only [List.mem_append,live,List.mem_filter,List.mem_range,List.mem_range'_1] at hi hj
    omega

def shape (p : Rows) (d h : Nat) (fits : p.plan.slots.length ≤ 2^d) (room : h ≤ 2^d) :
    Shape (d+2) where
  positions := addresses p d h
  inside := by
    intro i hi
    rw [Nat.pow_add]
    rw [address_iff] at hi
    omega
  once := (ordered fits room).imp Nat.ne_of_lt

theorem count (p : Rows) (d h : Nat) :
    (addresses p d h).length = (live p).length + 3*h := by
  simp only [addresses,List.length_append,List.length_range']
  omega

-- This counts independent field coordinates, including the original
-- three reserve columns, before the separate polynomial mask.
def draws (p : Rows) (h : Nat) := (live p).length + 6*h

theorem draws_eq (p : Rows) (d h : Nat) :
    3*h + (addresses p d h).length = draws p h := by
  rw [count,draws]
  omega

theorem no_more (fits : p.plan.slots.length ≤ 2^d) (room : h ≤ 2^d) :
    draws p h ≤ 3*h + 4*2^d := by
  have small : (live p).length ≤ p.plan.slots.length :=
    Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  unfold draws
  omega

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {q : Nat}
  (s : Schedule F) {u : F}

def support (layout : PublicOpening.Layout s p d u) :=
  shape p d s.reserve.length layout.slots layout.reserve

theorem supported (layout : PublicOpening.Layout s p d u)
    (r : p.Witness) (e : Air.Encoding F q) (coins : s.Coins) :
    Supported (support s layout) (PublicOpening.data s p e.cast d r.block coins) := by
  intro i miss
  change i.val ∉ addresses p d s.reserve.length at miss
  rw [address_iff] at miss
  let n := 2^d
  let reserve := fun (j : Column) (k : Nat) => (s.reserve[k]?.map (s.noise coins j)).getD 0
  have pad (j : Column) (k : Nat) (outside : s.reserve.length ≤ k) :
      reserve j k = 0 := by simp [reserve,List.getElem?_eq_none outside]
  change (if i.val < 2*n then
    if i.val < n then e.cast (Encoding.decode (r.block i.val)) else reserve .x (i.val-n)
    else if i.val-2*n < n then reserve .y (i.val-2*n) else reserve .z (i.val-2*n-n)) = 0
  dsimp only [n] at *
  split
  · split
    · have empty : r.block i.val = [] := by
        by_cases hi : p.plan.slots.length ≤ i.val
        · exact r.block_out hi
        · have zero : p.blockSize i.val = 0 := by omega
          rw [Rows.Witness.block,zero]; rfl
      rw [empty,Encoding.decode,WireOpening.zero_cast]
    · exact pad _ _ (by omega)
  · split <;> exact pad _ _ (by omega)

theorem uniform (layout : PublicOpening.Layout s p d u)
    (r : p.Witness) (e : Air.Encoding F q) (c : s.Coins) (a b x : F) (nz : x ≠ 0)
    (tail : List F) (len : tail.length = d+2)
    (all : List (Coins F (support s layout))) (once : all.Nodup) (full : ∀ R, R ∈ all) :
    let reply := MaskedWire.respond s r e.cast c u
    (all.map fun R => PublicOpening.transcript (PublicOpening.data s p e.cast d r.block c)
      (extend (support s layout) R) (PublicOpening.coefficients s p e.cast d u a b) (x::tail)).Perm
    (all.map fun U => PublicOpening.simulate s p e.cast d u reply a b x tail
      (extend (support s layout) U)) := by
  have perm := LaneSupport.uniform _ (supported s layout r e c)
    (PublicOpening.coefficients s p e.cast d u a b) nz tail len all once full
  rw [PublicOpening.combined s layout r e c] at perm
  have proofs := perm.map (fun v => PublicOpening.Proof.mk v.2.2.1 v.2.2.2)
  rw [List.map_map,List.map_map] at proofs
  exact proofs

private theorem group {A B : Type} (rows : List A) {left right : A → List B}
    (perm : ∀ a, (left a).Perm (right a)) :
    (rows.flatMap left).Perm (rows.flatMap right) := by
  induction rows with
  | nil => exact .nil
  | cons a _ ih => exact (perm a).append ih

-- Retain all of the original trace reserves and polynomial masks.
-- The smaller independent lane product must still occur once in full
-- conditional on each choice of those two sources of randomness.
theorem joint {ks xs weights : List F} (layout : PublicOpening.Layout s p d u)
    (r : p.Witness) (e : Air.Encoding F q) (opening : s.points = u::ks)
    (honest : Record.check p.plan r.inputs = true) (dom : Extraction.Domain s.n xs)
    (outside : ∀ z ∈ xs, z ≠ u) (width : weights.length = 16)
    (ask : MaskedView.Ask F) (steps : Nat) (a b x : F) (nz : x ≠ 0)
    (tail : List F) (len : tail.length = d+2)
    (reserves : List s.Coins) (distinct : reserves.Nodup) (each : ∀ c, c ∈ reserves)
    (masks : List (MaskedView.Space s.n xs)) (unique : masks.Nodup) (every : ∀ m, m ∈ masks)
    (all : List (Coins F (support s layout))) (once : all.Nodup) (full : ∀ R, R ∈ all)
    (lanes : s.Coins → MaskedView.Space s.n xs → List (Coins F (support s layout)))
    (fresh : ∀ c m, (lanes c m).Perm all) :
    (reserves.flatMap fun c => masks.flatMap fun m =>
      (lanes c m).map fun R => JointOpening.real s r e xs u weights ask steps d a b x tail
        c m (extend (support s layout) R)).Perm
    (masks.flatMap fun v => reserves.flatMap fun c =>
      all.map fun U => JointOpening.appendProof s p e.cast u d a b x tail
        (MaskedView.simulate s e p xs u weights ask steps v c) (extend (support s layout) U)) := by
  have views := MaskedView.uniform s r e layout.valid opening layout.order honest dom
    outside width ask steps reserves distinct each masks unique every
  have lifted := views.flatMap_right (fun v => all.map fun U =>
    JointOpening.appendProof s p e.cast u d a b x tail v (extend (support s layout) U))
  simp only [List.flatMap_assoc,List.flatMap_map] at lifted
  apply List.Perm.trans _ lifted
  apply group
  intro c
  apply group
  intro m
  apply List.Perm.trans ((fresh c m).map _)
  have proof := (uniform s layout r e c a b x nz tail len all once full).map fun proof =>
    (MaskedView.actual s r e xs u weights ask steps c m,
      PublicOpening.visible s p e.cast u (MaskedWire.respond s r e.cast c u) proof)
  simp only [List.map_map,Function.comp_def] at proof
  unfold JointOpening.appendProof
  simp only [JointOpening.first_eq s r e opening]
  exact proof

-- Two retained zero-width words and one literal precede a nonempty
-- word. Even if the latter encodes zero, its lane still gets a draw.
#guard
  let P : Record.Plan := ⟨16,[none,some 0,none,none],[.mul 0 0 2,.le 0 1]⟩
  let c := RetainedRecord.Profile.honest P
  let p := Rows.retained P c
  RetainedRecord.idsFor P c.allow == [0,2,3] && live p == [3] &&
    addresses p 2 2 == [3,4,5,8,9,12,13] && draws p 2 == 13

#print axioms live_retained
#print axioms ordered
#print axioms count
#print axioms draws_eq
#print axioms no_more
#print axioms supported
#print axioms uniform
#print axioms joint
end No.SupportOpening
