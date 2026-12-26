import SimulationBatchRun
import CoverPermutation

/- Independent backgrounds for a fixed list of simulation slots.
   Only the finite law mentions the joint support. The observer uses
   the same indexed cache even when two slots have the same nonce. -/
namespace No.SimulationBatch
set_option autoImplicit false
open Encoding (Bytes)
open SaltedBatch (Key)
open SaltedOracle (Oracle backgrounds background_member background_unique background_length)
open BatchSuite (Overlay)
open BatchHybrid (product)

-- A position can supply its own support. Equal nonces or overlapping
-- supports across positions do not require any special cases.
namespace Position
variable {α : Type} (keys : α → List Key)

def joint (r i : Nat) : List α → List Key
  | [] => []
  | v::vs => (keys v).map (stamp r i) ++ joint r (i+1) vs

def backgroundsAt (r i : Nat) (bg : Oracle) : List α → List Oracle
  | [] => []
  | _::vs => lift r i bg :: backgroundsAt r (i+1) bg vs

noncomputable def slotBackgrounds (vs : List α) :=
  product (vs.map fun v => backgrounds (keys v))

private theorem amounts (r i : Nat) (vs : List α) :
    (backgrounds (joint keys r i vs)).length = (slotBackgrounds keys vs).length := by
  induction vs generalizing i with
  | nil => simp [joint,slotBackgrounds,product,background_length]
  | cons v vs ih =>
    unfold slotBackgrounds at *
    rw [List.map_cons,product,List.length_flatMap]
    simp only [List.length_map,List.map_const',List.sum_replicate_nat,← ih (i+1),
      joint,background_length,List.length_append,Nat.pow_add]

private theorem recorded (r i : Nat) (vs : List α) (bg bg' : Oracle)
    (eq : backgroundsAt r i bg vs = backgroundsAt r i bg' vs) :
    ∀ k ∈ joint keys r i vs, bg k = bg' k := by
  induction vs generalizing i with
  | nil => simp [joint]
  | cons v vs ih =>
    obtain ⟨first,rest⟩ := List.cons.inj eq
    intro k mem
    rcases List.mem_append.mp mem with hit|hit
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hit
      exact congrFun first k
    · exact ih _ rest _ hit

private theorem disjoint {r i j : Nat} {k : Key} (vs : List α)
    (room : i + vs.length ≤ r) (prior : j < i) :
    stamp r j k ∉ joint keys r i vs := by
  induction vs generalizing i with
  | nil => simp [joint]
  | cons v vs ih =>
    rw [List.length_cons] at room
    intro hit
    rcases List.mem_append.mp hit with head|tail
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp head
      have := (stamp_inj (by omega) (by omega) eq).1
      omega
    · exact ih (by omega) (by omega) tail

theorem joint_nodup (r i : Nat) (vs : List α)
    (room : i + vs.length ≤ r) (uniq : ∀ v ∈ vs, (keys v).Nodup) :
    (joint keys r i vs).Nodup := by
  induction vs generalizing i with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    obtain ⟨single,rest⟩ := List.forall_mem_cons.mp uniq
    rw [List.length_cons] at room
    have fit : i+1+vs.length ≤ r := by omega
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (single.imp ?_), ih _ fit rest, ?_⟩
    · exact fun ne eq => ne (stamp_inj (by omega) (by omega) eq).2
    · intro a mem b hit eq
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
      exact disjoint keys vs fit (Nat.lt_succ_self i) (eq.symm ▸ hit)

-- Even for a background defined everywhere, each restriction must be
-- zero outside its own support. No other position can supply that key.
private theorem present (r i : Nat) (vs : List α) (bg : Oracle)
    (room : i + vs.length ≤ r)
    (zero : ∀ j, i ≤ j → j < i + vs.length → ∀ k,
      stamp r j k ∉ joint keys r i vs → bg (stamp r j k) = 0) :
    backgroundsAt r i bg vs ∈ slotBackgrounds keys vs := by
  induction vs generalizing i with
  | nil => exact List.mem_singleton.mpr rfl
  | cons v vs ih =>
    rw [List.length_cons] at room zero
    refine List.mem_flatMap.mpr ⟨lift r i bg,?_,List.mem_map.mpr ⟨_,ih (i+1) (by omega) ?_,rfl⟩⟩
    · apply (background_member ..).mpr
      intro k out
      apply zero i (Nat.le_refl i) (by omega) k
      intro mem
      rcases List.mem_append.mp mem with now|later
      · obtain ⟨_,yes,eq⟩ := List.mem_map.mp now
        exact out ((stamp_inj (by omega) (by omega) eq).2 ▸ yes)
      · exact disjoint keys vs (by omega) (Nat.lt_succ_self i) later
    · intro j lo hi k outside
      apply zero j (by omega) (by omega) k
      intro mem
      obtain ⟨_,_,eq⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_right outside)
      have := (stamp_inj (by omega) (by omega) eq).1
      omega

theorem backgrounds_perm (r i : Nat) (vs : List α)
    (room : i + vs.length ≤ r) (uniq : ∀ v ∈ vs, (keys v).Nodup) :
    ((backgrounds (joint keys r i vs)).map (fun bg => backgroundsAt r i bg vs)).Perm (slotBackgrounds keys vs) := by
  classical
  apply AnswerSupport.perm_of_cover
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (background_unique _ (joint_nodup keys r i vs room uniq))
    intro a b ha hb ne eq
    apply ne
    funext k
    by_cases mem : k ∈ joint keys r i vs
    · exact recorded keys r i vs a b eq k mem
    · exact ((background_member ..).mp ha k mem).trans ((background_member ..).mp hb k mem).symm
  · rw [List.length_map]; exact amounts keys r i vs
  · intro row mem
    obtain ⟨bg,ok,rfl⟩ := List.mem_map.mp mem
    exact present keys r i vs bg room fun _ _ _ _ => (background_member ..).mp ok _

end Position

variable (keys : Bytes → List Key)

def joint (r i : Nat) (vs : List Slot) : List Key :=
  Position.joint (fun v : Slot => keys v.nonce) r i vs

noncomputable def independently : List Slot → List (List Overlay)
  | [] => [[]]
  | v::vs => (backgrounds (keys v.nonce)).flatMap fun o =>
      (independently vs).map (v.layer o :: ·)

def backgroundsAt (r i : Nat) (bg : Oracle) (vs : List Slot) :=
  Position.backgroundsAt r i bg vs

noncomputable def slotBackgrounds (vs : List Slot) :=
  Position.slotBackgrounds (fun v : Slot => keys v.nonce) vs

theorem joint_nodup (r i : Nat) (vs : List Slot)
    (room : i + vs.length ≤ r) (uniq : ∀ v ∈ vs, (keys v.nonce).Nodup) :
    (joint keys r i vs).Nodup :=
  Position.joint_nodup (fun v : Slot => keys v.nonce) r i vs room uniq

theorem backgrounds_perm (r i : Nat) (vs : List Slot)
    (room : i + vs.length ≤ r) (uniq : ∀ v ∈ vs, (keys v.nonce).Nodup) :
    ((backgrounds (joint keys r i vs)).map (fun bg => backgroundsAt r i bg vs)).Perm
      (slotBackgrounds keys vs) :=
  Position.backgrounds_perm (fun v : Slot => keys v.nonce) r i vs room uniq

private theorem included (r i : Nat) (vs : List Slot) (bg : Oracle) :
    List.zipWith Slot.layer vs (backgroundsAt r i bg vs) = layers r i bg vs := by
  unfold backgroundsAt
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih => rw [Position.backgroundsAt,List.zipWith_cons_cons,layers,ih]

private theorem installed (vs : List Slot) :
    (slotBackgrounds keys vs).map (List.zipWith Slot.layer vs) = independently keys vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [independently,← ih]
    simp only [slotBackgrounds,Position.slotBackgrounds,List.map_cons,product,List.map_flatMap,List.map_map,
      Function.comp_def,List.zipWith_cons_cons]

-- Apply the positional product law before installing the overlays.
-- The vector order is unchanged, so lookup still uses the first
-- matching nonce. The empty vector contributes one empty layer list.
theorem layers_perm (r i : Nat) (vs : List Slot)
    (room : i + vs.length ≤ r) (uniq : ∀ v ∈ vs, (keys v.nonce).Nodup) :
    ((backgrounds (joint keys r i vs)).map (fun bg => layers r i bg vs)).Perm
      (independently keys vs) := by
  have h := (backgrounds_perm keys r i vs room uniq).map (List.zipWith Slot.layer vs)
  simpa only [List.map_map,Function.comp_def,included,installed] using h

-- Later slots are unrestricted. In particular, a duplicate nonce
-- cannot supply a missing local word at the first matching position.
theorem first_layer (r i : Nat) (bg : Oracle) (early : List Slot) (v : Slot)
    (rest : List Slot) (fresh : ∀ u ∈ early, u.nonce ≠ v.nonce) :
    BatchSuite.oracleAt v.nonce (layers r i bg (early ++ v::rest)) =
      v.oracle (lift r (i+early.length) bg) := by
  induction early generalizing i with
  | nil => simp [BatchSuite.oracleAt,layers,Slot.layer]
  | cons u early ih =>
    obtain ⟨ne,keep⟩ := List.forall_mem_cons.mp fresh
    simpa only [BatchSuite.oracleAt,List.cons_append,layers,Slot.layer,List.find?_cons,
      decide_eq_false ne,List.length_cons,Nat.add_right_comm i 1,Nat.add_assoc] using ih (i+1) keep

#print axioms joint_nodup
#print axioms backgrounds_perm
#print axioms first_layer
#print axioms layers_perm
end No.SimulationBatch
