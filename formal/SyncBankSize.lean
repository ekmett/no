import SyncPath

namespace No.SyncPath
open UnitFlow (Edge)
open PathTape (Lane)
set_option autoImplicit false

private def scratch (bs : List (List Nat)) := (bs.map fun a => a.length - 2).sum

-- Each group has one shared target. Its row costs are independent of
-- that target's index.
private theorem rowCost (gs : Marginal.Banks) :
    UnitFlow.cost (Marginal.rows gs) = (gs.map scratch).sum := by
  unfold Marginal.rows UnitFlow.cost
  generalize 0 = i
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.zipIdx_cons,List.flatMap_cons,List.map_append,List.sum_append_nat,
      List.map_map,Function.comp_def,List.map_cons,List.sum_cons]
    exact congrArg (_ + ·) (ih _)

variable {n H : Nat} {rows : List Edge} {points : Points} {i : Nat} {ls : List Lane}

private theorem groupCost (lanes : buildLanes n H rows points i = some ls)
    {k : Nat} (real : k < H) (j : Nat) :
    scratch (ls.map fun l => l.bank k j) = points.length * ((rows.map Edge.label).count j - 2) := by
  induction points generalizing i ls with
  | nil => cases lanes; simp [scratch]
  | cons p ps ih =>
    simp [buildLanes,Option.bind_eq_some_iff] at lanes
    obtain ⟨l,first,ls,later,rfl⟩ := lanes
    rw [List.map_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    unfold scratch at *
    rw [List.map_cons,List.sum_cons,PathTape.bank_length_eq first real,ih later]

private theorem layerCost (lanes : buildLanes n H rows points i = some ls)
    {k : Nat} (real : k < H) (labels : List Nat) :
    ((labels.map fun j => ls.map fun l => l.bank k j).map scratch).sum =
      points.length * (labels.map (fun j => (rows.map Edge.label).count j - 2)).sum := by
  induction labels with
  | nil => simp
  | cons j labels ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,
      groupCost lanes real,ih]

/-- Each layer has one target per label and the same scratch cost per lane.
    Only real edges enter the bank, even at layers with stop indicators. -/
theorem bankSlots {labels : List Nat} {b : Marginal.Block}
    (lanes : buildLanes n H rows points i = some ls)
    (made : Marginal.build (banks H labels ls) (slots ls).length = some b) :
    b.slots.length = H * (labels.length + points.length *
      (labels.map (fun j => (rows.map Edge.label).count j - 2)).sum) := by
  have size := (Marginal.emitted made).2.1
  rw [Nat.add_assoc,rowCost] at size
  rw [Nat.add_left_cancel size,banks]
  generalize hs : List.range H = ks
  have real : ∀ k ∈ ks, k < H := by rw [← hs]; simp
  rw [← List.length_range (n:=H),hs]
  clear hs
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp real
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.map_append,
      List.sum_append_nat,layerCost lanes here,List.length_cons,Nat.succ_mul]
    have := ih later
    omega

#print axioms PathTape.bank_length_eq
#print axioms bankSlots
end No.SyncPath
