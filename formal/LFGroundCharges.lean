import LFGroundOpen
import LFGroundActive

/- Keep all activation addresses below the number of sites. The second
   range accounts for actual uses of linear LF inputs, with repetitions. -/
namespace No.LFRelative.Ground.Open
open Select (Pick)
set_option autoImplicit false

def openLayout (cut : Nat) (ss : Table) : Select.Layout :=
  [[[0]] :: ss.zipIdx.map (fun (s,i) => [i] :: s.arms.map fun a =>
    a.kids ++ (charge cut s.goal a.head).map (ss.length+·))]

def useAt (cut : Nat) (ss : Table) (p : Pick) (i : Nat) :=
  match ss[i]?, decision ss p i with
  | some s,some a => charge cut s.goal a.head
  | _,_ => []

def used (cut : Nat) (ss : Table) (p : Pick) :=
  (List.range ss.length).flatMap (useAt cut ss p)

variable {cut n g : Nat} {rs : List Rule} {level : Heights} {ss : Table} {p : Pick}

-- Filter below the offset to recover the complete activation permutation.
-- Cancelling it preserves multiplicities in the remaining LF reads.
private theorem split_ranges {n m : Nat} {sites reads : List Nat} (inside : ∀ i ∈ sites, i < n) :
    (sites ++ reads.map (n+·)).Perm (List.range (n+m)) ↔
      sites.Perm (List.range n) ∧ reads.Perm (List.range m) := by
  rw [List.range_add]
  refine ⟨fun ok => ?_,fun h => h.1.append (h.2.map (n+·))⟩
  let lo := fun i : Nat => decide (i < n)
  have below : sites.filter lo = sites :=
    List.filter_eq_self.mpr (fun i h => decide_eq_true (inside i h))
  have range : (List.range n).filter lo = List.range n :=
    List.filter_eq_self.mpr (fun _ h => decide_eq_true (List.mem_range.mp h))
  have above (xs : List Nat) : (xs.map (n+·)).filter lo = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact fun h => (Nat.not_lt.mpr (Nat.le_add_right ..)) (of_decide_eq_true h)
  have left := ok.filter lo
  simp only [List.filter_append,below,range,above,List.append_nil] at left
  have right := (List.perm_append_left_iff (List.range n)).mp
    ((left.symm.append_right _).trans ok)
  have values := right.map (· - n)
  simp only [List.map_map,Function.comp_def,Nat.add_sub_cancel_left,List.map_id'] at values
  exact ⟨left,values⟩

private theorem gather (ids : List Nat) (f h : Nat → List Nat) :
    (ids.flatMap fun i => f i ++ h i).Perm (ids.flatMap f ++ ids.flatMap h) := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    exact List.Perm.append_left _ ((ih.append_left _).trans (List.perm_append_comm_assoc ..))

private theorem inside (good : Good rs level g ss) (p : Pick) :
    ∀ i ∈ 0 :: (List.range ss.length).flatMap (pay ss p), i < ss.length := by
  intro i hit
  rcases List.mem_cons.mp hit with rfl|more
  · obtain ⟨_,root,_⟩ := good.root
    exact (List.getElem?_eq_some_iff.mp root).choose
  obtain ⟨j,hj,pays⟩ := List.mem_flatMap.mp more
  unfold pay at pays
  split at pays
  · cases List.mem_singleton.mp pays
    exact List.mem_range.mp hj
  · rename_i a picked
    obtain ⟨_,h,_,_⟩ := decision_child good picked pays
    exact (List.getElem?_eq_some_iff.mp h).choose

private def due (cut : Nat) (ss : Table) (p : Pick) (i : Nat) :=
  pay ss p i ++ (useAt cut ss p i).map (ss.length+·)

private theorem separate (good : Good rs level g ss) :
    (0 :: (List.range ss.length).flatMap (due cut ss p)).Perm (List.range (ss.length+n)) ↔
    (0 :: (List.range ss.length).flatMap (pay ss p)).Perm (List.range ss.length) ∧
    (used cut ss p).Perm (List.range n) := by
  rw [← split_ranges (inside good p),used,List.map_flatMap,List.cons_append]
  have eq := (gather (List.range ss.length) (pay ss p)
    (fun i => (useAt cut ss p i).map (ss.length+·))).cons 0
  exact ⟨eq.symm.trans,eq.trans⟩

/-- Each selector must satisfy the activation and LF usage conditions
    with one and the same pick. -/
theorem open_valid_iff (good : Good rs level g ss) :
    Select.Valid (ss.length+n) (openLayout cut ss) p ↔
    Coherent ss p ∧ (used cut ss p).Perm (List.range n) := by
  let cost := fun (s : Site) (a : Arm) => a.kids ++ (charge cut s.goal a.head).map (ss.length+·)
  have correct (i : Nat) (s : Site) (hit : ss[i]? = some s) :
      due cut ss p i = match decision ss p i with | none => [i] | some a => cost s a := by
    cases d : decision ss p i <;> simp [due,pay,useAt,hit,d,cost]
  rw [← valid_iff good,valid_activation]
  unfold openLayout
  rw [valid_charges cost _ correct,separate good]
  simp only [and_assoc]

/-- If every head is global, the selector layout remains unchanged. -/
theorem closed_layout (noLocals : ∀ s ∈ ss, ∀ a ∈ s.arms, a.head < cut) :
    openLayout cut ss = layout ss := by
  unfold openLayout layout
  congr 2
  apply List.map_congr_left
  rintro ⟨s,i⟩ hit
  have present := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit)
  dsimp only
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [charge,Nat.not_le_of_gt (noLocals s present a ha)]

#print axioms openLayout
#print axioms open_valid_iff
#print axioms closed_layout
end No.LFRelative.Ground.Open
