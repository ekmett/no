import MixedTransitions
import SingleWidth
import MultiWidth

/- Bounds for a mixed inventory use actual domain widths. A label need
   not occur at every state. Compaction can change both the space and
   the labels, so only the selected inventory enters these estimates. -/
namespace No.MixedTransitions.Inventory
set_option autoImplicit false
open EventText.ModuleSource (Source)
open EventText.ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate)
open MixedSource (Request)
open UnitFlow (Edge)
open ObservationHorizon (inputs outputs)

variable {src : Source} {q : Request src} {c : Certificate q.assembly} {a : Assembly}

private theorem block_count (bs : List (Enum a)) (distinct : (bs.map Enum.atom).Nodup)
    (k : Nat) :
    let n := ((bs.flatMap Enum.cells).map Prod.fst).count k
    n = 0 ∨ n ∈ bs.map (fun b => b.data.ctors.length) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    have row : (b.cells.map Prod.fst).count k = if b.atom = k then b.data.ctors.length else 0 := by
      simp [Enum.cells,List.map_map,Function.comp_def,List.map_const',List.count_replicate]
    simp only [List.flatMap_cons,List.map_append,List.count_append,row,List.map_cons,List.mem_cons]
    split
    · next eq =>
      have miss : k ∉ (bs.flatMap Enum.cells).map Prod.fst := by
        intro hit
        obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hit
        obtain ⟨b',where',cell⟩ := List.mem_flatMap.mp mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp cell
        exact distinct.1 (List.mem_map.mpr ⟨b',where',eq.symm⟩)
      simp [List.count_eq_zero_of_not_mem miss]
    · simpa using (ih distinct.2).imp_right (fun mem => Or.inr mem :
          _ → _ = b.data.ctors.length ∨ _)

private theorem bucket (s : Space a) (k : Nat) :
    let vs := (sources s)[k]?.getD []
    (vs.map Prod.snd).Nodup ∧ (vs.length = 0 ∨ vs.length ∈ s.widths) := by
  rw [sources,Grouped.lookup]
  constructor
  · apply List.Nodup.sublist (List.Sublist.map _ List.filter_sublist)
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' ..
  · have size : (s.cells.toList.zipIdx.filter fun x => x.1.1 == k).length =
        (s.cells.toList.map Prod.fst).count k := by
      rw [List.count_eq_length_filter,List.filter_map,List.length_map]
      conv => rhs; rw [← List.zipIdx_map_fst 0 s.cells.toList,List.filter_map,List.length_map]
      rfl
    rw [size,s.exact]
    exact block_count _ s.sorts k

-- Count one domain per nonempty group. Each group contributes at
-- most one transition at a given source, even for parallel actions.
private theorem counts (inv : Inventory q c) :
    ∃ ds : List Nat, ds.length ≤ inv.table.ids.length ∧ ds.sum = inv.edges.length ∧
      (∀ w ∈ ds, w ∈ inv.space.widths ∧ 0 < w) ∧
      ∀ i, (inv.edges.map Edge.src).count i ≤ ds.length := by
  have len := congrArg List.length inv.keys
  have keys := congrArg (List.map Prod.fst) inv.keys
  simp only [List.length_map] at len
  simp only [List.map_map,Function.comp_def] at keys
  rw [len,keys]
  unfold required
  dsimp only
  generalize inv.table.ids = js
  induction js with
  | nil => exact ⟨[],by simp⟩
  | cons j js ih =>
    obtain ⟨ds,le,eq,dom,fan⟩ := ih
    let vs := (sources inv.space)[(inv.table.get j).dom]?.getD []
    have b := bucket inv.space (inv.table.get j).dom
    change (vs.map Prod.snd).Nodup ∧ (vs.length = 0 ∨ vs.length ∈ inv.space.widths) at b
    rw [List.flatMap_cons,List.length_cons,List.length_append,List.length_map]
    by_cases empty : vs.length = 0
    · refine ⟨ds,by omega,?_,dom,?_⟩
      · unfold vs at empty
        rw [empty,Nat.zero_add,eq]
      · have gone := List.length_eq_zero_iff.mp empty
        unfold vs at gone
        simpa [gone] using fan
    refine ⟨vs.length :: ds,by simpa,by simp [vs,eq],?_,?_⟩
    · intro w mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨b.2.resolve_left empty,Nat.pos_of_ne_zero empty⟩
      · exact dom _ later
    · intro i
      rw [List.map_append,List.count_append,List.map_map,List.length_cons]
      have one : (vs.map Prod.snd).count i ≤ 1 := by rw [b.1.count]; split <;> decide
      exact Nat.le_trans (Nat.add_le_add one (fan i)) (by omega)

private theorem populated {n H labels ps f} (inv : Inventory q c)
    (placed : SyncPath.Multi n H ps inv.edges labels f) : inv.edges ≠ [] := by
  intro empty
  obtain ⟨_,_,_,l,ls,_,hit,_⟩ := placed
  cases ps with
  | nil => simp [SyncPath.buildLanes] at hit
  | cons => simp [SyncPath.buildLanes,PathTape.buildLane,empty,guard,failure] at hit

theorem geometry (inv : Inventory q c) {f : PathTape.FormBlock}
    (built : SyncPath.buildForm inv.space.n inv.horizon inv.points inv.edges inv.table.ids 0 = some f) :
    ∃ B D, SyncPath.Geometry f B D ∧ B+7+D+1 ≤ 253 := by
  rcases SyncPath.built built with ⟨_,_,_,s⟩|m
  · exact SyncPath.partial_single s
  obtain ⟨ds,le,eq,dom,fanSrc⟩ := counts inv
  have someDom : ds ≠ [] := by
    intro emp
    exact populated inv m (List.length_eq_zero_iff.mp (by rw [← eq,emp]; rfl))
  let ws := inv.space.widths
  let d := (inputs ws.sum inv.points).length
  have pos : 1 ≤ d := by
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
    have endpt : z.1 < ws.sum := by unfold ws; rw [Space.size]; exact (inv.endpoints z hz).1
    exact List.length_pos_of_mem (ObservationHorizon.mem_inputs.mpr
      ⟨endpt,List.mem_map_of_mem hz⟩)
  have states : d ≤ ws.sum :=
    Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  have fit : SyncPath.capacity ws.sum inv.horizon inv.points.eraseDups.length ds.sum ds.length
      ≤ 4096 := by
    unfold ws
    rw [Space.size,eq]
    have scaled := Nat.mul_le_mul_right (1+inv.points.eraseDups.length*(inv.space.n-2))
      (Nat.mul_le_mul_left inv.horizon le)
    have h := m.2.1
    unfold SyncPath.capacity at h ⊢
    omega
  obtain ⟨D,depth,Dsrc,Ds,small⟩ := SyncPath.multi_width pos
    (ObservationHorizon.distinct_le ws.sum inv.points) states
    (Nat.min_le_left d (outputs inv.points).size)
    (ObservationHorizon.boundedSorted_iff.mp inv.bounded).2.2
    (SyncPath.positive built) m.1 someDom dom fit
  rw [eq] at Ds
  have fan (side : Edge → Nat) (j : Nat) : (inv.edges.map side).count j ≤ 2^D :=
    Nat.le_trans (List.count_le_length ..) (by rw [List.length_map]; exact Ds)
  exact ⟨_,_,m.geometry depth (fun j => Nat.le_trans (Nat.add_le_add_right (fanSrc j) 1) Dsrc)
    (fan _) (fan _),small⟩

#print axioms geometry
end No.MixedTransitions.Inventory
