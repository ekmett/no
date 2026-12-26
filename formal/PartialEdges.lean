import PartialProduct
import UnitFlow

/- Index a deterministic sparse transition table once. An absent key
   remains absent, even when the queried state is its own target. -/
namespace No.PartialProduct
set_option autoImplicit false
open UnitFlow (Edge)
open ObservationHorizon (Samples)
open Std (HashMap)

private def index (rows : List Edge) :=
  HashMap.ofList (rows.map fun e => ((e.src,e.label),e.dst))

private theorem indexed {rows : List Edge}
    (distinct : (rows.map fun e => (e.src,e.label)).Nodup) (i j z : Nat) :
    (index rows)[(i,j)]? = some z ↔ (⟨j,i,z⟩ : Edge) ∈ rows := by
  have present (e : Edge) (mem : e ∈ rows) :
      (index rows)[(e.src,e.label)]? = some e.dst := by
    apply HashMap.getElem?_ofList_of_mem (beq_self_eq_true (e.src,e.label)) _
      (List.mem_map_of_mem (f:=fun u : Edge => ((u.src,u.label),u.dst)) mem)
    simpa only [List.Nodup,List.pairwise_map,beq_eq_false_iff_ne] using distinct
  refine ⟨?_,fun mem => present _ mem⟩
  intro hit
  have key : (i,j) ∈ index rows :=
    HashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
  simp only [index,HashMap.mem_ofList,List.contains_iff_mem,List.map_map] at key
  obtain ⟨⟨a,b,c⟩,mem,eq⟩ := List.mem_map.mp key
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have dst : c = z := Option.some.inj ((present _ mem).symm.trans hit)
  exact dst ▸ mem

def ofRows (n : Nat) (obs : Samples) (labels : List Nat) (rows : List Edge)
    (limits : ∀ p ∈ obs, p.1 < n ∧ p.2 < n)
    (distinct : (rows.map fun e => (e.src,e.label)).Nodup)
    (bounded : ∀ e ∈ rows, e.dst < n) : Problem :=
  let table := index rows
  ⟨n,obs,labels,fun i j => table[(i,j)]?,limits,
    fun i _ j _ z hit => bounded _ ((indexed distinct i j z).mp hit)⟩

variable {n : Nat} {obs : Samples} {labels : List Nat} {rows : List Edge}
    (limits : ∀ p ∈ obs, p.1 < n ∧ p.2 < n)
    (distinct : (rows.map fun e => (e.src,e.label)).Nodup)
    (bounded : ∀ e ∈ rows, e.dst < n)

theorem ofRows_step (i j z : Nat) :
    (ofRows n obs labels rows limits distinct bounded).step i j = some z ↔
      (⟨j,i,z⟩ : Edge) ∈ rows :=
  indexed distinct i j z

theorem ofRows_covers (label : ∀ e ∈ rows, e.label ∈ labels) :
    Covers (ofRows n obs labels rows limits distinct bounded)
      (fun i j z => (⟨j,i,z⟩ : Edge) ∈ rows) := by
  intro i _ j z
  rw [ofRows_step]
  exact ⟨fun h => ⟨label _ h,h⟩,And.right⟩

#print axioms ofRows_step
#print axioms ofRows_covers

#guard Id.run do
  let d := ofRows 2 [(0,0),(1,1)] [7,8]
    [⟨7,0,0⟩,⟨8,1,0⟩,⟨8,0,1⟩] (by decide) (by decide) (by decide)
  return d.step 0 7 == some 0 && d.step 1 7 == none &&
    (search d 4096).map (·.word) == some (some [8,8])

end No.PartialProduct
