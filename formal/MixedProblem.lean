import MixedPath
import SortIndices
import PartialEdges

namespace No.MixedTransitions
set_option autoImplicit false
open EventText.ModuleSource (Source)
open EventText.ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate)
open MixedSource (Request)
open ObservationHorizon (sortBlocks common_block)
open PartialProduct (ofRows Walk)
open UnitFlow (Edge)
variable {src : Source} {q : Request src} {a : Assembly} {c : Certificate q.assembly}

-- The runtime states are the exact flattening of data blocks.
-- A common atom therefore fixes one block of dense ordinals.
theorem Space.shared (s : Space a) (positive : 0 < s.n) (k : Nat) :
    ∃ b ∈ sortBlocks s.widths, ∀ i, i < s.n → s.sortOf i = k → i ∈ b := by
  have ne : s.blocks ≠ [] := by
    intro empty
    rw [← s.size,Space.widths,empty] at positive
    contradiction
  obtain ⟨b,inside,all⟩ := common_block (width := fun r => r.data.ctors.length) s.sorts ne k
  refine ⟨b,inside,?_⟩
  intro i small tag
  have located : (s.cells.toList.map Prod.fst)[i]? = some k := by
    change i < s.cells.size at small
    simpa [Space.sortOf,Space.atKey,small] using tag
  apply all
  rw [s.exact,List.map_flatMap] at located
  simpa [Enum.cells,List.map_const',Function.comp_def] using located

namespace Inventory
variable (inv : Inventory q c)
def problem : PartialProduct.Problem :=
  ofRows inv.space.n inv.points inv.table.ids inv.edges
    (fun p h => ⟨(inv.endpoints p h).1,(inv.endpoints p h).2.1⟩)
    inv.distinct (fun e h => (inv.sorted e h).2.1)

theorem step_iff (i j z : Nat) :
    inv.problem.step i j = some z ↔ (⟨j,i,z⟩ : Edge) ∈ inv.edges :=
  PartialProduct.ofRows_step _ _ _ i j z

theorem covers : PartialProduct.Covers inv.problem
    (fun i j z => (⟨j,i,z⟩ : Edge) ∈ inv.edges) :=
  PartialProduct.ofRows_covers _ _ _ (fun _ h => inv.label h)

theorem sortedProblem : PartialProduct.Sorted inv.problem inv.space.widths := by
  obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  have pos : 0 < inv.space.n := Nat.zero_lt_of_lt (inv.endpoints _ mem).1
  refine ⟨inv.space.size.symm,?_,?_⟩
  · obtain ⟨b,hit,all⟩ := inv.space.shared pos q.input.atom
    exact ⟨b,hit,fun _ h => all _ (inv.endpoints _ h).1 (inv.endpoints _ h).2.2.1⟩
  · intro j _
    obtain ⟨b,hit,all⟩ := inv.space.shared pos (inv.table.get j).cod
    refine ⟨b,hit,?_⟩
    intro i _ z seen
    have row := inv.sorted _ ((inv.step_iff i j z).mp seen)
    exact all z row.2.1 row.2.2.2

end Inventory

namespace Inventory
variable (inv : Inventory q c)
abbrev Reaches (xs : List Nat) := xs ≠ [] ∧ MixedPath.Paths inv xs

private theorem walk (i : Nat) (xs : List Nat) (z : Nat) :
    Walk (fun i j z => (⟨j,i,z⟩ : Edge) ∈ inv.edges) i xs z ↔ PathTape.Path inv.edges i xs z := by
  induction xs generalizing i with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; exact rfl
  | cons j xs ih =>
    constructor
    · rintro ⟨u,hit,tail⟩
      exact .cons (e:=⟨j,i,u⟩) hit ((ih _).mp tail)
    · intro h
      cases h with
      | cons hit tail => exact ⟨_,hit,(ih _).mpr tail⟩

def search := inv.sortedProblem.search 16384

theorem admitted : inv.search.isSome := by
  have bound := ObservationHorizon.boundedSorted_iff.mp inv.bounded
  exact PartialProduct.sorted_admitted inv.sortedProblem (ObservationHorizon.boundedSorted_iff.mpr
    ⟨by exact Nat.le_trans bound.1 (by decide),Nat.le_trans bound.2.1 (by decide),bound.2.2⟩)
    inv.affordable

theorem checked {r : Shortest.Result} (hit : inv.search = some r) :
    PartialProduct.Correct inv.Reaches r ∧ PartialProduct.probes inv.problem r ≤ 16384 := by
  have eq : PartialProduct.Satisfies (fun i j z => (⟨j,i,z⟩ : Edge) ∈ inv.edges)
      inv.problem.obs = inv.Reaches := by
    funext xs
    simp only [PartialProduct.Satisfies,Reaches,walk,MixedPath.Paths]
    rfl
  rw [← eq]
  exact PartialProduct.certified_sorted inv.sortedProblem inv.covers inv.nonempty hit

theorem supported {xs : List Nat} (hit : inv.Reaches xs) : xs ⊆ inv.table.ids := by
  obtain ⟨i,j,start,stop,path⟩ := MixedPath.witnessed hit.2
  clear hit start stop
  induction path with
  | nil => simp
  | cons mem _ ih => exact List.cons_subset.mpr ⟨inv.label mem,ih⟩

theorem deterministic : ObservationHorizon.Deterministic inv.edges := by
  intro e f mem other same label
  have l := (inv.step_iff e.src e.label e.dst).mpr mem
  have r := (inv.step_iff f.src f.label f.dst).mpr other
  rw [same,label] at l
  exact Option.some.inj (l.symm.trans r)

theorem shorter {xs : List Nat} (hit : inv.Reaches xs) :
    ∃ ys, inv.Reaches ys ∧ ys.length ≤ inv.horizon := by
  have order := inv.sortedProblem
  obtain ⟨ys,_,ne,small,_,paths⟩ := ObservationHorizon.joint_sorted_tight
    (widths := inv.space.widths) (obs:=inv.points) inv.deterministic
    (fun e h => inv.space.size.symm ▸ (inv.sorted _ h).2.1)
    (fun p h => inv.space.size.symm ▸ (inv.endpoints _ h).1) order.inputs
    (fun j mem => by
      obtain ⟨b,hb,rows⟩ := order.destinations j (inv.supported hit mem)
      refine ⟨b,hb,?_⟩
      intro e he same
      apply rows e.src (inv.sorted _ he).1 e.dst
      rw [← same]
      exact (inv.step_iff ..).mpr he) hit.1 hit.2
  exact ⟨ys,⟨ne,paths⟩,by rw [(ObservationHorizon.boundedSorted_iff.mp inv.bounded).2.2]; exact small⟩

theorem shortest {r : Shortest.Result} {xs : List Nat} (hit : inv.search = some r)
    (found : r.word = some xs) :
    inv.Reaches xs ∧ xs.length ≤ inv.horizon ∧ ∀ ys, inv.Reaches ys → xs.length ≤ ys.length := by
  have ok := (inv.checked hit).1
  rw [PartialProduct.Correct,found] at ok
  obtain ⟨ys,accepted,small⟩ := inv.shorter ok.1
  exact ⟨ok.1,Nat.le_trans (ok.2 ys accepted) small,ok.2⟩

#print axioms admitted
#print axioms sortedProblem
#print axioms checked
#print axioms shorter
#print axioms shortest
end Inventory
end No.MixedTransitions
