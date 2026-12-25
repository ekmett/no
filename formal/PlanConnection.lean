import PlanAction
import PlanOrder

/- One observed edge fixes the next slot of a partial bijection,
   in either direction. The schedule visits one new lexical name
   per step. Its only choice is where to place the first name. -/
namespace No.Pattern.Connection
open Action (Edges)
open OrderCode (Pins Placed Bijective)

def vertices (source : Edges) :=
  (source.flatMap fun e => [e.1,e.2]).eraseDups

structure Hop where
  edge : Nat × Nat
  back : Bool

def Hop.start (h : Hop) := if h.back then h.edge.2 else h.edge.1
def Hop.next (h : Hop) := if h.back then h.edge.1 else h.edge.2

private def ready (needs : Edges) : List Nat → List Hop → Bool
  | _, [] => true
  | known, h::hs =>
    needs.contains h.edge && known.contains h.start && !known.contains h.next &&
      ready needs (h.next::known) hs

structure Tree where
  root : Nat
  hops : List Hop

private def grow (needs : Edges) (root limit : Nat) : Tree := Id.run do
  let arcs := needs.flatMap fun e => [Hop.mk e false,Hop.mk e true]
  let mut known := [root]
  let mut hops := []
  for _ in [:limit] do
    let some h := arcs.find? fun h => known.contains h.start && !known.contains h.next | break
    known := h.next :: known
    hops := h :: hops
  return ⟨root,hops.reverse⟩

abbrev Prepared (needs : Edges) (tree : Tree) :=
  tree.root ∈ needs.map Prod.fst ∧ ready needs [tree.root] tree.hops

def schedule (source needs : Edges) : Option Tree := do
  let first::_ := needs | failure
  let width := (vertices source).length
  guard (width ≤ needs.length + 1)
  let t := grow needs first.1 (width-1)
  if Prepared needs t ∧ t.hops.length + 1 = width then some t else none

-- If no single root spans the moving names, each component can
-- still supply consequences valid for every placement of its root.
def forest (needs : Edges) : List Tree := Id.run do
  let mut seen := []
  let mut trees := []
  for e in needs do
    if seen.contains e.1 then continue
    let t := grow needs e.1 needs.length
    seen := e.1 :: (t.hops.map Hop.next ++ seen)
    trees := t :: trees
  return trees.reverse

private def run (source : Edges) : List Hop → Pins → Option Pins
  | [], pins => some pins
  | h::hs, pins => do
    let prev ← pins.find? fun t => t.2 == h.start
    let edges := if h.back then source.map Prod.swap else source
    let j ← edges.lookup prev.1
    run source hs ((j,h.next)::pins)

abbrev Covers (source : Edges) (pins : Pins) :=
  Bijective pins ∧ ∀ i ∈ vertices source, i ∈ pins.map Prod.fst

def probes (source : Edges) (tree : Tree) : List Pins :=
  (vertices source).filterMap fun i => run source tree.hops [(i,tree.root)]

def candidates (source : Edges) (tree : Tree) : List Pins :=
  (probes source tree).filter fun pins => decide (Covers source pins)

theorem probes_size (source : Edges) (tree : Tree) :
    (probes source tree).length ≤ (vertices source).length :=
  List.length_filterMap_le ..

theorem size (source : Edges) (tree : Tree) :
    (candidates source tree).length ≤ (vertices source).length :=
  Nat.le_trans (List.length_filter_le ..) (probes_size source tree)

variable {src needs : Edges} {ys : List Nat} {i j x y : Nat}

private theorem lookup (nd : (src.map Prod.fst).Nodup) (hit : (i,j) ∈ src) :
    src.lookup i = some j := by
  induction src with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hit with h|h
    · cases h; simp
    · have ne : i ≠ a := by rintro rfl; exact fresh (List.mem_map.mpr ⟨_,h,rfl⟩)
      simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih rest h]

private theorem step (slots : Bijective src) (nd : ys.Nodup)
    {h : Hop} (found : h.edge ∈ Action.project src ys) (start : ys[i]? = some h.start) :
    let es := if h.back then src.map Prod.swap else src
    ∃ j ∈ vertices src, es.lookup i = some j ∧ ys[j]? = some h.next := by
  obtain ⟨⟨u,v⟩,edge,read⟩ := List.mem_filterMap.mp found
  obtain ⟨⟨x,y⟩,back⟩ := h
  simp [Option.bind_eq_some_iff] at read
  obtain ⟨left,right⟩ := read
  cases back with
  | false =>
    have same := List.getElem?_inj (List.getElem?_eq_some_iff.mp start).choose nd (start.trans left.symm)
    subst i
    exact ⟨v,Permutation.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,edge,by simp⟩),
      lookup slots.1 edge,right⟩
  | true =>
    have same := List.getElem?_inj (List.getElem?_eq_some_iff.mp start).choose nd (start.trans right.symm)
    subst i
    have reverse : ((src.map Prod.swap).map Prod.fst).Nodup := by
      simpa [Function.comp_def] using slots.2
    have hit : (v,u) ∈ src.map Prod.swap := List.mem_map.mpr ⟨_,edge,rfl⟩
    exact ⟨u,Permutation.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,edge,by simp⟩),
      lookup reverse hit,left⟩

private theorem follows (slots : Bijective src) (nd : ys.Nodup) (facts : needs ⊆ Action.project src ys)
    {pins : Pins} {hops : List Hop}
    (prepared : ready needs (pins.map Prod.snd) hops)
    (seen : (pins.map Prod.snd).Nodup)
    (inside : pins.map Prod.fst ⊆ vertices src)
    (placed : Placed pins ys) :
    ∃ out, run src hops pins = some out ∧ Placed out ys ∧
      (out.map Prod.snd).Nodup ∧ out.map Prod.fst ⊆ vertices src ∧
      out.length = hops.length + pins.length := by
  induction hops generalizing pins with
  | nil => exact ⟨pins,rfl,placed,seen,inside,by simp⟩
  | cons h hs ih =>
    simp [ready] at prepared
    obtain ⟨⟨⟨known,prev⟩,fresh⟩,rest⟩ := prepared
    obtain ⟨i,mem⟩ := prev
    have absent : h.next ∉ pins.map Prod.snd := by simpa using fresh
    have someMatch : (pins.find? fun t => t.2 == h.start).isSome :=
      List.find?_isSome.mpr ⟨(i,h.start),mem,beq_iff_eq.mpr rfl⟩
    obtain ⟨row,select⟩ := Option.isSome_iff_exists.mp someMatch
    have slot := placed _ (List.mem_of_find?_eq_some select)
    have matched := List.find?_some select
    change row.2 == h.start at matched
    rw [beq_iff_eq.mp matched] at slot
    obtain ⟨j,valid,found,value⟩ := step slots nd (facts known) slot
    obtain ⟨out,ok,reads,distinct,within,sz⟩ :=
      ih (pins:=(j,h.next)::pins) rest (List.nodup_cons.mpr ⟨absent,seen⟩)
        (List.cons_subset.mpr ⟨valid,inside⟩) (List.forall_mem_cons.mpr ⟨value,placed⟩)
    refine ⟨out,?_,reads,distinct,within,by simpa [Nat.succ_add] using sz⟩
    simp [run,select,found,ok]

private theorem unique_slots {pins : Pins} (seen : (pins.map Prod.snd).Nodup)
    (placed : Placed pins ys) : (pins.map Prod.fst).Nodup := by
  induction pins with
  | nil => exact .nil
  | cons t ps ih =>
    obtain ⟨fresh,remaining⟩ := List.nodup_cons.mp seen
    obtain ⟨hit,tail⟩ := List.forall_mem_cons.mp placed
    refine List.nodup_cons.mpr ⟨?_,ih remaining tail⟩
    intro mem
    obtain ⟨p,h,eq⟩ := List.mem_map.mp mem
    rw [← eq] at hit
    exact fresh (List.mem_map.mpr ⟨_,h,Option.some.inj ((tail _ h).symm.trans hit)⟩)

-- Following even a partial tree from the actual root position
-- reconstructs every visited name at its own lexical slot.
theorem probe {tree : Tree} (ok : Prepared needs tree)
    (slots : Bijective src) (nd : ys.Nodup) (facts : needs ⊆ Action.project src ys) :
    ∃ pins ∈ probes src tree, Placed pins ys ∧ Bijective pins ∧
      pins.map Prod.fst ⊆ vertices src ∧ pins.length = tree.hops.length + 1 := by
  obtain ⟨root,prepared⟩ := ok
  obtain ⟨⟨x,y⟩,edge,eq⟩ := List.mem_map.mp root
  change x = tree.root at eq
  subst x
  obtain ⟨⟨i,j⟩,found,read⟩ := List.mem_filterMap.mp (facts edge)
  simp [Option.bind_eq_some_iff] at read
  have inside : i ∈ vertices src :=
    Permutation.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,found,by simp⟩)
  obtain ⟨out,step,placed,seen,sub,size⟩ :=
    follows (pins:=[(i,tree.root)]) slots nd facts prepared (by simp)
      (by simpa using inside) (by simp [Placed,read.1])
  have once := unique_slots seen placed
  exact ⟨out,List.mem_filterMap.mpr ⟨i,inside,step⟩,placed,⟨once,seen⟩,sub,size⟩

theorem complete {tree : Tree} (ok : schedule src needs = some tree)
    (slots : Bijective src) (nd : ys.Nodup) (facts : needs ⊆ Action.project src ys) :
    ∃ pins ∈ candidates src tree, Placed pins ys := by
  unfold schedule at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,final⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at final
  split at final <;> try contradiction
  next valid =>
    cases final
    obtain ⟨prepared,len⟩ := valid
    obtain ⟨out,hit,placed,spec,sub,size⟩ := probe prepared slots nd facts
    have shape := Markers.exact_support spec.1 (by simpa [size] using len) sub
    have covered : Covers src out := ⟨spec,shape.symm.subset⟩
    exact ⟨out,List.mem_filter.mpr ⟨hit,decide_eq_true covered⟩,placed⟩

theorem covered {tree : Tree} {pins : Pins} (mem : pins ∈ candidates src tree) :
    Covers src pins := of_decide_eq_true (List.mem_filter.mp mem).2

-- Check any proposed order on the original typed evidence. Changing
-- names away from the pin domain leaves the induced renaming unchanged.
def attached (src : Edges) (pins : Pins) : Edges :=
  src.filterMap fun (i,j) => do return (← pins.lookup i,← pins.lookup j)

theorem projected {pins : Pins} (cover : Covers src pins) (placed : Placed pins ys) :
    Action.project src ys = attached src pins := by
  have atSlot (i : Nat) (present : i ∈ vertices src) : ys[i]? = pins.lookup i := by
    obtain ⟨⟨u,v⟩,mem,eq⟩ := List.mem_map.mp (cover.2 i present)
    change u = i at eq
    subst u
    exact (placed _ mem).trans (lookup cover.1.1 mem).symm
  unfold Action.project attached
  have equal {f g : Nat × Nat → Option (Nat × Nat)} (same : ∀ p ∈ src, f p = g p) :
      src.filterMap f = src.filterMap g := by
    simpa [List.filterMap_map] using congrArg (List.filterMap id) (List.map_inj_left.mpr same)
  apply equal
  rintro ⟨i,j⟩ mem
  have left : i ∈ vertices src :=
    Permutation.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,mem,by simp⟩)
  have right : j ∈ vertices src :=
    Permutation.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,mem,by simp⟩)
  dsimp only
  rw [atSlot i left,atSlot j right]

#print axioms probes_size
#print axioms probe
#print axioms size
#print axioms complete
#print axioms projected
end No.Pattern.Connection
