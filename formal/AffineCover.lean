import AnswerOrder
import Grouped
import RankedRuns

/- Compile a group of signed observations of one representative.
   Alternatives can overlap or supply different translations. Every
   distinct output has one rank, while all input origins survive. -/
namespace No.AffineCover
open AffineView
open AnswerOrder.Axis (Point)
open RankedRuns (Span)
variable {n : Nat}

abbrev Delta (n : Nat) := Vector Int n
abbrev Signs (n : Nat) := Fin n → Bool
private instance : Hashable (Delta n) := ⟨fun d => hash d.toArray⟩

def offsets (flip : Signs n) (p : Point n) : Delta n :=
  Vector.ofFn (AnswerOrder.Axis.encode flip p).2

def expand (flip : Signs n) (d : Delta n) (x : Int) : Point n :=
  AnswerOrder.Axis.decode flip (x,fun i => d[i])

@[simp] theorem expand_anchor (flip : Signs n) (d : Delta n) (x : Int) :
    (expand flip d x).1 = x := rfl

@[simp] theorem offsets_expand (flip : Signs n) (d : Delta n) (x : Int) :
    offsets flip (expand flip d x) = d := by
  apply Vector.ext
  intro i lt
  simp [offsets,expand]

@[simp] theorem expand_offsets (flip : Signs n) (p : Point n) :
    expand flip (offsets flip p) p.1 = p := by
  simp [expand,offsets]
  exact AnswerOrder.Axis.decode_encode flip p

structure Branch (n : Nat) where
  root : Span
  anchor : View
  members : Fin n → View

namespace Branch

def read (b : Branch n) (x : Int) : Point n :=
  (b.anchor.eval x,fun i => (b.members i).eval x)

def signs (b : Branch n) : Signs n :=
  fun i => (b.members i).reflected != b.anchor.reflected

def compatible (flip : Signs n) (b : Branch n) :=
  decide (b.root.low < b.root.high → ∀ i, flip i = b.signs i)

def anchors (b : Branch n) : Span :=
  let a := b.anchor.eval b.root.low
  let z := b.anchor.eval b.root.high
  if b.anchor.reflected then ⟨z,a⟩ else ⟨a,z⟩

def delta (flip : Signs n) (b : Branch n) := offsets flip (b.read b.root.low)

theorem anchors_iff (b : Branch n) (x : Int) :
    b.anchors.has x ↔ b.root.has (b.anchor.inverse.eval x) := by
  cases ref : b.anchor.reflected <;>
    simp [anchors,Span.has,View.eval,View.inverse,ref] <;> omega

-- Only a branch containing two different anchor values can determine
-- a relative sign. A singleton still determines its own offset vector.
theorem constant {flip : Signs n} {b : Branch n}
    (valid : compatible flip b = true) {x : Int} (inside : b.root.has x) :
    offsets flip (b.read x) = delta flip b := by
  by_cases many : b.root.low < b.root.high
  · have eq := of_decide_eq_true valid many
    simp only [offsets,delta,read,AnswerOrder.Axis.coordinate flip b.anchor b.members _ eq]
  · unfold Span.has at inside
    have eq : x = b.root.low := by omega
    rw [eq]
    rfl

theorem origin_iff {flip : Signs n} {b : Branch n}
    (valid : compatible flip b = true) (p : Point n) :
    b.anchors.has p.1 ∧ delta flip b = offsets flip p ↔
    ∃ r, b.root.has r ∧ b.read r = p := by
  rw [anchors_iff]
  constructor
  · rintro ⟨inside,eq⟩
    refine ⟨_,inside,?_⟩
    have seen := (constant valid inside).trans eq
    have anchor : (b.read (b.anchor.inverse.eval p.1)).1 = p.1 := b.anchor.undo _
    calc
      _ = _ := (expand_offsets flip _).symm
      _ = p := by rw [anchor,seen,expand_offsets]
  · rintro ⟨r,inside,rfl⟩
    exact ⟨by simpa only [read,View.cancel],(constant valid inside).symm⟩

end Branch

structure Lane (n : Nat) where
  delta : Delta n
  runs : List Span

structure Plan (n : Nat) where
  flip : Signs n
  lanes : List (Lane n)

private def orientation (bs : List (Branch n)) : Signs n :=
  match bs.find? (fun b => decide (b.root.low < b.root.high)) with
  | some b => b.signs
  | none => fun _ => false

private def generate (flip : Signs n) (bs : List (Branch n)) :=
  let sources := bs.groupByKey (Branch.delta flip)
  let keys := sources.keys.mergeSort (fun x y => decide (x.toList ≤ y.toList))
  keys.map fun d => Lane.mk d (RankedRuns.merge ((sources[d]?.getD []).map Branch.anchors))

def compile (bs : List (Branch n)) : Option (Plan n) := do
  let flip := orientation bs
  guard (bs.all (Branch.compatible flip))
  return ⟨flip,generate flip bs⟩

private theorem compiled {bs : List (Branch n)} {p : Plan n} (ok : compile bs = some p) :
    (∀ b ∈ bs, b.compatible p.flip = true) ∧ p.lanes = generate p.flip bs := by
  simp [compile,Option.bind_eq_some_iff,guard,List.all_eq_true] at ok
  obtain ⟨h,rfl⟩ := ok
  exact ⟨h,rfl⟩

private theorem lanes_order (flip : Signs n) (bs : List (Branch n)) :
    ((generate flip bs).map Lane.delta).Nodup ∧
      ((generate flip bs).map Lane.delta).Pairwise (fun x y => x.toList ≤ y.toList) := by
  simp only [generate,List.map_map,Function.comp_def,List.map_id_fun']
  refine ⟨(List.mergeSort_perm ..).symm.nodup Std.HashMap.nodup_keys,?_⟩
  apply (List.sorted_mergeSort (le:=fun x y : Delta n => decide (x.toList ≤ y.toList)) ?_ ?_ _).imp
  · exact fun h => of_decide_eq_true h
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => List.le_total _ _

namespace Plan

def width (p : Plan n) := (p.lanes.map (fun lane => RankedRuns.size lane.runs)).sum

private def selectAt (flip : Signs n) : List (Lane n) → Nat → Option (Point n)
  | [],_ => none
  | lane::rest,i =>
    let size := RankedRuns.size lane.runs
    if i < size then (RankedRuns.select lane.runs i).map (expand flip lane.delta)
    else selectAt flip rest (i-size)

def select (p : Plan n) (i : Nat) := selectAt p.flip p.lanes i

private def locate (d : Delta n) (x : Int) : List (Lane n) → Option Nat
  | [] => none
  | lane::rest =>
    if lane.delta = d then RankedRuns.rank lane.runs x
    else (locate d x rest).map (RankedRuns.size lane.runs + ·)

def rank (p : Plan n) (key : Point n) := locate (offsets p.flip key) key.1 p.lanes

-- Extensional list semantics for the proofs. Rank and selection above
-- use only endpoints and cumulative widths.
private def members (flip : Signs n) (line : Lane n) :=
  (RankedRuns.values line.runs).map (expand flip line.delta)

def keys (p : Plan n) := p.lanes.flatMap (members p.flip)

theorem length (p : Plan n) : p.keys.length = p.width := by
  simp [keys,width,List.length_flatMap,members,RankedRuns.length]

private theorem selectAt_eq (flip : Signs n) (ls : List (Lane n)) (i : Nat) :
    selectAt flip ls i = (ls.flatMap (members flip))[i]? := by
  induction ls generalizing i with
  | nil => simp [selectAt]
  | cons line ls ih =>
    simp only [selectAt,List.flatMap_cons,List.getElem?_append,members,
      List.length_map,RankedRuns.length,List.getElem?_map,RankedRuns.select_eq]
    split
    · rfl
    · exact ih _

theorem select_eq (p : Plan n) (i : Nat) : p.select i = p.keys[i]? :=
  selectAt_eq _ _ _

private theorem normalized (flip : Signs n) (bs : List (Branch n)) :
    ∀ line ∈ generate flip bs, RankedRuns.Normal line.runs := by
  intro line mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact RankedRuns.normal _

def before (flip : Signs n) (x y : Point n) :=
  (offsets flip x).toList < (offsets flip y).toList ∨
    offsets flip x = offsets flip y ∧ x.1 < y.1

theorem ordered {bs : List (Branch n)} {p : Plan n} (ok : compile bs = some p) :
    p.keys.Pairwise (before p.flip) := by
  obtain ⟨unique,ordered⟩ := lanes_order p.flip bs
  rw [keys,(compiled ok).2,List.pairwise_flatMap]
  constructor
  · intro line hit
    rw [members,List.pairwise_map]
    apply (normalized _ _ _ hit).sorted.imp
    intro i j lt
    exact Or.inr ⟨by simp,lt⟩
  · have strict := ordered.and unique
    rw [List.pairwise_map] at strict
    apply strict.imp
    rintro a b ⟨le,ne⟩ x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    left
    rw [offsets_expand,offsets_expand]
    exact Std.lt_of_le_of_ne le (fun eq => ne (Vector.toList_inj.mp eq))

theorem distinct {bs : List (Branch n)} {p : Plan n} (ok : compile bs = some p) :
    p.keys.Nodup := by
  apply (ordered ok).imp
  rintro x _ earlier rfl
  rcases earlier with lt | ⟨_,lt⟩
  · exact List.lt_irrefl _ lt
  · exact Int.lt_irrefl _ lt

theorem membership {bs : List (Branch n)} {p : Plan n} (ok : compile bs = some p) (key : Point n) :
    key ∈ p.keys ↔ ∃ b ∈ bs, ∃ r, b.root.has r ∧ b.read r = key := by
  obtain ⟨valid,generated⟩ := compiled ok
  rw [keys,generated,generate,List.mem_flatMap]
  constructor
  · rintro ⟨line,whereLine,inLine⟩
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp whereLine
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inLine
    rw [RankedRuns.mem] at hx
    obtain ⟨span,ms,hit⟩ := hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ms
    rw [Grouped.lookup] at hb
    obtain ⟨mb,eq⟩ := List.mem_filter.mp hb
    refine ⟨b,mb,(Branch.origin_iff (valid b mb) _).mp ⟨hit,?_⟩⟩
    simpa using eq
  · rintro ⟨b,hb,found⟩
    obtain ⟨hit,eq⟩ := (Branch.origin_iff (valid b hb) _).mpr found
    have present : offsets p.flip key ∈
        (bs.groupByKey (Branch.delta p.flip)).keys :=
      (Grouped.mem ..).mpr ⟨b,hb,eq⟩
    refine ⟨_,List.mem_map.mpr ⟨_,List.mem_mergeSort.mpr present,rfl⟩,?_⟩
    apply List.mem_map.mpr
    refine ⟨key.1,?_,expand_offsets ..⟩
    rw [RankedRuns.mem,Grouped.lookup]
    exact ⟨b.anchors,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,beq_iff_eq.mpr eq⟩,rfl⟩,hit⟩

#print axioms length
#print axioms select_eq
#print axioms ordered
#print axioms distinct
#print axioms membership

private theorem expanded {flip : Signs n} {d : Delta n} {x : Option Int} {p : Point n} :
    x.map (expand flip d) = some p ↔ d = offsets flip p ∧ x = some p.1 := by
  constructor
  · intro hit
    obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨(offsets_expand ..).symm,found⟩
  · rintro ⟨rfl,rfl⟩
    simp

private theorem locate_iff {flip : Signs n} {ls : List (Lane n)}
    (distinct : (ls.map Lane.delta).Nodup)
    (normal : ∀ line ∈ ls, RankedRuns.Normal line.runs)
    (key : Point n) (i : Nat) :
    locate (offsets flip key) key.1 ls = some i ↔ selectAt flip ls i = some key := by
  induction ls generalizing i with
  | nil => simp [locate,selectAt]
  | cons l ls ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rw [locate,selectAt]
    by_cases eq : l.delta = offsets flip key
    · rw [if_pos eq,(normal l (by simp)).rank_iff]
      split
      · rw [expanded,and_iff_right eq]
      · next outside =>
        rw [RankedRuns.select_eq,List.getElem?_eq_none (by rw [RankedRuns.length]; omega)]
        refine ⟨by simp,fun hit => ?_⟩
        rw [selectAt_eq] at hit
        obtain ⟨lane,mem,member⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hit)
        obtain ⟨_,_,found⟩ := List.mem_map.mp member
        have same := congrArg (offsets flip) found
        rw [offsets_expand,← eq] at same
        exact (distinct.1 (List.mem_map.mpr ⟨_,mem,same⟩)).elim
    · rw [if_neg eq,Option.map_eq_some_iff]
      have tail := ih distinct.2 (fun line hl => normal line (by simp [hl]))
      split
      · rw [expanded]
        simp only [eq,false_and,iff_false]
        rintro ⟨_,_,_⟩
        omega
      · rw [← tail]
        constructor
        · rintro ⟨j,hj,rfl⟩
          simpa using hj
        · exact fun hit => ⟨_,hit,by omega⟩

theorem rank_iff {bs : List (Branch n)} {p : Plan n} (ok : compile bs = some p)
    (key : Point n) (i : Nat) : p.rank key = some i ↔ p.select i = some key := by
  rw [rank,select,(compiled ok).2]
  exact locate_iff (lanes_order _ _).1 (normalized _ _) key i

theorem in_range (p : Plan n) (i : Nat) :
    (p.select i).isSome = true ↔ i < p.width := by
  simp [select_eq,length]

theorem covered {bs : List (Branch n)} {p : Plan n} (ok : compile bs = some p) (key : Point n) :
    (p.rank key).isSome = true ↔
      ∃ b ∈ bs, ∃ r, b.root.has r ∧ b.read r = key := by
  rw [← membership ok,Option.isSome_iff_exists,List.mem_iff_getElem?]
  simp only [rank_iff ok,select_eq]

#print axioms rank_iff
#print axioms in_range
#print axioms covered
end Plan

-- A key has one rank and can retain contributions from several branches.
-- In each contributing branch the anchor uniquely fixes its original root.
def origins (bs : List (Branch n)) (p : Point n) : List (Branch n × Int) :=
  bs.filterMap fun b =>
    let r := b.anchor.inverse.eval p.1
    if b.root.low ≤ r ∧ r ≤ b.root.high ∧
      Vector.ofFn (b.read r).2 = Vector.ofFn p.2 then some (b,r)
    else none

theorem origin_iff (bs : List (Branch n)) (b : Branch n) (r : Int) (p : Point n) :
    (b,r) ∈ origins bs p ↔ b ∈ bs ∧ b.root.has r ∧ b.read r = p := by
  constructor
  · intro mem
    obtain ⟨src,hit,found⟩ := List.mem_filterMap.mp mem
    dsimp only at found
    split at found <;> try contradiction
    rename_i h
    cases found
    refine ⟨hit,⟨h.1,h.2.1⟩,Prod.ext (b.anchor.undo _) ?_⟩
    funext i
    simpa using congrArg (fun v : Delta n => v[i]) h.2.2
  · rintro ⟨hit,inside,rfl⟩
    apply List.mem_filterMap.mpr
    exact ⟨b,hit,by simp [Branch.read,inside.1,inside.2]⟩

theorem origins_iff {bs : List (Branch n)} {p : Plan n} (ok : compile bs = some p) (key : Point n) :
    p.rank key = none ↔ origins bs key = [] := by
  rw [← Option.not_isSome_iff_eq_none,Plan.covered ok]
  simp only [List.eq_nil_iff_forall_not_mem,Prod.forall,origin_iff]
  grind

#print axioms origin_iff
#print axioms origins_iff
end No.AffineCover
