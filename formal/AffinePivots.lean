import Rectangle
import AffineProjection

/- Rank by the first public slot of each affine class. A later slot can
   reverse the same root, even after a slot of a different class. Its
   contribution to the public key still cannot break a tie on that root. -/
namespace No.AffinePivots
open AffineView
open SignedText (Arg)
open Rectangle (Key Axis Box display pivots)
open AffineView.Projection

-- Vary one independent coordinate while retaining all other assignments.
def replace (seed wanted : Assignment) (k i : Nat) :=
  if i = k then wanted i else seed i

-- Pull the root window back through the inverse of the public view.
-- The digit therefore increases with the actual public integer.
def axis (f : Forest) (t : Table) (i : Nat) :=
  Rectangle.collect [(Projection.read t (f.root i)).pull (f.view i).inverse]

theorem axis_ok {f t i a} (built : axis f t i = some a) :
    RankedRuns.Normal a ∧ ∀ x, x ∈ RankedRuns.values a ↔
      (Projection.read t (f.root i)).allows ((f.view i).inverse.eval x) := by
  obtain ⟨normal,ok⟩ := Rectangle.collect_ok built
  exact ⟨normal,fun x => by simpa [Domain.transport] using ok x⟩

-- The executable solver keeps the runs on the root. Its digit reverses
-- exactly when the pivot is reflected, even with holes in the window.
theorem orientation {f t i a roots}
    (built : axis f t i = some a)
    (runs : Rectangle.collect [Projection.read t (f.root i)] = some roots) :
    RankedRuns.size a = RankedRuns.size roots ∧
      ∀ j, j < RankedRuns.size roots →
        RankedRuns.select a j =
          (RankedRuns.select roots (if (f.view i).reflected then
            RankedRuns.size roots - 1 - j else j)).map (f.view i).eval := by
  obtain ⟨normal,hit⟩ := axis_ok built
  obtain ⟨base,root⟩ := Rectangle.collect_ok runs
  let v := f.view i
  let xs := RankedRuns.values roots
  let ordered := if v.reflected then xs.reverse else xs
  have increasing : (ordered.map v.eval).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    unfold ordered
    split
    · next rev =>
      rw [List.pairwise_reverse]
      apply base.sorted.imp
      intro x y lt
      simp [View.eval,rev]; omega
    · next asc =>
      apply base.sorted.imp
      intro x y lt
      simp [View.eval,asc]; omega
  have key (x : Int) : x ∈ RankedRuns.values a ↔ x ∈ ordered.map v.eval := by
    rw [hit,List.mem_map]
    have mem (y) : y ∈ ordered ↔ (Projection.read t (f.root i)).allows y := by
      unfold ordered xs
      split <;> simp [root y]
    constructor
    · exact fun ok => ⟨_,(mem _).mpr ok,v.undo x⟩
    · rintro ⟨y,hy,rfl⟩
      rw [View.cancel]; exact (mem y).mp hy
  have eq : RankedRuns.values a = ordered.map v.eval := by
    have nd {zs : List Int} (strict : zs.Pairwise (· < ·)) : zs.Nodup :=
      strict.imp (fun lt => Int.ne_of_lt lt)
    apply List.Perm.eq_of_sorted (fun _ _ _ _ h g => (Int.lt_asymm h g).elim)
      normal.sorted increasing
    apply List.perm_iff_count.mpr
    intro x
    rw [List.Nodup.count (nd normal.sorted),List.Nodup.count (nd increasing)]
    split <;> split <;> grind
  simp only [← RankedRuns.length,eq,List.length_map,RankedRuns.select_eq,List.getElem?_map]
  unfold ordered v xs
  split <;> simp
  intro j bound
  rw [List.getElem?_reverse bound]

def axes (f : Forest) (t : Table) (args : List Arg) :=
  (pivots f.root [] args).mapM (axis f t)

theorem axes_ok {f t ps box}
    (built : List.mapM (axis f t) ps = some box) :
    Rectangle.Sorted box ∧ box.length = ps.length ∧
    ∀ r, ps.map (f.lift r) ∈ Rectangle.keys box ↔
      ∀ k ∈ ps.map f.root, (Projection.read t k).allows (r k) := by
  induction ps generalizing box with
  | nil => cases built; simp [Rectangle.Sorted,Rectangle.keys]
  | cons i ps ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at built
    obtain ⟨a,ha,bs,rest,rfl⟩ := built
    obtain ⟨normal,head⟩ := axis_ok ha
    obtain ⟨sorted,len,tail⟩ := ih rest
    refine ⟨List.forall_mem_cons.mpr ⟨normal,sorted⟩,by simp [len],fun r => ?_⟩
    have h : f.lift r i ∈ RankedRuns.values a ↔ (Projection.read t (f.root i)).allows (r (f.root i)) := by
      simpa [Forest.lift] using head (f.lift r i)
    simp [Rectangle.keys,List.mem_flatMap,List.mem_map,h,tail]

-- Omitted classes must be absent, including wholly private axes.
def Visible (f : Forest) (args : List Arg) (ids : List Nat) :=
  ∀ i ∈ ids, f.root i ∈ (pivots f.root [] args).map f.root

-- A successful projection has no untracked keys, including after pins.
theorem membership {steps ids d args t box} (cover : Covers ids steps)
    (built : Projection.project false (build steps) ids d = some t)
    (seen : Visible (build steps).forest args ids)
    (bounded : axes (build steps).forest t args = some box) (r : Assignment) :
    (pivots (build steps).forest.root [] args).map ((build steps).forest.lift r)
        ∈ Rectangle.keys box ↔ Permits t r := by
  rw [(axes_ok bounded).2.2]
  refine ⟨fun ok k => ?_,fun ok k _ => ok k⟩
  cases h : t k with
  | none => simp [Projection.read,h]
  | some _ =>
    obtain ⟨known,eq⟩ := (ready cover).key built (k := k) (by simp [h])
    exact ok k (eq ▸ seen k known)

-- Undo each chosen pivot at exactly its own representative. Only slots
-- covered by Visible are requested from the resulting assignment.
private def decode (f : Forest) : List Nat → Key → Assignment
  | i::is, x::xs, k =>
    if f.root i = k then (f.view i).inverse.eval x else decode f is xs k
  | _, _, _ => 0

def readback (f : Forest) (args : List Arg) (xs : Key) :=
  f.lift (decode f (pivots f.root [] args) xs)

private theorem decode_ok {f : Forest} {ps : List Nat} {xs : Key}
    (distinct : (ps.map f.root).Nodup) (len : xs.length = ps.length) :
    ps.map (f.lift (decode f ps xs)) = xs := by
  induction ps generalizing xs with
  | nil => simp at len; simp [len]
  | cons i ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨absent,rest⟩ := List.nodup_cons.mp distinct
      rw [List.map_cons,List.cons.injEq]
      refine ⟨by simp [Forest.lift,decode],?_⟩
      apply Eq.trans _ (ih rest (by simpa using len))
      apply List.map_congr_left
      intro j mem
      have ne : f.root i ≠ f.root j := fun eq => absent (eq ▸ List.mem_map_of_mem mem)
      simp [Forest.lift,decode,ne]

private theorem first {f : Forest} {args : List Arg} {xs : Key}
    (len : xs.length = (pivots f.root [] args).length) :
    (pivots f.root [] args).map (readback f args xs) = xs :=
  decode_ok (Rectangle.fresh_axes ..).1 len

private theorem at_root (f : Forest) (r s : Assignment) (i : Nat) :
    f.lift r i = f.lift s i ↔ r (f.root i) = s (f.root i) := by
  refine ⟨fun h => ?_,fun e => congrArg (f.view i).eval e⟩
  simpa [Forest.lift] using congrArg (f.view i).inverse.eval h

theorem lex (f : Forest) (args : List Arg) (r s : Assignment) :
    display args (f.lift r) < display args (f.lift s) ↔
      (pivots f.root [] args).map (f.lift r) < (pivots f.root [] args).map (f.lift s) :=
  Rectangle.pivot_lt _ _ _ _ (fun k => r k = s k)
    (fun i => (at_root f r s i).mpr) (fun i _ => (at_root f r s i).mp)

-- Read only the public pivots from a proposed key. The complete display
-- is checked again below, including literals and every other occurrence.
def digits (axis : Nat → Nat) (seen : List Nat) : List Arg → List α → List α
  | a::as, x::xs =>
    if a.value.isSome || axis a.origin ∈ seen then digits axis seen as xs
    else x :: digits axis (axis a.origin::seen) as xs
  | _, _ => []

-- Use the same pivot selection on positions once, then gather proposed
-- values directly. A short key can omit only a suffix of its digits.
def gather (positions : List Nat) (xs : List α) :=
  let values := xs.toArray
  positions.filterMap fun i => values[i]?

private theorem digits_map (axis : Nat → Nat) (seen : List Nat) (args : List Arg)
    (f : α → β) (xs : List α) :
    digits axis seen args (xs.map f) = (digits axis seen args xs).map f := by
  induction args generalizing seen xs with
  | nil => cases xs <;> rfl
  | cons a args ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons,digits,digits]
      split <;> simp [ih]

theorem gather_eq (axis : Nat → Nat) (seen : List Nat) (args : List Arg) :
    gather (α:=α) (digits axis seen args (List.range args.length)) =
      digits axis seen args := by
  funext xs
  unfold gather
  induction args generalizing seen xs with
  | nil => cases xs <;> rfl
  | cons a args ih =>
    cases xs with
    | nil => simp [digits]
    | cons x xs =>
      rw [List.length_cons,List.range_succ_eq_map,digits,digits]
      split <;> simp [digits_map,List.filterMap_map,Function.comp_def] at ih ⊢ <;>
        simp [ih]

theorem digits_display (axis : Nat → Nat) (seen : List Nat) (args : List Arg)
    (w : Assignment) : digits axis seen args (display args w) =
      (pivots axis seen args).map w := by
  induction args generalizing seen with
  | nil => rfl
  | cons a as ih =>
    rw [show display (a::as) w = a.value.getD (w a.origin) :: display as w from rfl,
      digits,pivots]
    split
    · apply ih
    · rename_i fresh
      simp at fresh
      simp [fresh.1,ih]

def issue (f : Forest) (args : List Arg) (box : Box) (i : Nat) :=
  (Rectangle.select box i).map (readback f args)

def select (f : Forest) (args : List Arg) (box : Box) (i : Nat) :=
  (issue f args box i).map (display args)

def rank (f : Forest) (args : List Arg) (box : Box) (key : Key) : Option Nat := do
  let xs := digits f.root [] args key
  guard (display args (readback f args xs) = key)
  Rectangle.rank box xs

theorem rank_display (f : Forest) (args : List Arg) (box : Box) (r : Assignment) :
    rank f args box (display args (f.lift r)) =
      Rectangle.rank box ((pivots f.root [] args).map (f.lift r)) := by
  have same : display args (readback f args ((pivots f.root [] args).map (f.lift r))) =
      display args (f.lift r) := by
    have eq := first (args := args) (f := f) (List.length_map (f := f.lift r))
    unfold readback at eq ⊢
    apply List.le_antisymm <;> rw [← List.not_lt,lex,eq] <;> exact List.lt_irrefl _
  simp [rank,digits_display,same,guard]

theorem rank_iff {f t args box} (bounded : axes f t args = some box) (key i) :
    rank f args box key = some i ↔ select f args box i = some key := by
  obtain ⟨sorted,len,_⟩ := axes_ok bounded
  simp [rank,guard,select,issue,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Rectangle.rank_iff sorted,Function.comp_def]
  constructor
  · exact fun ⟨eq,hit⟩ => ⟨_,hit,eq⟩
  · rintro ⟨xs,hit,rfl⟩
    have size := (Rectangle.shape (List.mem_of_getElem?
      ((Rectangle.select_eq sorted i).symm.trans hit))).trans len
    rw [digits_display,first size]
    exact ⟨rfl,hit⟩

-- The public key determines the original slots, in any requested order.
-- This covers hidden inputs and repeated slots as well as public outputs.
theorem recover {f args ids} (seen : Visible f args ids) (r : Assignment) :
    ids.map (readback f args (digits f.root [] args (display args (f.lift r)))) =
      ids.map (f.lift r) := by
  rw [digits_display]
  let ps := pivots f.root [] args
  have hit : ps.map (readback f args (ps.map (f.lift r))) = ps.map (f.lift r) :=
    first (List.length_map ..)
  apply List.map_congr_left
  intro i mem
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp (seen i mem)
  apply (at_root ..).mpr
  rw [← eq]
  exact (at_root ..).mp (List.map_inj_left.mp hit j hj)

-- These are the original equations and domains, before union, projection
-- of the bounds or selection of a representative for any class.
def Satisfies (steps : List Step) (ids : List Nat) (d : Nat → Domain) (w : Assignment) :=
  (∀ p ∈ steps, p.1.holds w) ∧ ∀ i ∈ ids, (d i).allows (w i)

section
variable {steps : List Step} {ids : List Nat} {d : Nat → Domain} {args : List Arg}
  {t : Table} {box : Box} (cover : Covers ids steps)
  (built : Projection.project false (build steps) ids d = some t)
  (seen : Visible (build steps).forest args ids)
  (bounded : axes (build steps).forest t args = some box)
local notation "F" => State.forest (build steps)

-- Every in-range request reconstructs an original solution without any
-- private search. Outside the rectangle no row can be issued.
include cover built seen bounded in
theorem issue_ok (i : Nat) :
    i < Rectangle.width box ↔
      ∃ w, issue F args box i = some w ∧ Satisfies steps ids d w := by
  obtain ⟨sorted,len,_⟩ := axes_ok bounded
  rw [issue,Rectangle.select_eq sorted i,← Rectangle.length]
  constructor
  · intro hi
    have mem := List.getElem_mem hi
    have valid := (membership cover built seen bounded
      (decode F (pivots (F).root [] args) (Rectangle.keys box)[i])).mp
    have eq := first (f := F) (args := args) ((Rectangle.shape mem).trans len)
    exact ⟨_,by rw [List.getElem?_eq_getElem hi]; rfl,
      (reconstruct cover d _).mpr ⟨t,_,built,valid (eq.symm ▸ mem),rfl⟩⟩
  · rintro ⟨w,hit,_⟩
    obtain ⟨_,val,_⟩ := Option.map_eq_some_iff.mp hit
    exact (List.getElem?_eq_some_iff.mp val).choose

include cover seen in
theorem original {w : Assignment} (ok : Satisfies steps ids d w) :
    ids.map (readback F args (digits (F).root [] args (display args w))) = ids.map w := by
  obtain ⟨_,r,_,_,rfl⟩ := (reconstruct cover d w).mp ok
  exact recover seen r

-- Equality of the public key at a legal rank entails equality of the
-- entire requested witness, including hidden inputs.
include cover seen bounded in
theorem witness {w : Assignment} (ok : Satisfies steps ids d w)
    {i : Nat} (atRank : rank F args box (display args w) = some i) :
    (issue F args box i).map (ids.map ·) = some (ids.map w) := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp atRank
  rw [issue,(Rectangle.rank_iff (axes_ok bounded).1 _ _).mp hit]
  exact congrArg some (original cover seen ok)

-- Every satisfying assignment has a rank, even if its full display
-- contains a repeated or reflected occurrence of a pivot.
include cover built seen bounded in
theorem solution_rank {w} (ok : Satisfies steps ids d w) :
    ∃ i, rank F args box (display args w) = some i := by
  obtain ⟨u,r,hit,valid,rfl⟩ := (reconstruct cover d w).mp ok
  cases built.symm.trans hit
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp ((membership cover built seen bounded r).mpr valid)
  rw [rank_display]
  have ok := (axes_ok bounded).1
  exact ⟨i,(Rectangle.rank_iff ok _ _).mpr ((Rectangle.select_eq ok i).trans pos)⟩

-- The comparison oracle can be any strictly ordered census with exactly
-- the stated support. Its enumeration and search order play no role.
include cover built seen bounded in
theorem canonical {table : List Key} (sorted : table.Pairwise (· < ·))
    (support : ∀ k, k ∈ table ↔ ∃ w, Satisfies steps ids d w ∧ display args w = k) :
    table.length = Rectangle.width box ∧ ∀ i, select F args box i = table[i]? := by
  obtain ⟨normal,len,_⟩ := axes_ok bounded
  let showRow := fun xs => display args (readback F args xs)
  have increasing : ((Rectangle.keys box).map showRow).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    apply (Rectangle.ordered normal).imp_of_mem
    intro xs ys hx hy lt
    apply (lex ..).mpr
    have l := first ((Rectangle.shape hx).trans len)
    have r := first ((Rectangle.shape hy).trans len)
    unfold readback at l r
    rwa [l,r]
  have eq : table = (Rectangle.keys box).map showRow := by
    apply Rectangle.same_sorted sorted increasing
    intro key
    rw [support,List.mem_map]
    constructor
    · rintro ⟨w,ok,rfl⟩
      obtain ⟨i,pos⟩ := solution_rank cover built seen bounded ok
      have hit := (rank_iff bounded _ i).mp pos
      rw [select,issue,Rectangle.select_eq normal,Option.map_map] at hit
      obtain ⟨xs,x,eq⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨xs,List.mem_of_getElem? x,eq⟩
    · rintro ⟨xs,mem,rfl⟩
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
      have hi := (List.getElem?_eq_some_iff.mp hit).choose
      rw [Rectangle.length] at hi
      obtain ⟨w,issued,ok⟩ := (issue_ok cover built seen bounded i).mp hi
      rw [issue,Rectangle.select_eq normal,hit,Option.map_some] at issued
      cases issued
      exact ⟨_,ok,rfl⟩
  rw [eq]
  simp [select,issue,showRow,Rectangle.length,Rectangle.select_eq normal,Function.comp_def]

end

-- The saturated application begins with an implicit c. Read c,d,a,b
-- publicly, with c = 7-a and d = b-4, then recover X,U,V in source
-- input order from d = 2-X, a = U+3 and b = V+1. Both orientations
-- of the forest must respect the same order after removing two holes.
#guard Id.run do
  let args : List Arg := [2,3,0,1].map fun i => ⟨false,none,i⟩
  let fields : Nat → Domain := fun
    | 0 => ⟨some (-2),some 3,[]⟩
    | 1 => ⟨some (-1),some 3,[]⟩
    | 2 => ⟨none,none,[5]⟩
    | 3 => ⟨none,none,[-4]⟩
    | _ => .unrestricted
  for reverse in [false,true] do
    let steps : List Step := [
      (⟨2,0,⟨true,7⟩⟩,reverse),(⟨3,1,⟨false,-4⟩⟩,!reverse),
      (⟨4,3,⟨true,2⟩⟩,reverse),(⟨5,0,⟨false,-3⟩⟩,!reverse),(⟨6,1,⟨false,-1⟩⟩,reverse)]
    let s := build steps
    let some t := Projection.project false s (List.range 7) fields | return false
    let some box := axes s.forest t args | return false
    if Rectangle.width box != 20 || (issue s.forest args box 20).isSome then return false
    let mut i := 0
    for a in [3,1,0,-1,-2] do
      for b in [-1,1,2,3] do
        let k := [7-a,b-4,a,b]
        if select s.forest args box i != some k || rank s.forest args box k != some i then
          return false
        let some w := issue s.forest args box i | return false
        if [4,5,6].map w != [6-b,a-3,b-1] then return false
        i := i + 1
    -- The two leading digits alone would accept the first proposal.
    for k in [[4,-5,1,-1],[5,-5,2,-1],[4,-4,3,0]] do
      if (rank s.forest args box k).isSome then return false
  return true

#print axioms gather_eq
#print axioms orientation
#print axioms membership
#print axioms lex
#print axioms rank_display
#print axioms rank_iff
#print axioms issue_ok
#print axioms original
#print axioms witness
#print axioms solution_rank
#print axioms canonical

end No.AffinePivots
