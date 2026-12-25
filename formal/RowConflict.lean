import QuadraticRegion
import Grouped

/- A contradictory set of observations on one expression excludes
   the entire branch. The expression can have variables that still
   lack finite bounds. This check needs only the interval endpoints
   and the explicitly excluded values. -/
namespace No.QuadraticBounds.RowConflict
open AffineView

-- Find the first surviving value by advancing over sorted exclusions.
-- A duplicate can never advance the cursor twice.
private def skip (n : Int) : List Int → Int
  | [] => n
  | h::t => if n < h then n else skip (max n (h+1)) t

private theorem least {x n : Int} {hs : List Int} (le : n ≤ x) (free : x ∉ hs) :
    skip n hs ≤ x := by
  induction hs generalizing n with
  | nil => exact le
  | cons h t ih =>
    simp at free
    rw [skip]
    split
    · exact le
    · exact ih (by omega) free.2

private theorem live {hs : List Int} (order : hs.Pairwise (· ≤ ·)) (n : Int) :
    n ≤ skip n hs ∧ skip n hs ≤ n + hs.length ∧ skip n hs ∉ hs := by
  induction hs generalizing n with
  | nil => simp [skip]
  | cons h t ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rw [skip]
    split
    · rename_i lt
      have : n ∉ t := fun m => by have := first _ m; omega
      simp [this,Int.ne_of_lt lt]; omega
    · obtain ⟨l,r,f⟩ := ih rest (max n (h+1))
      simp only [List.mem_cons,List.length_cons,not_or]
      exact ⟨by omega,by omega,by omega,f⟩

def exhausted (d : Domain) :=
  match d.low,d.high with
  | some l,some h => decide (h < skip l d.excluded.mergeSort)
  | _,_ => false

theorem exhausted_iff (d : Domain) :
    exhausted d = false ↔ ∃ x, d.allows x := by
  let hs := d.excluded.mergeSort
  have sorted : hs.Pairwise (· ≤ ·) := (List.sorted_mergeSort (le:=fun a b : Int => decide (a ≤ b))
    (by simp; intros; omega) (by simp; intros; omega) d.excluded).imp fun h => of_decide_eq_true h
  have mem (x) : x ∈ hs ↔ x ∈ d.excluded := (List.mergeSort_perm ..).mem_iff
  constructor
  · intro h
    let l := d.low.getD (d.high.getD 0 - hs.length)
    obtain ⟨lo,hi,free⟩ := live sorted l
    refine ⟨skip l hs,?_,?_,fun e => free ((mem _).mpr e)⟩
    · intro x hx
      simpa [l,Option.mem_def.mp hx] using lo
    · intro x hx
      cases low : d.low with
      | none =>
        simp [l,low,Option.mem_def.mp hx] at hi ⊢
        exact hi
      | some a =>
        simpa [exhausted,low,Option.mem_def.mp hx,l,hs] using h
  · rintro ⟨x,lo,hi,free⟩
    unfold exhausted
    split
    · next l u left right =>
      have a := least (lo _ left) (mt (mem x).mp free)
      have b := hi _ right
      exact decide_eq_false (Int.not_lt_of_ge (Int.le_trans a b))
    · rfl

-- Keep exclusions at every value. Tracking only an exclusion of zero
-- suffices for some product inverses but loses holes after a translation.
private def meet (d e : Domain) : Domain :=
  ⟨Option.merge max d.low e.low,
   Option.merge min d.high e.high,d.excluded ++ e.excluded⟩

private theorem meet_iff (d e : Domain) (x) :
    (meet d e).allows x ↔ d.allows x ∧ e.allows x := by
  have lo : (∀ l ∈ (meet d e).low, l ≤ x) ↔
      (∀ l ∈ d.low, l ≤ x) ∧ (∀ l ∈ e.low, l ≤ x) := by
    cases dl : d.low <;> cases el : e.low <;>
      simp [meet,Option.merge,dl,el] <;> omega
  have hi : (∀ h ∈ (meet d e).high, x ≤ h) ↔
      (∀ h ∈ d.high, x ≤ h) ∧ (∀ h ∈ e.high, x ≤ h) := by
    cases dh : d.high <;> cases eh : e.high <;>
      simp [meet,Option.merge,dh,eh] <;> omega
  rw [Domain.allows,lo,hi]
  simp only [Domain.allows,meet,List.mem_append]
  grind

private def negate (e : Entry) : Entry := ⟨e.root,-e.square,-e.linear⟩

private theorem total_negate (w : Assignment) (es : List Entry) :
    total w (es.map negate) = -total w es := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have split (h : Entry) (ts) : total w (h::ts) = h.eval w + total w ts := by simp [total]
    rw [List.map_cons,split,split,ih]
    simp only [Entry.eval,negate,negative]
    omega

private abbrev Key := List Entry
private abbrev Limit := Key × Domain

-- The coefficient list retains the original root attached to every
-- term. Move just the whole sign and constant into the allowed set.
private def orient (o : Observation) : Limit :=
  let flip := o.body.entries.head?.any fun e =>
    decide (e.square < 0 ∨ e.square = 0 ∧ e.linear < 0)
  (if flip then o.body.entries.map negate else o.body.entries,
    o.out.pull ⟨flip,o.body.bias⟩)

private theorem orient_iff (w : Assignment) (o : Observation) :
    (orient o).2.allows (total w (orient o).1) ↔ o.valid w := by
  simp only [orient,Domain.transport,Observation.valid,Form.eval,View.eval]
  split <;> simp [total_negate,Int.add_comm]

private def initial (key : Key) : Domain :=
  if key.isEmpty then ⟨some 0,some 0,[]⟩ else ⟨none,none,[]⟩

private def band (key : Key) (limits : List Limit) :=
  limits.foldr (fun p d => meet p.2 d) (initial key)

private theorem band_iff (key : Key) (limits : List Limit) (x) :
    (band key limits).allows x ↔
    (initial key).allows x ∧ ∀ p ∈ limits, p.2.allows x := by
  induction limits with
  | nil => simp [band]
  | cons h t ih =>
    change (meet h.2 (band key t)).allows x ↔ _
    rw [meet_iff,ih,List.forall_mem_cons]
    grind

def conflict (rows : List Observation) : Bool :=
  let grouped := (rows.map orient).groupByKey Prod.fst
  grouped.toList.any fun p => exhausted (band p.1 p.2)

theorem conflict_ok {rows : List Observation} {w} (ok : ∀ o ∈ rows, o.valid w) :
    conflict rows = false := by
  rw [conflict,List.any_eq_false]
  rintro ⟨key,limits⟩ member
  have found := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member
  have group := Grouped.lookup Prod.fst (rows.map orient) key
  rw [found,Option.getD_some] at group
  simp only [Bool.not_eq_true]
  refine (exhausted_iff _).mpr ⟨total w key,(band_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · cases key <;> simp [initial,total,Domain.allows]
  · rw [group]
    intro p hit
    obtain ⟨source,same⟩ := List.mem_filter.mp hit
    obtain ⟨o,seen,rfl⟩ := List.mem_map.mp source
    rw [← beq_iff_eq.mp same]
    exact (orient_iff w o).mpr (ok _ seen)

#print axioms exhausted_iff
#print axioms conflict_ok
end No.QuadraticBounds.RowConflict
