import ProbeWork
import AffineEndpoints
import DecimalText

/- Count a single original cell. The LF input reader charges the
   magnitude width, excluding the sign. A non-input observes sign
   only. All bounds use legal positions, even across excluded gaps. -/
namespace No.CellProfiles
open RunProfiles RankedRuns

def digits (z : Int) := (toString z.natAbs).length

def shape (input : Bool) (z : Int) :=
  (decide (z < 0), if input then digits z else 0)

def Between (g : Int → Int) :=
  ∀ {a x b}, a ≤ x → x ≤ b → min (g a) (g b) ≤ g x ∧ g x ≤ max (g a) (g b)

theorem stable {a x b : Int} (lo : min a b ≤ x) (hi : x ≤ max a b)
    {input} (h : shape input a = shape input b) : shape input a = shape input x := by
  simp only [shape,Prod.mk.injEq,decide_eq_decide] at h ⊢
  refine ⟨by omega,?_⟩
  cases input
  · rfl
  · have eq : digits a = digits b := h.2
    rcases Int.le_total a b with up | down
    · exact (DecimalText.between (a:=a) (b:=b) (x:=x)
        (by omega) (by omega) h.1 eq).2
    · exact eq.trans (DecimalText.between (a:=b) (b:=a) (x:=x)
        (by omega) (by omega) h.1.symm eq.symm).2

theorem convex {g} (good : Between g) (input) : Convex (shape input ∘ g) :=
  fun l r h => stable (good l r).1 (good l r).2 h

private theorem width {x a b : Int} (lo : min a b ≤ x) (hi : x ≤ max a b) :
    digits x ≤ max (digits a) (digits b) := by
  by_cases le : x.natAbs ≤ a.natAbs
  · exact Nat.le_trans (DecimalText.length_mono le) (Nat.le_max_left _ _)
  · exact Nat.le_trans (DecimalText.length_mono (by omega : x.natAbs ≤ b.natAbs))
      (Nat.le_max_right _ _)

def inspect (runs : List Span) (input : Bool) (g : Int → Int) :=
  search (atRank runs (shape input ∘ g)) 0 (size runs-1)

def budget (input : Bool) (a b : Int) := if input then max (digits a) (digits b) else 1

theorem transitions {runs g first last} (normal : Normal runs) (live : 0 < size runs)
    (good : Between g) (input : Bool) (lo : select runs 0 = some first)
    (hi : select runs (size runs-1) = some last) :
    (inspect runs input g).ranks.length + 1 ≤ 2 * budget input (g first) (g last) := by
  let n := budget input (g first) (g last)
  let choices := (List.range n).flatMap fun i =>
    let w := if input then i+1 else 0
    [(true,w),(false,w)]
  have number : choices.length = 2*n := by
    simp [choices,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [← show choices.length = 2 * budget input (g first) (g last) from number]
  apply finite normal live (convex good input)
  intro x mem
  have ends : first ≤ x ∧ x ≤ last := by
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    rw [select_eq] at lo hi
    obtain ⟨zero,rfl⟩ := List.getElem?_eq_some_iff.mp lo
    obtain ⟨endOk,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    rw [length] at lt
    exact ⟨RunEnvelope.sorted_at normal (by rwa [length]) (Nat.zero_le _),
      RunEnvelope.sorted_at normal endOk (by omega)⟩
  obtain ⟨l,r⟩ := good ends.1 ends.2
  have top := width l r
  have positive : 0 < digits (g x) := ((DecimalText.length_iff ..).mp (Nat.le_refl _)).1
  apply List.mem_flatMap.mpr
  refine ⟨if input then digits (g x) - 1 else 0,List.mem_range.mpr ?_,?_⟩
  · cases input <;> simp [n,budget] <;> omega
  · cases input <;> by_cases neg : g x < 0 <;> simp [shape,neg] <;> omega

theorem affine {f : SpanRows.Poly} (linear : f.y = 0) : Between (SpanCheck.eval f) :=
  fun l r => AffineEndpoints.between linear l r

structure Cell where
  input : Bool
  value : Int → Int

def runsFor (runs : List Span) (cells : List Cell) :=
  cells.map fun c => inspect runs c.input c.value

def limit (first last : Int) (c : Cell) :=
  2 * budget c.input (c.value first) (c.value last) - 1

def splits (n : Nat) (first last : Int) (c : Cell) :=
  min (n-2) (depth n * limit first last c)

private theorem lift_bound {x y z : Nat} (h : x ≤ y) : min z x ≤ min z y := by omega

-- Every cell starts with two evaluations and one comparison. Each
-- midpoint adds one evaluation and two comparisons. Ranks can later
-- be deduplicated, but different cells still pay for these searches.
theorem work {runs cells first last} (normal : Normal runs) (live : 0 < size runs)
    (good : ∀ c ∈ cells, Between c.value)
    (lo : select runs 0 = some first) (hi : select runs (size runs-1) = some last) :
    let scans := runsFor runs cells
    let bound := (cells.map (splits (size runs) first last)).sum
    (scans.flatMap Search.ranks).length ≤ (cells.map (limit first last)).sum ∧
      (scans.map Search.evaluations).sum ≤ 2*cells.length + bound ∧
      (scans.map Search.comparisons).sum ≤ cells.length + 2*bound := by
  induction cells with
  | nil => simp [runsFor]
  | cons c cs ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp good
    obtain ⟨earlier,evals,tests⟩ := ih tail
    have stride : (inspect runs c.input c.value).ranks.length ≤ limit first last c :=
      Nat.le_sub_one_of_lt (transitions normal live ok c.input lo hi)
    have info := accounting (atRank runs (shape c.input ∘ c.value)) (size runs)
    have mid : (inspect runs c.input c.value).midpoints ≤ splits (size runs) first last c :=
      Nat.le_trans info.2 (lift_bound (Nat.mul_le_mul_left _ stride))
    have count : (inspect runs c.input c.value).comparisons =
        1 + 2*(inspect runs c.input c.value).midpoints := info.1
    have reads : (inspect runs c.input c.value).evaluations =
        2 + (inspect runs c.input c.value).midpoints := rfl
    simp only [show runsFor runs (c::cs) = inspect runs c.input c.value :: runsFor runs cs from rfl,
      List.map_cons,List.length_cons,List.flatMap_cons,List.length_append,List.sum_cons]
    omega

private def orient (n : Nat) (reverse : Bool) (i : Nat) :=
  if reverse then n-1-i else i

-- Rank zero is checked once as the global reference. Both endpoints
-- are present before reflection, so it is always safe to remove zero.
def offsets (runs : List Span) (reverse : Bool) (cells : List Cell) :=
  let n := size runs
  let candidates := 0 :: (n-1) :: (runsFor runs cells).flatMap Search.ranks
  let unique := Std.HashSet.ofList (candidates.map (orient n reverse))
  unique.toList.filter (· != 0)

theorem offset_bound {runs} (live : 0 < size runs) (reverse cells) :
    (offsets runs reverse cells).length ≤ min (size runs-1)
      (1 + ((runsFor runs cells).flatMap Search.ranks).length) := by
  let n := size runs
  let changes := (runsFor runs cells).flatMap Search.ranks
  let raw := (0 :: (n-1) :: changes).map (orient n reverse)
  let unique := (Std.HashSet.ofList raw).toList
  have distinct : unique.Nodup := Std.HashSet.distinct_toList.imp (by simp)
  have seen (i) : i ∈ unique ↔ i ∈ raw := by
    simp [unique,Std.HashSet.mem_toList,Std.HashSet.mem_ofList]
  let xs := offsets runs reverse cells
  have keep : (0::xs).Nodup := List.nodup_cons.mpr ⟨by simp [xs,offsets],distinct.filter _⟩
  have inside : 0::xs ⊆ raw := by
    intro i mem
    rcases List.mem_cons.mp mem with rfl|later
    · cases reverse <;> simp [raw,orient]
    · exact (seen i).mp (List.mem_filter.mp later).1
  have legal : raw ⊆ List.range n := by
    intro i mem
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
    have lt : j < n := by
      rcases List.mem_cons.mp h with rfl|rest
      · exact live
      rcases List.mem_cons.mp rest with rfl|entry
      · exact Nat.sub_lt live (by decide)
      obtain ⟨t,hit,rank⟩ := List.mem_flatMap.mp entry
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hit
      exact rank_limit rank
    rw [List.mem_range,orient]
    split <;> omega
  have a := size_le keep inside
  have b := size_le keep (List.Subset.trans inside legal)
  simp only [List.length_cons,raw,List.length_map,List.length_range] at a b
  change xs.length ≤ min (n-1) (1+changes.length)
  omega

theorem axis {runs cells first last} (normal : Normal runs) (live : 0 < size runs)
    (good : ∀ c ∈ cells, Between c.value)
    (lo : select runs 0 = some first) (hi : select runs (size runs-1) = some last) (reverse) :
    (offsets runs reverse cells).length ≤ min (size runs-1) (1+(cells.map (limit first last)).sum) :=
  Nat.le_trans (offset_bound live reverse cells) (lift_bound
    (Nat.add_le_add_left (work normal live good lo hi).1 _))

def profile (cells : List Cell) (x : Int) :=
  cells.map fun c => shape c.input (c.value x)

theorem profile_convex {cells} (good : ∀ c ∈ cells, Between c.value) : Convex (profile cells) := by
  intro a x b l r h
  apply List.map_inj_left.mpr
  intro c mem
  exact convex (good _ mem) c.input l r (List.map_inj_left.mp h c mem)

-- The per-cell searches identify exactly the transitions of the
-- joint observation. They may report the same rank more than once.
theorem combined {runs cells} (normal : Normal runs)
    (good : ∀ c ∈ cells, Between c.value) (i : Nat) :
    i ∈ (runsFor runs cells).flatMap Search.ranks ↔
      i ∈ cuts (atRank runs (profile cells)) 0 (size runs-1) := by
  rw [runsFor,List.flatMap_map,List.mem_flatMap,transition normal (profile_convex good)]
  have step {c} (mem : c ∈ cells) :=
    transition normal (convex (good c mem) c.input) i
  change (∃ c ∈ cells, i ∈ cuts (atRank runs (shape c.input ∘ c.value)) 0 (size runs-1)) ↔ _
  by_cases valid : 0 < i ∧ i < size runs
  · have read (j : Nat) (h : j < size runs) : ∃ x, select runs j = some x := by
      rw [select_eq,List.getElem?_eq_getElem (by rwa [length])]
      exact ⟨_,rfl⟩
    obtain ⟨x,left⟩ := read (i-1) (by omega)
    obtain ⟨y,right⟩ := read i valid.2
    simp only [atRank,left,right,Option.map_some,ne_eq,Option.some.injEq,Function.comp_apply,
      valid.1,valid.2,true_and] at step ⊢
    simp only [profile,List.map_inj_left]
    constructor
    · rintro ⟨c,member,cut⟩ agree
      exact (step member).mp cut (agree _ member)
    · intro diff
      apply Classical.byContradiction
      intro missing
      apply diff
      intro c member
      exact Classical.byContradiction fun change =>
        missing ⟨c,member,(step member).mpr change⟩
  · constructor
    · rintro ⟨c,h,cut⟩
      exact (valid ⟨((step h).mp cut).1,((step h).mp cut).2.1⟩).elim
    · rintro ⟨pos,lt,_⟩
      exact (valid ⟨pos,lt⟩).elim

-- The reference and the selected answer are checked once each.
-- Reserve a joint replay only if more than one axis can vary.
def lfAllowance (axes : List (List Nat)) :=
  2 + (axes.map List.length).sum + if 1 < (axes.filter (!·.isEmpty)).length then 1 else 0

theorem lf_bound (axes : List (List Nat)) :
    lfAllowance axes ≤ 3 + (axes.map List.length).sum := by
  unfold lfAllowance
  split <;> omega

#print axioms transitions
#print axioms convex
#print axioms affine
#print axioms work
#print axioms axis
#print axioms combined
#print axioms lf_bound
end No.CellProfiles
