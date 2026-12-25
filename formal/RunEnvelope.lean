import ReplayTrace

/- One affine assignment across several disjoint runs. Search the
   legal ranks for sign transitions, without visiting excluded points
   or paying a separate replay at every interval boundary. -/
namespace No.RunEnvelope
open RankedRuns

private def search (fits : Nat → Bool) (lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel+1 =>
    if lo < hi then
      let mid := (lo+hi)/2
      if fits mid then search fits lo mid fuel
      else search fits (mid+1) hi fuel
    else lo

private theorem searched (fits : Nat → Bool) (goal lo hi fuel : Nat)
    (before : lo ≤ goal) (after : goal ≤ hi)
    (bound : hi-lo < 2^fuel) (valid : ∀ i, lo ≤ i → i < hi → (fits i = true ↔ goal ≤ i)) :
    search fits lo hi fuel = goal := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [search]
    simp at bound
    omega
  | succ fuel ih =>
    rw [Nat.pow_succ] at bound
    rw [search]
    split
    · dsimp only
      have h := valid ((lo+hi)/2) (by omega) (by omega)
      split
      · apply ih _ _ before (h.mp (by assumption)) (by omega)
        intro i small large
        exact valid _ small (by omega)
      · have gt := mt h.mpr (by assumption)
        apply ih _ _ (by omega) after (by omega)
        intro i small large
        exact valid _ (by omega) large
    · omega

-- No threshold means the least legal root, if there is one.
def permits (cut : Option Int) (x : Int) := cut.all (fun lo => decide (lo ≤ x))

def boundary (rs : List Span) (test : Int → Bool) :=
  let size := RankedRuns.size rs
  search (fun i => (select rs i).any test) 0 size (size.log2+1)

def index (rs : List Span) (cut : Option Int) := boundary rs (permits cut)

def first (rs : List Span) (cut : Option Int) := select rs (index rs cut)

theorem sorted_at {rs : List Span} (normal : Normal rs)
    {i j : Nat} (lt : j < (values rs).length) (le : i ≤ j) :
    (values rs)[i] ≤ (values rs)[j] := by
  rcases Nat.eq_or_lt_of_le le with rfl | earlier
  · exact Int.le_refl _
  · exact Int.le_of_lt (List.pairwise_iff_getElem.mp normal.sorted i j (by omega) lt earlier)

private theorem reached {rs : List Span} (normal : Normal rs)
    {test : Int → Bool} (rising : ∀ x y, x ≤ y → test x = true → test y = true)
    {i : Nat} (legal : i < (values rs).length) :
    test (values rs)[i] = true ↔ (values rs).findIdx test ≤ i := by
  constructor
  · intro yes
    exact Nat.le_of_not_gt (fun smaller => by
      have := List.not_of_lt_findIdx smaller
      rw [this] at yes
      contradiction)
  · intro le
    have enough := Nat.lt_of_le_of_lt le legal
    exact rising _ _ (sorted_at normal legal le) (List.findIdx_getElem (w:=enough))

theorem boundary_eq {rs} (normal : Normal rs) {test : Int → Bool}
    (rising : ∀ x y, x ≤ y → test x = true → test y = true) :
    boundary rs test = (values rs).findIdx test := by
  apply searched
  · exact Nat.zero_le _
  · rw [← length]; exact List.findIdx_le_length
  · simpa using (Nat.lt_log2_self (n:=size rs))
  · intro i _ legal
    rw [← length] at legal
    rw [select_eq,List.getElem?_eq_getElem legal,Option.any_some]
    exact reached normal rising legal

theorem boundary_at {rs} (normal : Normal rs) {test : Int → Bool}
    (rising : ∀ x y, x ≤ y → test x = true → test y = true)
    {i : Nat} (legal : i < (values rs).length) :
    test (values rs)[i] = true ↔ boundary rs test ≤ i := by
  rw [boundary_eq normal rising]
  exact reached normal rising legal

theorem index_eq {rs} (normal : Normal rs) (cut) :
    index rs cut = (values rs).findIdx (permits cut) := by
  apply boundary_eq normal
  intro x y le ok
  cases cut with
  | none => rfl
  | some z => exact decide_eq_true (Int.le_trans (of_decide_eq_true ok) le)

theorem earliest {rs cut x} (normal : Normal rs) :
    first rs cut = some x ↔ x ∈ values rs ∧ permits cut x = true ∧
      ∀ y ∈ values rs, permits cut y = true → x ≤ y := by
  rw [first,index_eq normal,select_eq]
  constructor
  · intro found
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp found
    refine ⟨List.getElem_mem lt,List.findIdx_getElem,?_⟩
    intro y mem good
    obtain ⟨j,legal,rfl⟩ := List.mem_iff_getElem.mp mem
    apply sorted_at normal legal
    exact Nat.le_of_not_gt fun earlier => by
      have := List.not_of_lt_findIdx earlier
      rw [this] at good
      contradiction
  · rintro ⟨mem,hit,minimal⟩
    have found := List.findIdx_lt_length_of_exists (p:=permits cut) ⟨x,mem,hit⟩
    obtain ⟨j,legal,rfl⟩ := List.mem_iff_getElem.mp mem
    have le : (values rs).findIdx (permits cut) ≤ j := by
      apply Nat.le_of_not_gt
      intro earlier
      rw [List.not_of_lt_findIdx earlier] at hit
      contradiction
    rw [List.getElem?_eq_getElem found]
    exact congrArg some (Int.le_antisymm (sorted_at normal legal le)
      (minimal _ (List.getElem_mem found) List.findIdx_getElem))

private theorem reaches {rs x cut} (normal : Normal rs)
    (mem : x ∈ values rs) (fit : permits cut x = true) :
    ∃ y, first rs cut = some y ∧ y ≤ x := by
  have bound := List.findIdx_lt_length_of_exists (p:=permits cut) ⟨x,mem,fit⟩
  have chosen : first rs cut = some ((values rs)[(values rs).findIdx (permits cut)]) := by
    rw [first,index_eq normal,select_eq,List.getElem?_eq_getElem bound]
  exact ⟨_,chosen,((earliest normal).mp chosen).2.2 _ mem fit⟩

theorem absent {rs cut} (normal : Normal rs) :
    first rs cut = none ↔ ∀ x ∈ values rs, permits cut x = false := by
  constructor
  · intro empty x mem
    cases fit : permits cut x
    · rfl
    · obtain ⟨_,hit,_⟩ := reaches normal mem fit
      rw [empty] at hit
      contradiction
  · intro all
    cases h : first rs cut with
    | none => rfl
    | some x =>
      obtain ⟨mem,good,_⟩ := (earliest normal).mp h
      rw [all _ mem] at good
      contradiction

open SpanRows (Poly Row)

private def crossing (rs : List Span) (p : Poly) :=
  if 0 < p.x then first rs (some (-(p.bias / p.x))) else none

-- The same probes suffice for every legal run of this one row.
def probes (rs : List Span) (row : Row) :=
  (Std.HashSet.ofList ((first rs none).toList ++ row.toList.filterMap (crossing rs))).toList

theorem count (rs : List Span) (row : Row) : (probes rs row).length ≤ row.size+1 := by
  rw [probes,Std.HashSet.length_toList]
  apply Nat.le_trans Std.HashSet.size_ofList_le
  rw [List.length_append]
  have size : (row.toList.filterMap (crossing rs)).length ≤ row.size := by
    simpa using List.length_filterMap_le (crossing rs) row.toList
  cases first rs none <;> simp <;> omega

private theorem seen {rs row x} :
    x ∈ probes rs row ↔ first rs none = some x ∨ ∃ p ∈ row, crossing rs p = some x := by
  simp [probes,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.mem_filterMap]

theorem legal {rs row x} (normal : Normal rs) (probe : x ∈ probes rs row) : x ∈ values rs := by
  rcases seen.mp probe with base | ⟨p,_,hit⟩
  · exact ((earliest normal).mp base).1
  unfold crossing at hit
  split at hit
  · exact ((earliest normal).mp hit).1
  · contradiction

theorem cover {rs row x} (normal : Normal rs) (linear : ∀ p ∈ row, p.y = 0)
    (inside : x ∈ values rs) :
    ∃ y ∈ probes rs row, y ≤ x ∧ SignEnvelope.dominates row x y := by
  obtain ⟨low,found,le⟩ := reaches (cut:=none) normal inside rfl
  apply SignEnvelope.cover linear ⟨low,seen.mpr (.inl found),le⟩
  intro p mem pos high
  obtain ⟨y,cross,before⟩ := reaches (cut:=some (-(p.bias / p.x))) normal inside
    (decide_eq_true high)
  have reaches := of_decide_eq_true ((earliest normal).mp cross).2.1
  exact ⟨_,seen.mpr (.inr ⟨p,mem,by rw [crossing,if_pos pos,cross]⟩),reaches,before⟩

-- For exact sign profiles orient each falling slot towards its first
-- negative integer. At integer arguments -1-v is nonnegative iff v < 0.
private def orient (p : Poly) : Poly :=
  if p.x < 0 then ⟨-p.x,-p.y,-1-p.bias⟩ else p

def profiles (rs : List Span) (row : Row) := probes rs (row.map orient)

theorem profile_count (rs : List Span) (row : Row) :
    (profiles rs row).length ≤ row.size+1 := by simpa [profiles] using count rs (row.map orient)

theorem profiles_legal {rs row x} (normal : Normal rs)
    (hit : x ∈ profiles rs row) : x ∈ values rs := legal normal hit

theorem representative {rs x} {row : Row}
    (normal : Normal rs) (linear : ∀ p ∈ row, p.y = 0) (inside : x ∈ values rs) :
    ∃ y ∈ profiles rs row, y ≤ x ∧
      ∀ p ∈ row, 0 ≤ SpanCheck.eval p x ↔ 0 ≤ SpanCheck.eval p y := by
  have affine : ∀ f ∈ row.map orient, f.y = 0 := by
    intro f mem
    obtain ⟨p,h,rfl⟩ := Array.mem_map.mp mem
    unfold orient
    split <;> simp [linear p h]
  obtain ⟨y,test,le,dom⟩ := cover normal affine inside
  refine ⟨y,test,le,?_⟩
  intro p mem
  have hit := dom _ (Array.mem_map_of_mem mem)
  have zero := linear _ mem
  by_cases negative : p.x < 0
  · have decreasing := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt negative) le
    simp only [orient,if_pos negative,SpanCheck.eval,QuadraticBounds.term,zero,
      Int.neg_zero,Int.zero_mul,Int.neg_mul] at hit ⊢
    omega
  · have increasing := Int.mul_le_mul_of_nonneg_left le (Int.not_lt.mp negative)
    simp only [orient,if_neg negative,SpanCheck.eval,QuadraticBounds.term,zero,Int.zero_mul] at hit ⊢
    omega

-- The implication must hold across the legal roots of this row.
-- It need not hold at any root in a gap.
theorem monotone_test {rs} {row : Row} (normal : Normal rs)
    (linear : ∀ p ∈ row, p.y = 0) (test : Int → Bool)
    (success : ∀ x ∈ values rs, ∀ y ∈ values rs,
      SignEnvelope.dominates row x y → test y = true → test x = true) :
    (probes rs row).all test = true ↔ ∀ x ∈ values rs, test x = true := by
  rw [List.all_eq_true]
  constructor
  · intro checked x inside
    obtain ⟨y,probe,_,dom⟩ := cover normal linear inside
    exact success x inside y (legal normal probe) dom (checked y probe)
  · intro checked y probe
    exact checked _ (legal normal probe)

-- Matching the full sign vector permits arbitrary variation *between*
-- profiles. Within one profile only the decision needs to agree.
theorem profile_test {rs} {row : Row} (normal : Normal rs)
    (linear : ∀ p ∈ row, p.y = 0) (test : Int → Bool)
    (same : ∀ x ∈ values rs, ∀ y ∈ values rs,
      (∀ p ∈ row, 0 ≤ SpanCheck.eval p x ↔ 0 ≤ SpanCheck.eval p y) → test x = test y) :
    (profiles rs row).all test = true ↔ ∀ x ∈ values rs, test x = true := by
  rw [List.all_eq_true]
  constructor
  · intro checked x inside
    obtain ⟨y,probe,_,signs⟩ := representative normal linear inside
    exact (same x inside y (profiles_legal normal probe) signs).trans (checked _ probe)
  · intro checked y probe
    exact checked _ (profiles_legal normal probe)

open AffineCover (Input)
open ReplayTrace (Reader Corresponds)

def full (row : Row) (x : Int) := (SpanRows.values row x).toList
def key (src : Input) (row : Row) (x : Int) := AnswerSupport.select src.mask (full row x)

def paid (r : Reader) (src : Input) (row : Row) (x : Int) :=
  (SignEnvelope.run r.checker r.limit src (key src row x) (full row x)).isSome

private theorem paid_iff {r : Reader} {src row x code}
    (law : Corresponds r) (plain : r.extraInputs = 0)
    (eligible : r.checker.eligible src = true)
    (layout : ReplayTrace.compile src.query (r.layout src) = some code)
    (valid : src.holds (key src row x) (full row x)) :
    paid r src row x = true ↔
      (ReplayTrace.trace (r.layout src).sites code (SpanRows.values row x)).length < r.limit := by
  have actual := law plain _ eligible _ _ valid
  obtain ⟨stmt,extra,shown⟩ := valid
  simp only [ReplayTrace.trial,layout,if_pos (And.intro stmt extra),shown] at actual
  simp only [full,Array.toArray_toList] at actual
  by_cases room : (ReplayTrace.trace (r.layout src).sites code (SpanRows.values row x)).length < r.limit
  all_goals simp [paid,SignEnvelope.run,Reader.checker,full,actual,ReplayTrace.meter,
    room,ReplayTrace.Report.result,guard]

-- Restrict to one checker shape, one assignment and its legal
-- representative set. This requires no success at an excluded root.
theorem replay {rs row} {r : Reader} {src : Input}
    (normal : Normal rs) (linear : ∀ p ∈ row, p.y = 0)
    (law : Corresponds r) (plain : r.extraInputs = 0)
    (eligible : r.checker.eligible src = true)
    (valid : ∀ x ∈ values rs, src.holds (key src row x) (full row x)) :
    (profiles rs row).all (paid r src row) = true ↔
      ∀ x ∈ values rs, paid r src row x = true := by
  obtain ⟨code,layout⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp eligible).2
  apply profile_test normal linear
  intro x legalX y legalY same
  apply Bool.eq_iff_iff.mpr
  rw [paid_iff law plain eligible layout (valid x legalX),
    paid_iff law plain eligible layout (valid y legalY),ReplayTrace.same_signs same]

-- Opposing signs meet at zero. The endpoints alone miss precisely
-- the profile where both literals require widening.
#guard Id.run do
  let row : Row := #[⟨1,0,0⟩,⟨-1,0,0⟩]
  let before := profiles [⟨-1,1⟩] row
  let after := profiles [⟨-1,-1⟩,⟨1,1⟩] row
  return before.mergeSort == [-1,0,1] && after.mergeSort == [-1,1] &&
    (profiles [] row).isEmpty && (first [] none).isNone

-- The two interior holes contain unrelated rising thresholds.
-- The same legal root may cover several crossings without probing
-- the gap. Negative slopes change at their first strictly negative value.
#guard Id.run do
  let h : Int := 2^270
  let rs := [Span.mk (-h) (-1),⟨1,2⟩,⟨8,h⟩]
  let row : Row := #[⟨1,0,0⟩,⟨-1,0,0⟩,⟨-1,0,1⟩,⟨2,0,-7⟩,⟨0,0,-5⟩,⟨2,0,-7⟩]
  return first rs none == some (-h) && first rs (some 0) == some 1 &&
    first rs (some 4) == some 8 && first rs (some h) == some h &&
    (first rs (some (h+1))).isNone &&
    (probes rs row).mergeSort == [-h,1,8] && (profiles rs row).mergeSort == [-h,1,2,8]

#print axioms index_eq
#print axioms earliest
#print axioms absent
#print axioms count
#print axioms legal
#print axioms cover
#print axioms profile_count
#print axioms profiles_legal
#print axioms representative
#print axioms monotone_test
#print axioms profile_test
#print axioms replay
end No.RunEnvelope
