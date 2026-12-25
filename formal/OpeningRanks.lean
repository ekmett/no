import SignedOpening
import SignedSupport

/- Relate a concrete opening to an answer projection. Candidate ranks
   include rejected keys. A display position counts only survivors.
   Neither is a position in a shuffled traversal or a private row. -/
namespace No.OpeningRanks
open SignedText AnswerSupport SignedOpening

def answers (p : Projection) := p.keys.filter p.accepts

def eligible (d : Problem) (rows : List (List Int)) (key : List Int) :=
  (preimages d.call rows key).filter (fun row => within d row.toArray)

theorem eligible_iff {d : Problem} {rows} (table : computed d.call = some rows) (key) :
    (eligible d rows key).Nodup ∧ ∀ row, row ∈ eligible d rows key ↔
      (∃ full, build d row.toArray = some full) ∧ (d.call.shown row.toArray).toList = key := by
  obtain ⟨nd,mem⟩ := preimages_exact table key
  refine ⟨nd.filter _,fun row => ?_⟩
  rw [eligible,List.mem_filter,mem,within_iff,← Option.isSome_iff_exists,succeeds,d.source]
  exact ⟨fun ⟨⟨stmt,eq⟩,fit⟩ => ⟨⟨stmt,fit⟩,eq⟩,fun ⟨⟨stmt,fit⟩,eq⟩ => ⟨⟨stmt,eq⟩,fit⟩⟩

theorem answer_iff {d : Problem} {rows p} (table : computed d.call = some rows)
    (ok : support d.call (within d) = some p) (key) :
    key ∈ answers p ↔ ∃ row, row ∈ eligible d rows key := by
  rw [answers,support_iff ok]
  simp only [(eligible_iff table key).2]
  constructor
  · rintro ⟨a,full,hit,eq⟩
    exact ⟨a.toList,by simpa using And.intro (Exists.intro full hit) eq⟩
  · rintro ⟨row,⟨full,hit⟩,eq⟩
    exact ⟨row.toArray,_,hit,eq⟩

-- Canonical compact numbers, independent of text framing and of the
-- choice of representative returned by Projection.witness.
def read (text : String) : Option (List Nat) := do
  (← Boundary.compactFields text).mapM TextRecord.number

def payload (d : Problem) (a : Array Int) : Option (List Nat) := do
  let full ← build d a
  let cells ← Record.prepare d.ring full
  return Boundary.pack d.ring cells

theorem identifies {d text body a} (opened : Association d text body a) (b : Array Int) :
    payload d b = read text ↔ b = a := by
  obtain ⟨data,_,fields,nums,_,_,_,_,restored,built,recovered,_⟩ := opened
  have got : read text = some data := by simp [read,fields,nums]
  rw [got,payload,← compact_iff]
  constructor
  · rintro ⟨full,decoded,_,hit⟩
    rw [Option.some.inj (decoded.symm.trans restored),recovered] at hit
    exact (Option.some.inj hit).symm
  · rintro rfl
    exact ⟨_,restored,(build_iff.mp built).1,recovered⟩

private theorem perm {xs ys : List (List Int)} (left : xs.Nodup) (right : ys.Nodup)
    (same : ∀ key, key ∈ xs ↔ key ∈ ys) : xs.Perm ys := by
  rw [List.perm_iff_count]
  intro key
  rw [List.Nodup.count left,List.Nodup.count right]
  simp only [same key]

-- A full preimage may be any eligible completion. Comparing its packed
-- payload with this opening singles out exactly one, even under aliases.
theorem matched {d text body a rows} (opened : Association d text body a)
    (table : computed d.call = some rows) :
    (eligible d rows (d.call.shown a).toList).filter
      (fun row => payload d row.toArray == read text) = [a.toList] := by
  obtain ⟨nd,mem⟩ := eligible_iff table (d.call.shown a).toList
  apply List.Perm.eq_singleton
  apply perm (nd.filter _) (by simp)
  intro row
  rw [List.mem_filter,beq_iff_eq,identifies opened,List.mem_singleton]
  constructor
  · rintro ⟨_,rfl⟩
    simp
  · rintro rfl
    obtain ⟨_,_,_,_,_,_,_,_,_,built,_⟩ := opened
    rw [mem,Array.toArray_toList]
    exact ⟨⟨⟨_,built⟩,rfl⟩,rfl⟩

theorem index_iff {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (nd : xs.Nodup)
    {key : α} (mem : key ∈ xs) (i : Nat) : xs[i]? = some key ↔ i = xs.idxOf key := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | rest
    · cases i with
      | zero => simp
      | succ i =>
        have miss : xs[i]? ≠ some key := fun hit => fresh (List.mem_iff_getElem?.mpr ⟨_,hit⟩)
        simp [miss]
    · have ne : x ≠ key := by rintro rfl; contradiction
      cases i <;> simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,ne,ih tail rest]

theorem ranks {d text body a p} (opened : Association d text body a)
    (ok : support d.call (within d) = some p) :
    let key := (d.call.shown a).toList
    p.accepts key = true ∧ (∀ i, p.key? i = some key ↔ i = p.keys.idxOf key) ∧
      ∀ j, (answers p)[j]? = some key ↔ j = (answers p).idxOf key := by
  obtain ⟨_,_,_,_,_,_,_,_,_,built,_⟩ := opened
  have mem := (support_iff ok _).mpr ⟨a,_,built,rfl⟩
  obtain ⟨candidate,accepted⟩ := List.mem_filter.mp mem
  have nd := (support_ok ok).distinct
  exact ⟨accepted,fun i => by rw [Projection.key_eq,index_iff nd candidate],
    index_iff (nd.filter _) mem⟩

-- Equality of visible ranks forgets the hidden inputs. Equality of
-- compact fields recovers them. Neither assertion compares proof pins.
theorem same_rank {d text next body more a b p}
    (first : Association d text body a) (second : Association d next more b)
    (ok : support d.call (within d) = some p) :
    let i := p.keys.idxOf (d.call.shown a).toList
    let j := p.keys.idxOf (d.call.shown b).toList
    (i = j ↔ d.call.shown a = d.call.shown b) ∧
      (Boundary.compactFields text = Boundary.compactFields next ↔
        i = j ∧ d.call.hidden a = d.call.hidden b) := by
  have eq : p.keys.idxOf (d.call.shown a).toList = p.keys.idxOf (d.call.shown b).toList ↔
      d.call.shown a = d.call.shown b := by
    constructor
    · intro same
      have x := ((ranks first ok).2.1 _).mpr rfl
      have y := ((ranks second ok).2.1 _).mpr same
      exact Array.toList_inj.mp (Option.some.inj (x.symm.trans y))
    · intro h
      rw [h]
  exact ⟨eq,(coordinates first second).trans (and_congr_left' eq.symm)⟩

-- The integer census and the width-limited one share candidate
-- positions. Deleting unsupported keys preserves their relative order.
theorem integer {d : Problem} {p q} (ok : support d.call (within d) = some p)
    (all : support d.call = some q) :
    p.keys = q.keys ∧ answers p = (answers q).filter p.accepts := by
  obtain ⟨_,same,keep⟩ := support_relax ok all (fun _ _ _ => rfl)
  have eq : p.keys = q.keys := List.ext_getElem? (fun i => by
    rw [← Projection.key_eq,← Projection.key_eq,same])
  refine ⟨eq,?_⟩
  rw [answers,answers,eq,List.filter_filter]
  apply List.filter_congr
  intro key _
  cases h : p.accepts key
  · simp
  · simp [keep _ h]

-- The same raw position survives widening. Other keys or other private
-- rows at this position may also become available.
theorem wider {w v source d e p r text body a}
    (smallPlan : problem w source = some d) (largePlan : problem v source = some e)
    (width : d.plan.width ≤ e.plan.width)
    (small : support d.call (within d) = some p)
    (large : support e.call (within e) = some r) (opened : Association d text body a) :
    let key := (d.call.shown a).toList
    r.key? (p.keys.idxOf key) = some key ∧ r.accepts key = true ∧
      ∀ rows, eligible d rows key =
        (eligible e rows key).filter (fun row => within d row.toArray) := by
  obtain ⟨_,keys,keep,_⟩ := support_wider smallPlan largePlan width small large
  obtain ⟨pass,unique,_⟩ := ranks opened small
  refine ⟨by rw [← keys]; exact (unique _).mpr rfl,keep _ pass,fun rows => ?_⟩
  have same := Option.some.inj ((problem_ok smallPlan).1.symm.trans (problem_ok largePlan).1)
  have eq : d.query = e.query := by rw [d.source,e.source,same]
  rw [eligible,eligible,← same,List.filter_filter]
  apply List.filter_congr
  intro row _
  cases h : within d row.toArray with
  | false => simp
  | true =>
    have fit := (within_iff.mp h).mono (Nat.sub_le_sub_right width 1)
    rw [eq] at fit
    simp
    exact within_iff.mpr fit

-- The deck visits the accepted answers in an arbitrary order. For
-- computed queries, sorting any complete draw gives the same numeric
-- tuple order, so every display position in ranks remains meaningful.
theorem numeric {d : Application} {allow p ts} (ok : support d allow = some p)
    (active : d.equations.isEmpty = false)
    (valid : ts ∈ AnswerShuffle.transcripts p.size) :
    ∃ seen, AnswerShuffle.sample p ts = some seen ∧ seen.Nodup ∧
      seen.mergeSort (fun x y => decide (x ≤ y)) = answers p := by
  have verified := support_ok ok
  obtain ⟨seen,sample,nd,mem⟩ := AnswerShuffle.exhaustive verified valid
  have same : seen.Perm (answers p) :=
    perm nd (verified.distinct.filter _) fun k => (mem k).trans (verified.exact k).symm
  refine ⟨seen,sample,nd,List.Perm.eq_of_sorted (le:=(· ≤ ·))
    (fun _ _ _ _ => List.le_antisymm) ?_ ((support_order ok active).filter _)
    ((List.mergeSort_perm ..).trans same)⟩
  apply (List.sorted_mergeSort (le:=fun x y : List Int => decide (x ≤ y)) ?_ ?_ _).imp
  · exact fun h => of_decide_eq_true h
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total

#print axioms eligible_iff
#print axioms answer_iff
#print axioms identifies
#print axioms matched
#print axioms ranks
#print axioms same_rank
#print axioms integer
#print axioms wider
#print axioms numeric
end No.OpeningRanks
