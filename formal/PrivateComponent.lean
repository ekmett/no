import PolynomialSupport
import Rectangle
import ReplayBudget

/- The public pivots have already been chosen. A separate component
   can remain in the assignment at radix one, after checking its own
   original equations, guards and aliases. This concerns scalar rows.
   The named LF constructor and its proof spine still require replay. -/
namespace No.PrivateComponent
open SignedText AnswerSupport.Components
open Rectangle (Box Axis)

def localQuery (q : Query) (i : Nat) := freeze q (partition q) ((partition q).owner i)
def inspect (q : Query) (i : Nat) := PolynomialSupport.compileAt (localQuery q i) i

variable {q : Query} {i : Nat} {r : SpanRows.Row} {rs : Axis}

private theorem localize (scope : q.Scoped) (slot : i < q.args.size)
    (hit : inspect q i = some (r,rs)) {vs} (ok : Statement q vs) :
    ∃ x ∈ RankedRuns.values rs, ∀ j, (partition q).owner j = (partition q).owner i →
      (SpanRows.values r x)[j]? = vs[j]? := by
  have live := key_mem (d:=partition q) slot
  obtain ⟨a,valid,keep⟩ := freeze_ok scope (AnswerSupport.Components.independent scope (List.ne_nil_of_mem live))
    ((partition q).owner i) ok
  obtain ⟨inside,same⟩ := ((PolynomialSupport.compileAt_ok hit).2.2 a).mp valid
  exact ⟨_,inside,by rw [same]; exact keep⟩

theorem empty (scope : q.Scoped) (slot : i < q.args.size)
    (hit : inspect q i = some (r,rs)) (none : RankedRuns.size rs = 0) :
    ¬ ∃ vs, Statement q vs := by
  rintro ⟨vs,valid⟩
  obtain ⟨_,inside,_⟩ := localize scope slot hit valid
  rw [List.eq_nil_of_length_eq_zero ((RankedRuns.length rs).trans none)] at inside
  contradiction

-- Keep every occurrence in its original position, including a value
-- read more than once. The charges can depend on the whole literal.
theorem fixed (scope : q.Scoped) (slot : i < q.args.size)
    (hit : inspect q i = some (r,rs)) (one : RankedRuns.size rs = 1) :
    ∃ x, RankedRuns.select rs 0 = some x ∧
      (∀ v, Statement (localQuery q i) v ↔ v = SpanRows.values r x) ∧
      ∀ vs, Statement q vs →
        (∀ j, (partition q).owner j = (partition q).owner i →
          vs[j]? = (SpanRows.values r x)[j]?) ∧
        ∀ fs : List ReplayBudget.Fee,
          (∀ f ∈ fs, (partition q).owner f.slot = (partition q).owner i) →
          ReplayBudget.bill fs vs = ReplayBudget.bill fs (SpanRows.values r x) := by
  obtain ⟨x,xs⟩ := List.length_eq_one_iff.mp ((RankedRuns.length rs).trans one)
  obtain ⟨_,root,valid⟩ := PolynomialSupport.compileAt_ok hit
  have pos := root x (by simp [xs])
  refine ⟨x,by simp [RankedRuns.select_eq,xs],?_,?_⟩
  · intro v
    rw [valid,xs,List.mem_singleton]
    constructor
    · rintro ⟨eq,rfl'⟩
      rwa [eq,eq_comm] at rfl'
    · rintro rfl
      simp [pos]
  · intro vs stmt
    obtain ⟨y,h,keep⟩ := localize scope slot hit stmt
    rw [xs,List.mem_singleton] at h
    subst y
    refine ⟨fun j eq => (keep j eq).symm,?_⟩
    intro fs reads
    unfold ReplayBudget.bill
    apply congrArg List.sum
    exact List.map_congr_left fun f mem => by
      simp [ReplayBudget.Fee.atRow,keep _ (reads f mem)]

-- Distinct surviving ranks genuinely give different original values
-- in the local component. Caller support may itself be empty.
theorem alternatives (hit : inspect q i = some (r,rs)) (many : 1 < RankedRuns.size rs) :
    ∃ a b, Statement (localQuery q i) a ∧ Statement (localQuery q i) b ∧ a[i]? ≠ b[i]? := by
  obtain ⟨sorted,root,valid⟩ := PolynomialSupport.compileAt_ok hit
  cases xs : RankedRuns.values rs with
  | nil => simp [←RankedRuns.length,xs] at many
  | cons x tail =>
    cases tail with
    | nil => simp [←RankedRuns.length,xs] at many
    | cons y tail =>
      have lt := sorted.sorted
      rw [xs,List.pairwise_cons] at lt
      have left := root x (by simp [xs])
      have right := root y (by simp [xs])
      refine ⟨SpanRows.values r x,SpanRows.values r y,?_,?_,?_⟩
      · rw [valid,left]; simp [xs]
      · rw [valid,right]; simp [xs]
      · intro eq
        rw [eq,right] at left
        exact Int.ne_of_lt (lt.1 y List.mem_cons_self) left.symm

private theorem append_keys (pub : Box) {x} (single : RankedRuns.values rs = [x]) :
    Rectangle.keys (pub ++ [rs]) = (Rectangle.keys pub).map (· ++ [x]) := by
  induction pub with
  | nil => simp [Rectangle.keys,single]
  | cons a pub ih =>
    simp [Rectangle.keys,ih,List.map_flatMap,Function.comp_def]

-- This holds at every rank, including out-of-bounds requests. Apply
-- repeatedly for several independent private components.
theorem same_rank (hit : inspect q i = some (r,rs)) (one : RankedRuns.size rs = 1)
    {pub : Box} (ordered : Rectangle.Sorted pub) :
    Rectangle.width (pub ++ [rs]) = Rectangle.width pub ∧
    ∀ rank, Rectangle.select (pub ++ [rs]) rank = do
      let xs ← Rectangle.select pub rank
      return xs ++ [← RankedRuns.select rs 0] := by
  obtain ⟨x,single⟩ := List.length_eq_one_iff.mp ((RankedRuns.length rs).trans one)
  have sorted : Rectangle.Sorted (pub ++ [rs]) := by
    rw [Rectangle.Sorted,List.forall_mem_append]
    exact ⟨ordered,by simpa using (PolynomialSupport.compileAt_ok hit).1⟩
  constructor
  · rw [← Rectangle.length,append_keys pub single,List.length_map,Rectangle.length]
  · intro rank
    rw [Rectangle.select_eq sorted,Rectangle.select_eq ordered,append_keys pub single,
      List.getElem?_map,RankedRuns.select_eq,single]
    cases (Rectangle.keys pub)[rank]? <;> rfl

#print axioms empty
#print axioms fixed
#print axioms alternatives
#print axioms same_rank
-- Scalar guard fragment of the named constructor test. The other
-- component is frozen. h² = 9 and z + h = 1 still constrain this row.
#guard Id.run do
  let check := fun cut => do
    let call ← Application.parse ("p : int -> int -> int -> type = x h z => " ++
      "lt -5 x & lt x 5 & not (ne (int_mul h h) 9) & not (ne (int_add z h) 1)" ++
      cut ++ ". %query p _ _ _.")
    let (fields,runs) ← inspect call.query 1
    return (RankedRuns.size runs,(RankedRuns.select runs 0).map (SpanRows.values fields))
  return (check "").map Prod.fst == some 2 &&
    check " & ne h -3" == some (1,some #[0,3,-2]) &&
    check " & ne h -3 & ne h 3" == some (0,none)

end No.PrivateComponent
