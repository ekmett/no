import Rectangle
import AffineEndpoints

/- One affine class, in original source coordinates. The arithmetic
   proof includes the private fields. The first varying public field
   determines rank direction even when the representative is hidden. -/
namespace No.AffineLine
open SignedText SpanRows RankedRuns
open AffineCover.Dense (Alternative)
open AffineView (View)
open AnswerShuffle (Key)

private def free (args : List Arg) := args.map (·.value.isNone)

-- The enclosure returns one view per unpinned occurrence, including
-- repeated fields. Reinsert all literal arguments at their exact slots.
private def restoreOne (tail : List View → Option (List Poly)) (a : Arg) (vs : List View) :=
  match a.value with
  | some z => (tail vs).map (constant z :: ·)
  | none =>
    match vs with
    | [] => none
    | v::rest => (tail rest).map (view v :: ·)

private def restore : List Arg → List View → Option (List Poly)
  | [] => fun vs => if vs.isEmpty then some [] else none
  | a::args => restoreOne (restore args) a

private theorem affine {args vs fs} (ok : restore args vs = some fs) :
    ∀ p ∈ fs, p.y = 0 := by
  induction args generalizing vs fs with
  | nil => cases vs <;> simp_all [restore]
  | cons a args ih =>
    rw [restore,restoreOne.eq_def] at ok
    split at ok
    · obtain ⟨_,done,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨rfl,ih done⟩
    split at ok
    · contradiction
    · obtain ⟨_,done,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨rfl,ih done⟩

private theorem restored {args vs fs xs x} (ok : restore args vs = some fs)
    (size : args.length = xs.length)
    (pins : ∀ t ∈ args.zip xs, t.1.value = none ∨ t.1.value = some t.2)
    (visible : AnswerSupport.select (free args) xs = vs.map (fun v => v.eval x)) :
    xs = fs.map (SpanCheck.eval · x) := by
  induction args generalizing vs xs fs with
  | nil => cases xs <;> cases vs <;> simp_all [restore]
  | cons a args ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rw [List.length_cons,List.length_cons] at size
      rw [List.zip_cons_cons] at pins
      obtain ⟨pin,rest⟩ := List.forall_mem_cons.mp pins
      rw [restore,restoreOne.eq_def] at ok
      split at ok
      · next value =>
        obtain ⟨_,done,rfl⟩ := Option.map_eq_some_iff.mp ok
        simp [value] at pin
        simp [free,AnswerSupport.select,value] at visible
        rw [List.map_cons,eval_constant,pin,ih done (Nat.succ.inj size) rest visible]
      next no =>
        split at ok
        · contradiction
        · obtain ⟨_,done,rfl⟩ := Option.map_eq_some_iff.mp ok
          simp [free,AnswerSupport.select,no] at visible
          rw [List.map_cons,eval_view,← visible.1,ih done (Nat.succ.inj size) rest visible.2]

-- Constant slots cannot be the first difference. Stop at the first
-- nonconstant visible one, regardless of its position in the heap.
def direction : List Poly → Option Bool
  | [] => none
  | p :: ps =>
    if p.y ≠ 0 then none
    else if p.x = 0 then direction ps else some (decide (p.x < 0))

-- Only the constant prefix and the pivot are inspected. A quadratic
-- slot cannot be skipped to obtain an order from a later affine field.
theorem direction_cons {p ps rev} (ok : direction (p::ps) = some rev) :
    p.y = 0 ∧ (if p.x = 0 then direction ps else some (decide (p.x < 0))) = some rev := by
  rw [direction] at ok
  split at ok
  · contradiction
  exact ⟨by omega,ok⟩

-- For ordinary affine rows this is the original first-slope search.
theorem direction_affine {ps : List Poly} (linear : ∀ p ∈ ps, p.y = 0) :
    direction ps = (ps.find? (fun p => decide (p.x ≠ 0))).map (fun p => decide (p.x < 0)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨flat,rest⟩ := List.forall_mem_cons.mp linear
    by_cases zero : p.x = 0 <;> simp [direction,List.find?,flat,zero,ih rest]

structure Line where
  runs : List Span
  fields : Row
  reverse : Bool

private def surviving (g : AnswerSupport.Group) (q : Query) (r : Row) :=
  let spans := AffineCover.spans g.gaps ⟨g.low,g.high⟩
  exclude spans (exclusions q r)

private theorem retained {g : AnswerSupport.Group} {q r x}
    (hit : ∃ s ∈ AffineCover.spans g.gaps ⟨g.low,g.high⟩, s.has x)
    (valid : Statement q (SpanRows.values r x)) :
    x ∈ RankedRuns.values (surviving g q r) := by
  exact (exclude_mem ..).mpr ⟨hit,exclusions_ok valid⟩

private theorem cleared (g : AnswerSupport.Group) (q : Query) (r : Row) :
    ∀ x ∈ RankedRuns.values (surviving g q r), x ∉ exclusions q r :=
  fun _ mem => ((exclude_mem ..).mp mem).2

def compile (a : Alternative) : Option Line := do
  let args := a.query.args.toList
  guard (a.mask.length = args.length)
  let g ← AnswerSupport.enclose a.query (free args)
  match h : restore args (g.anchor :: g.members) with
  | none => failure
  | some fs =>
    let rev ← direction (AnswerSupport.select a.mask fs)
    let runs := surviving g a.query fs.toArray
    guard (AffineEndpoints.reduced a.query fs.toArray runs
      (by simpa using affine h) (cleared g a.query fs.toArray))
    return ⟨runs,fs.toArray,rev⟩

def Line.image (p : Line) (vs : Array Int) :=
  ∃ x ∈ RankedRuns.values p.runs, SpanRows.values p.fields x = vs

structure Ranked (a : Alternative) (p : Line) : Prop where
  normal : Normal p.runs
  oriented : direction (AnswerSupport.select a.mask p.fields.toList) = some p.reverse

structure Exact (a : Alternative) (p : Line) : Prop extends Ranked a p where
  linear : ∀ f ∈ p.fields, f.y = 0
  rows : ∀ vs, Statement a.query vs ↔ p.image vs

theorem compiled {a p} (ok : compile a = some p) : Exact a p := by
  simp only [compile,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,g,enclosed,ok⟩ := ok
  split at ok
  · contradiction
  rename_i fs restoredFields
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨rev,way,_,pass,rfl⟩ := ok
  simp [guard] at pass
  have normalized : Normal (surviving g a.query fs.toArray) := exclude_normal ..
  rw [AffineEndpoints.reduced_eq normalized] at pass
  refine ⟨⟨normalized,?_⟩,by simpa using affine restoredFields,?_⟩
  · simpa using way
  intro vs
  constructor
  · intro stmt
    obtain ⟨i,lo,hi,read⟩ := AnswerSupport.enclose_ok enclosed stmt
    let x := g.gaps.decode i
    have found := (AffineCover.spans_iff g.gaps ⟨g.low,g.high⟩ x).mpr ⟨i,⟨lo,hi⟩,rfl⟩
    have plain : vs.toList = fs.map (SpanCheck.eval · x) := by
      apply restored restoredFields (by simpa using stmt.1) _ read
      intro pair member
      apply (stmt.2.1 _ _).2.2
      rwa [← Array.mem_toList_iff,Array.toList_zip]
    have same : SpanRows.values fs.toArray x = vs := by
      apply Array.toList_inj.mp
      simpa [SpanRows.values] using plain.symm
    exact ⟨x,retained found (by rw [same]; exact stmt),same⟩
  · rintro ⟨x,known,rfl⟩
    exact AffineEndpoints.validate_ok normalized pass x known

private theorem compare {ps : List Poly} {rev x y}
    (order : direction ps = some rev)
    (lt : if rev then y < x else x < y) :
    ps.map (SpanCheck.eval · x) < ps.map (SpanCheck.eval · y) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨flat,order⟩ := direction_cons order
    rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
    split at order
    · next zero =>
      exact .inr ⟨by simp [SpanCheck.eval,QuadraticBounds.term,zero,flat],ih order⟩
    next nonzero =>
      cases order
      left
      simp only [SpanCheck.eval,QuadraticBounds.term,flat,Int.zero_mul,Int.zero_add]
      by_cases neg : p.x < 0
      · simp [neg] at lt
        exact Int.add_lt_add_left (Int.mul_lt_mul_of_neg_left lt neg) _
      · simp [neg] at lt
        exact Int.add_lt_add_left (Int.mul_lt_mul_of_pos_left lt (by omega)) _

def Line.roots (p : Line) :=
  let xs := RankedRuns.values p.runs
  if p.reverse then xs.reverse else xs

def key (a : Alternative) (p : Line) := RunEnvelope.key a.source p.fields

-- Specification only. The executable reader visits one root by rank.
def keys (a : Alternative) (p : Line) := p.roots.map (key a p)

theorem length (a p) : (keys a p).length = size p.runs := by
  simp [keys,Line.roots]
  split <;> simp [RankedRuns.length]

theorem Ranked.ordered {a p} (ok : Ranked a p) :
    (keys a p).Pairwise (· < ·) := by
  obtain ⟨normal,oriented⟩ := ok
  have monotone : p.roots.Pairwise (fun x y => if p.reverse then y < x else x < y) := by
    cases rev : p.reverse
    · simpa [Line.roots,rev] using normal.sorted
    · simpa [Line.roots,rev,List.pairwise_reverse] using normal.sorted
  apply List.pairwise_map.mpr
  apply monotone.imp
  intro x y lt
  simp only [key,RunEnvelope.key,RunEnvelope.full,SpanRows.values,Array.toList_map,
    AffineCover.Dense.Alternative.source,SpanRows.project]
  exact compare oriented lt

theorem ordered {a p} (ok : compile a = some p) :
    (keys a p).Pairwise (· < ·) := (compiled ok).toRanked.ordered

theorem images (a p k) :
    k ∈ keys a p ↔ ∃ vs, p.image vs ∧ AnswerSupport.select a.mask vs.toList = k := by
  rw [keys,List.mem_map]
  have root (x) : x ∈ p.roots ↔ x ∈ RankedRuns.values p.runs := by
    unfold Line.roots
    split <;> simp
  constructor
  · rintro ⟨x,mem,rfl⟩
    exact ⟨_,⟨x,(root x).mp mem,rfl⟩,rfl⟩
  · rintro ⟨vs,stmt,rfl⟩
    obtain ⟨x,mem,rfl⟩ := stmt
    exact ⟨_,(root x).mpr mem,rfl⟩

theorem support {a p} (ok : compile a = some p) (k) :
    k ∈ keys a p ↔ ∃ vs, Statement a.query vs ∧ AnswerSupport.select a.mask vs.toList = k := by
  simp only [images,(compiled ok).rows]

def root (p : Line) (i : Nat) :=
  let total := size p.runs
  if i < total then RankedRuns.select p.runs (if p.reverse then total-1-i else i)
  else none

theorem root_eq (p : Line) (i : Nat) : root p i = p.roots[i]? := by
  unfold root Line.roots
  simp only [← RankedRuns.length,RankedRuns.select_eq]
  split
  · next inside =>
    split <;> simp [*]
  · next outside =>
    split <;> exact (List.getElem?_eq_none (by simpa using Nat.le_of_not_gt outside)).symm

theorem canonical {a p} (ok : compile a = some p)
    {table : List Key} (sorted : table.Pairwise (· < ·))
    (exact : ∀ k, k ∈ table ↔ ∃ vs, Statement a.query vs ∧ AnswerSupport.select a.mask vs.toList = k) :
    table.length = size p.runs ∧ ∀ i, (root p i).map (key a p) = table[i]? := by
  have eq := Rectangle.same_sorted sorted (ordered ok) (fun k => (exact k).trans (support ok k).symm)
  subst table
  exact ⟨length a p,fun i => by rw [root_eq,keys,List.getElem?_map]⟩

theorem census {a p projection} (ok : compile a = some p)
    (enumerated : AnswerSupport.visible a.query a.mask = some projection) :
    keys a p = Rectangle.census projection := by
  apply Rectangle.same_sorted (ordered ok) (Rectangle.census_order enumerated)
  intro k
  rw [support ok]
  simp only [Rectangle.census,List.mem_mergeSort,(AnswerSupport.visible_exact enumerated).2,true_and]
  constructor
  · rintro ⟨vs,stmt,rfl⟩
    exact ⟨vs.toList,by simpa using stmt,rfl⟩
  · rintro ⟨xs,stmt,rfl⟩
    exact ⟨xs.toArray,stmt,by simp⟩

-- Match the endpoint checks of the single-class experiment. The
-- minimum and all legal sign changes already occur in profiles.
def probes (p : Line) :=
  let roots := RunEnvelope.profiles p.runs p.fields
  let last := RankedRuns.select p.runs (size p.runs-1)
  (Std.HashSet.ofList (roots ++ last.toList)).toList

private theorem includes {p x} (test : x ∈ RunEnvelope.profiles p.runs p.fields) :
    x ∈ probes p := by
  simp [probes,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,test]

theorem test_legal {a p x} (ok : compile a = some p) (test : x ∈ probes p) :
    x ∈ RankedRuns.values p.runs := by
  simp [probes,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,RankedRuns.select_eq] at test
  rcases test with profile | last
  · exact RunEnvelope.profiles_legal (compiled ok).normal profile
  · exact List.mem_of_getElem? last

def read (c : SignEnvelope.Checker) (limit : Nat) (a : Alternative) (p : Line) (x : Int) :=
  SignEnvelope.run c limit a.source (key a p x) (RunEnvelope.full p.fields x)

-- Failure before admission leaves the caller free to traverse.
-- The rank chooser is invoked only on an admitted line.
def prepare (c : SignEnvelope.Checker) (limit cap : Nat) (a : Alternative) : Option Line := do
  guard (c.extraInputs = 0 ∧ c.eligible a.source)
  let p ← compile a
  guard (0 < size p.runs ∧ size p.runs ≤ cap)
  guard ((probes p).all fun x => (read c limit a p x).isSome)
  return p

theorem prepared {c limit cap a p} (ok : prepare c limit cap a = some p) :
    c.extraInputs = 0 ∧ c.eligible a.source = true ∧ compile a = some p ∧
    0 < size p.runs ∧ size p.runs ≤ cap ∧
    ∀ x ∈ probes p, (read c limit a p x).isSome = true := by
  simp [prepare,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  simp only [Option.isSome_iff_ne_none]
  grind

def first (c : SignEnvelope.Checker) (limit : Nat) (a : Alternative) (p : Line)
    (draw : Nat → Nat) := do
  let x ← root p (draw (size p.runs))
  read c limit a p x

private theorem verified {c limit cap a p}
    (ok : prepare c limit cap a = some p)
    (all : ∀ x ∈ RankedRuns.values p.runs, (read c limit a p x).isSome = true)
    (draw : Nat → Nat) (bounded : ∀ count, 0 < count → draw count < count) :
    first c limit a p draw = (keys a p)[draw (keys a p).length]? := by
  obtain ⟨_,_,_,pos,_⟩ := prepared ok
  have legal := bounded _ pos
  have index : draw (size p.runs) < p.roots.length := by
    simpa [keys] using (length a p ▸ legal : draw (size p.runs) < (keys a p).length)
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp
    (show (p.roots[draw (size p.runs)]?).isSome = true by simp [index])
  have inside : x ∈ RankedRuns.values p.runs := by
    have mem := List.mem_of_getElem? hit
    unfold Line.roots at mem
    split at mem
    · exact List.mem_reverse.mp mem
    · exact mem
  have good := all _ inside
  rw [first,length,keys,List.getElem?_map,root_eq,hit]
  simp [read,SignEnvelope.run,guard,Option.isSome_iff_exists,Option.bind_eq_some_iff] at good ⊢
  grind

-- Agreement within a sign profile suffices. The order of LF costs
-- between different profiles is immaterial.
theorem first_rank {c limit cap a p} (ok : prepare c limit cap a = some p)
    (stable : ∀ x ∈ RankedRuns.values p.runs, ∀ y ∈ RankedRuns.values p.runs,
      (∀ f ∈ p.fields, 0 ≤ SpanCheck.eval f x ↔ 0 ≤ SpanCheck.eval f y) →
        (read c limit a p x).isSome = (read c limit a p y).isSome)
    (draw : Nat → Nat) (bounded : ∀ count, 0 < count → draw count < count) :
    first c limit a p draw = (keys a p)[draw (keys a p).length]? := by
  obtain ⟨_,_,built,_,_,tests⟩ := prepared ok
  have exact := compiled built
  apply verified ok _ draw bounded
  apply (RunEnvelope.profile_test exact.normal exact.linear _ stable).mp
  exact List.all_eq_true.mpr fun _ test => tests _ (includes test)

theorem reader_rank {r : ReplayTrace.Reader} {cap a p}
    (ok : prepare r.checker r.limit cap a = some p)
    (law : ReplayTrace.Corresponds r)
    (draw : Nat → Nat) (bounded : ∀ count, 0 < count → draw count < count) :
    first r.checker r.limit a p draw = (keys a p)[draw (keys a p).length]? := by
  obtain ⟨plain,eligible,built,_,_,tests⟩ := prepared ok
  have exact := compiled built
  apply verified ok _ draw bounded
  have source : ∀ x ∈ RankedRuns.values p.runs,
      a.source.holds (key a p x) (RunEnvelope.full p.fields x) := by
    intro x mem
    refine ⟨?_,rfl,rfl⟩
    rw [RunEnvelope.full,Array.toArray_toList]
    exact (exact.rows _).mpr ⟨x,mem,rfl⟩
  apply (RunEnvelope.replay exact.normal exact.linear law plain eligible source).mp
  exact List.all_eq_true.mpr fun _ test => tests _ (includes test)

-- Swapping the exposure mask reverses the rank direction. The shared
-- class includes a private field, a repeated field and a leading pin.
-- A nonintegral exclusion must not remove either neighboring root.
#guard Id.run do
  let some q := SignedText.parse (
    "p : nat -> int -> int -> int -> type = t x y z => lt -6 x & lt x 6 & " ++
    "not (ne (int_add x y) 0) & ne y 2 & ne x 0 & ne 3 (int_add x x). %query p 7 _ Y Y.")
    | return false
  let a := AffineCover.Dense.Alternative.mk q [true,false,true,true]
  let b := AffineCover.Dense.Alternative.mk q [true,true,false,false]
  let c : SignEnvelope.Checker := ⟨0,fun _ => true,fun src vs =>
    some (AnswerSupport.select src.mask vs,1 + SignEnvelope.charges [0,2,3,3] vs)⟩
  let some left := prepare c 10 9 a | return false
  let some right := prepare c 10 9 b | return false
  unless left.reverse != right.reverse && (prepare c 10 8 a).isNone &&
      (prepare {c with extraInputs := 1} 10 9 a).isNone do return false
  for (source,p) in [(a,left),(b,right)] do
    let some table := AnswerSupport.visible source.query source.mask | return false
    let sorted := Rectangle.census table
    unless sorted.length == 9 && (root p 9).isNone do return false
    for i in [:9] do
      unless first c 10 source p (fun _ => i) == sorted[i]? do return false
  return true

#print axioms direction_affine
#print axioms Ranked.ordered
#print axioms images
#print axioms compiled
#print axioms ordered
#print axioms support
#print axioms root_eq
#print axioms canonical
#print axioms census
#print axioms test_legal
#print axioms prepared
#print axioms first_rank
#print axioms reader_rank
end No.AffineLine
