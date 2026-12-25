import ReplayBudget
import QuadraticReplay

/- One run search per independent root. Vary that root against a
   common seed, keep the most expensive probe, then assemble all
   chosen slots. A tie leaves the earlier witness in place. -/
namespace No.ReplayBudget
open SignedText
open AnswerPhases (Shape Program)
open AnswerSupport.Components

-- Keep the affine search for a linear row. Otherwise each field
-- contributes a possible interior turn before its profile transitions.
def points (d : Application) (l : AffineLine.Line) :=
  if l.fields.all (fun f => f.y == 0) then
    RunProfiles.probes l.runs (ComputedLine.profile d l #[])
  else QuadraticProfiles.probes l.runs (QuadraticProfiles.cells d l #[])

theorem legal {d l x} (hit : x ∈ points d l) : x ∈ RankedRuns.values l.runs := by
  unfold points at hit
  split at hit
  · exact RunProfiles.legal hit
  · exact QuadraticProfiles.legal hit

private theorem representative {l : AffineLine.Line} (d : Application)
    (normal : RankedRuns.Normal l.runs) {x} (inside : x ∈ RankedRuns.values l.runs) :
    ∃ y ∈ points d l, ComputedLine.profile d l #[] x = ComputedLine.profile d l #[] y := by
  unfold points
  split
  · next linear =>
    have affine : ∀ f ∈ l.fields, f.y = 0 := by
      simpa only [Array.all_eq_true_iff_forall_mem,beq_iff_eq] using linear
    exact RunProfiles.representative normal (ComputedLine.convex d affine (by simp)) inside
  · obtain ⟨y,hit,_,shape⟩ := QuadraticProfiles.coverage normal inside d #[]
    exact ⟨y,hit,shape⟩

def probes (d : Application) (l : AffineLine.Line) :=
  (points d l).map (SpanRows.values l.fields)

-- Each line is written in full source coordinates. The arithmetic
-- planner must cover the possible replacements by its legal runs.
-- For sufficiency we need a witness check only at actual probes.
structure Covers (d : Application) (p : Partition) (seed : Array Int)
    (k : Nat) (l : AffineLine.Line) : Prop where
  normal : RankedRuns.Normal l.runs
  covered : ∀ vs, d.Realizes vs → ∃ x ∈ RankedRuns.values l.runs,
    single d.query p seed k vs = SpanRows.values l.fields x
  checked : ∀ vs ∈ probes d l,
    d.Realizes vs ∧ single d.query p seed k vs = vs

private def choose (score : Array Int → Nat) (seed : Array Int) (xs : List (Array Int)) :=
  xs.foldl (fun a b => if score a < score b then b else a) seed

private theorem chosen (score seed xs) :
    choose score seed xs ∈ seed::xs ∧
    ∀ x ∈ seed::xs, score x ≤ score (choose score seed xs) := by
  induction xs generalizing seed with
  | nil => simp [choose]
  | cons v xs ih =>
    let y := if score seed < score v then v else seed
    have pick : y ∈ [seed,v] ∧ score seed ≤ score y ∧ score v ≤ score y := by
      unfold y
      split <;> simp <;> omega
    change choose score y xs ∈ _ ∧ ∀ x ∈ _, score x ≤ score (choose score y xs)
    obtain ⟨mem,bound⟩ := ih y
    have high := bound y List.mem_cons_self
    simp only [List.mem_cons] at mem bound ⊢
    constructor
    · rcases mem with eq | inTail
      · rw [eq]
        have either : y = seed ∨ y = v := by simpa using pick.1
        exact either.imp_right Or.inl
      exact .inr (.inr inTail)
    · rintro x (rfl | rfl | rest)
      · exact Nat.le_trans pick.2.1 high
      · exact Nat.le_trans pick.2.2 high
      · exact bound x (.inr rest)

variable {d : Application} {p : Partition} {seed : Array Int} {k : Nat}
  {l : AffineLine.Line} {ls : Nat → AffineLine.Line}

def winner (d s b seed) (ls : Nat → AffineLine.Line) (k : Nat) :=
  choose (cost d s b) seed (probes d (ls k))

-- If the best local charge ties the seed, the corresponding digit
-- stays at the reference value, even when many probes attain it.
theorem tie (d s b seed ls k) :
    winner d s b seed ls k = seed ↔
      cost d s b (winner d s b seed ls k) = cost d s b seed := by
  refine ⟨congrArg _,fun eq => ?_⟩
  have small (v) (h : v ∈ probes d (ls k)) : cost d s b v ≤ cost d s b seed := by
    rw [← eq]
    exact (chosen (cost d s b) seed (probes d (ls k))).2 v (List.mem_cons_of_mem _ h)
  clear eq
  unfold winner choose
  generalize probes d (ls k) = rows at small ⊢
  induction rows with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp small
    rw [List.foldl_cons,if_neg (Nat.not_lt.mpr first)]
    exact ih tail

theorem Covers.best (base : d.Realizes seed) (axis : Covers d p seed k l) (s b) :
    let row := choose (cost d s b) seed (probes d l)
    d.Realizes row ∧ single d.query p seed k row = row ∧
      ∀ vs, d.Realizes vs → cost d s b (single d.query p seed k vs) ≤ cost d s b row := by
  obtain ⟨hit,bounds⟩ := chosen (cost d s b) seed (probes d l)
  have fixed : ∀ vs ∈ seed :: probes d l, d.Realizes vs ∧ single d.query p seed k vs = vs :=
    List.forall_mem_cons.mpr ⟨⟨base,single_self p base.1 k⟩,axis.checked⟩
  refine ⟨(fixed _ hit).1,(fixed _ hit).2,?_⟩
  intro vs valid
  obtain ⟨x,inside,view⟩ := axis.covered vs valid
  obtain ⟨y,probe,eq⟩ := representative d axis.normal inside
  rw [view,cost,ComputedReplay.same_trace eq s b]
  exact bounds _ (List.mem_cons_of_mem _ (List.mem_map_of_mem probe))

def peak (d : Application) (s : Shape) (b : Program) (p : Partition)
    (seed : Array Int) (ls : Nat → AffineLine.Line) :=
  let base := cost d s b seed
  base + ((keys d.query p).map fun k => cost d s b (winner d s b seed ls k) - base).sum

theorem joint {source all} (parsed : Application.parse source all = some d)
    (isolated : Independent d.query p) (base : d.Realizes seed)
    (cover : ∀ k ∈ keys d.query p, Covers d p seed k (ls k)) (s b) :
    let row := assemble d.query p (winner d s b seed ls)
    d.Realizes row ∧ cost d s b row = peak d s b p seed ls ∧
      ∀ vs, d.Realizes vs → cost d s b vs ≤ cost d s b row := by
  have best := fun k h => (cover k h).best base s b
  have same (k) (h : k ∈ keys d.query p) :
      single d.query p seed k (winner d s b seed ls k) = winner d s b seed ls k := (best k h).2.1
  obtain ⟨ok,eq,le⟩ := maximum (s:=s) (b:=b) (peaks:=winner d s b seed ls)
    parsed isolated base (fun k h => restrict ((Application.realizes_iff parsed).mpr (best k h).1))
    (fun k h vs valid => by rw [same k h]; exact (best k h).2.2 vs valid)
  refine ⟨ok,eq.trans ?_,le⟩
  unfold peak
  congr 2
  exact List.map_congr_left fun k h => by rw [same k h]

theorem admitted {source all s b} (parsed : Application.parse source all = some d)
    (built : AnswerPhases.compile d s = some b)
    (isolated : Independent d.query p) (base : d.Realizes seed)
    (cover : ∀ k ∈ keys d.query p, Covers d p seed k (ls k)) (limit) :
    peak d s b p seed ls < limit ↔
      ∀ vs, d.Realizes vs → (ComputedReplay.replay d s limit vs).result.isSome = true := by
  have success (vs) (ok : d.Realizes vs) :
      (ComputedReplay.replay d s limit vs).result.isSome = true ↔ cost d s b vs < limit := by
    rw [ComputedReplay.scheduled parsed built ok,ReplayTrace.meter,cost]
    split <;> simp [ReplayTrace.Report.result, *]
  obtain ⟨valid,eq,high⟩ := joint parsed isolated base cover s b
  rw [← eq]
  exact ⟨fun h vs ok => (success vs ok).mpr (Nat.lt_of_le_of_lt (high vs ok) h),
    fun yes => (success _ valid).mp (yes _ valid)⟩

open AffineView (Forest Assignment)

-- Keep declaration order for both public and hidden coordinates.
-- Literals are constant. Every alias uses the view of its origin.
def row (q : Query) (f : Forest) (r : Assignment) :=
  (Rectangle.display q.args.toList (f.lift r)).toArray

def fields (q : Query) (f : Forest) (r : Assignment) (k : Nat) :=
  q.args.map fun a =>
    match a.value with
    | some z => SpanRows.constant z
    | none =>
      if f.root a.origin = k then SpanRows.view (f.view a.origin)
      else SpanRows.constant (f.lift r a.origin)

theorem root_row {q : Query} {f : Forest}
    (owner : ∀ i a, q.args[i]? = some a → a.value = none → p.owner i = f.root a.origin)
    (r u : Assignment) (k : Nat) :
    single q p (row q f r) k (row q f u) = SpanRows.values (fields q f r k) (u k) := by
  apply Array.ext (by simp [single,assemble,SpanRows.values,fields])
  intro i h _
  have bound : i < q.args.size := by simpa [single,assemble] using h
  have value (a : Assignment) :
      (row q f a)[i]?.getD 0 = q.args[i].value.getD (f.lift a q.args[i].origin) := by
    simp [row,Rectangle.display,bound]
  simp only [single,assemble,Array.getElem_map,Array.getElem_range,SpanRows.values,fields]
  cases pin : q.args[i].value with
  | some z =>
    split <;> simp [value,pin,SpanRows.eval_constant]
  | none =>
    have same := owner i _ (Array.getElem?_eq_getElem bound) pin
    rw [same]
    by_cases active : f.root q.args[i].origin = k
    · simp [active,value,pin,SpanRows.eval_view,AffineView.Forest.lift]
    · simp [active,value,pin,SpanRows.eval_constant]

private theorem stays {q : Query} {f : Forest}
    (owner : ∀ i a, q.args[i]? = some a → a.value = none → p.owner i = f.root a.origin)
    (r : Assignment) (k : Nat) (z : Int) :
    let vs := SpanRows.values (fields q f r k) z
    single q p (row q f r) k vs = vs := by
  have change := root_row owner r (fun _ => z) k
  dsimp only
  rw [← change]
  apply Array.ext (by simp [single,assemble])
  intro i h _
  have bound : i < q.args.size := by simpa [single,assemble] using h
  simp only [single,assemble,Array.getElem_map,Array.getElem_range]
  split
  · next yes =>
    simp [bound,yes]
  · rfl

theorem accepted {vs : Array Int} {s limit}
    (size : d.args.size = vs.size)
    (ok : (ComputedReplay.replay d s limit vs).result.isSome = true) : d.Realizes vs := by
  have width : d.args.size-d.arity = (d.hidden vs).size := by
    simp [Application.hidden,size]
  rw [ComputedReplay.replay,width,InputCharge.scan_eq] at ok
  apply (ComputedReplay.accepts_iff ..).mp
  by_cases pass : ComputedReplay.accepts d vs = true
  · exact pass
  cases h : AnswerPhases.compile d s <;> simp [ComputedReplay.trial,h,d.rejoin,pass,ReplayTrace.Report.result] at ok

-- To instantiate Covers, the optimizer only has to supply the
-- necessary root enclosure. Filling other slots from the seed and
-- checking the actual local probes supply the remaining premises.
theorem from_roots {f : Forest} {s limit}
    (owner : ∀ i a, d.args[i]? = some a → a.value = none → p.owner i = f.root a.origin)
    (r : Assignment) (line : l.fields = fields d.query f r k)
    (normal : RankedRuns.Normal l.runs)
    (cover : ∀ vs, d.Realizes vs →
      ∃ u, row d.query f u = vs ∧ u k ∈ RankedRuns.values l.runs)
    (checked : ∀ vs ∈ probes d l, (ComputedReplay.replay d s limit vs).result.isSome = true) :
    Covers d p (row d.query f r) k l := by
  refine ⟨normal,?_,?_⟩
  · intro vs legal
    obtain ⟨u,rfl,mem⟩ := cover vs legal
    exact ⟨u k,mem,by rw [line,root_row (q:=d.query) owner]⟩
  · intro vs mem
    obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
    rw [line] at eq
    subst vs
    exact ⟨accepted (by simp [SpanRows.values,fields,Application.query]) (checked _ mem),
      stays (q:=d.query) owner r k x⟩

-- Two independent computations occupy interleaved public and
-- private positions. Try baselines with zero, one and two components
-- already at their maximum, then compare the joined replay to all rows.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> type = a b => " ++
    "lt -3 a & lt a 12 & lt -4 b & lt b 13. %query p (int_add X 1) (int_add Y 1).")
    | return false
  let s : Shape := ⟨[],[],[],[],fun _ _ _ => []⟩
  let some b := AnswerPhases.compile d s | return false
  let p := partition d.query
  let f : Forest := ⟨p.owner,fun i => ⟨false,if i < d.arity then 1 else 0⟩,fun _ => True⟩
  let assign := fun x y k => if k = p.owner 0 then x else y
  let xs := [RankedRuns.Span.mk (-3) 10]
  let ys := [RankedRuns.Span.mk (-4) 11]
  let ranges := assign xs ys
  unless (keys d.query p).length == 2 do return false
  for (a,c) in ([(-3,-4),(10,-4),(10,11)] : List (Int × Int)) do
    let roots := fun k => if k = p.owner 0 then a else c
    let seed := row d.query f roots
    let lines k := AffineLine.Line.mk (ranges k) (fields d.query f roots k) false
    let high := peak d s b p seed lines
    let out := assemble d.query p (winner d s b seed lines)
    unless ComputedReplay.accepts d out && cost d s b out == high &&
        (ComputedReplay.replay d s high out).result.isNone &&
        (ComputedReplay.replay d s (high+1) out).result.isSome do return false
    for x in RankedRuns.values xs do
      for y in RankedRuns.values ys do
        if high < cost d s b #[x+1,y+1,x,y] then return false
  return true

#print axioms tie
#print axioms joint
#print axioms admitted
#print axioms root_row
#print axioms from_roots
end No.ReplayBudget
