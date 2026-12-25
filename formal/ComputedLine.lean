import AffineInverse
import AnswerDisplay
import SignedOpening
import RunProfiles

/- A visible affine pivot fixes the full source assignment, including
   the hidden operands of computed arguments. Only those operands pay
   decimal input ticks. Every setup and proof field may pay sign ticks. -/
namespace No.ComputedLine
open SignedText
open AffineLine (Line compile key)
open SpanRows (Row values)
open SpanCheck (eval)
open AnswerShuffle (Key)

def plan (d : Application) : AffineCover.Dense.Alternative :=
  ⟨AnswerSupport.analysis d,AnswerSupport.display d⟩

theorem recover_iff {source all d p row k}
    (parsed : Application.parse source all = some d)
    (built : compile (plan d) = some p) :
    AffineLine.recover (plan d) p k = some row ↔
      d.Realizes row.toArray ∧ (d.shown row.toArray).toList = k := by
  rw [AffineLine.recover_iff built]
  simp only [plan,AnswerSupport.display_eq,AnswerSupport.analysis_iff,
    Application.realizes_iff parsed]

theorem support {source all d p} (parsed : Application.parse source all = some d)
    (built : compile (plan d) = some p) (k : Key) :
    k ∈ AffineLine.keys (plan d) p ↔
      ∃ vs, d.Realizes vs ∧ (d.shown vs).toList = k := by
  rw [AffineLine.support built]
  simp only [plan,AnswerSupport.display_eq,AnswerSupport.analysis_iff,
    Application.realizes_iff parsed,Array.toArray_toList]

theorem rendered {source all d p a b}
    (parsed : Application.parse source all = some d)
    (built : compile (plan d) = some p) (left : d.Realizes a) (right : d.Realizes b) :
    AnswerSupport.render d.query (d.shown a).toList =
      AnswerSupport.render d.query (d.shown b).toList ↔ a = b := by
  rw [AnswerKey.render_eq]
  refine ⟨fun same => ?_,by rintro rfl; rfl⟩
  have inverse (vs : Array Int) (h : d.Realizes vs) :
      AffineLine.recover (plan d) p (d.shown vs).toList = some vs.toList :=
    (recover_iff parsed built).mpr (by simpa)
  have hit := inverse a left
  rw [same,inverse b right] at hit
  exact Array.toList_inj.mp (Option.some.inj hit.symm)

-- Without the checked pivot, equality of the display alone need not
-- imply equality of the hidden inputs of two compact records.
theorem compact {width source d p text next body more a b}
    (src : problem width source = some d) (built : compile (plan d.call) = some p)
    (first : SignedOpening.Association d text body a)
    (second : SignedOpening.Association d next more b) :
    Boundary.compactFields text = Boundary.compactFields next ↔
    AnswerSupport.render d.query (d.call.shown a).toList =
      AnswerSupport.render d.query (d.call.shown b).toList := by
  have realized {t bs vs} (ok : SignedOpening.Association d t bs vs) : d.call.Realizes vs := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := ok
    exact done
  rw [SignedOpening.coordinates first second,d.source,
    rendered (problem_ok src).1 built (realized first) (realized second)]
  constructor
  · rintro ⟨shown,hidden⟩
    rw [← d.call.rejoin a,← d.call.rejoin b,shown,hidden]
  · rintro rfl
    exact ⟨rfl,rfl⟩

def digits (d : Application) (vs : Array Int) :=
  (d.hidden vs).toList.map fun z => (toString z.natAbs).length

-- Extra views are indexed by the reader, e.g. the private fields of
-- a proof term. They do not change the order of the original inputs.
def profile (d : Application) (p : Line) (extra : Row) (x : Int) :=
  ((values (p.fields ++ extra) x).map fun z => decide (0 ≤ z), digits d (values p.fields x))

private theorem digits_eq (d : Application) (fs : Row) (x : Int) :
    digits d (values fs x) =
      (fs.toList.drop d.arity).map fun f => (toString (eval f x).natAbs).length := by
  simp [digits,Application.hidden,values,List.extract,
    ← List.map_drop,Function.comp_def]
  apply List.take_of_length_le
  simp

-- A transition of the combined observation is exactly a transition
-- of one field. Thus the per-slot searches may share their probes.
theorem profile_iff {d p extra x y} :
    profile d p extra x = profile d p extra y ↔
    (∀ f ∈ p.fields ++ extra, 0 ≤ eval f x ↔ 0 ≤ eval f y) ∧
    (∀ f ∈ p.fields.toList.drop d.arity, (toString (eval f x).natAbs).length =
      (toString (eval f y).natAbs).length) := by
  simp only [profile,Prod.mk.injEq,digits_eq]
  simp only [values,Array.map_map,Function.comp_apply,
    Array.map_inj_left,decide_eq_decide,List.map_inj_left]

theorem convex {p : Line} (d : Application) {extra : Row}
    (line : ∀ f ∈ p.fields, f.y = 0) (more : ∀ f ∈ extra, f.y = 0) :
    RunProfiles.Convex (profile d p extra) := by
  intro a x b left right same
  rw [profile_iff] at same ⊢
  have linear : ∀ f ∈ p.fields ++ extra, f.y = 0 := by
    intro f mem
    exact (Array.mem_append.mp mem).elim (line f) (more f)
  constructor
  · intro f mem
    have := AffineEndpoints.between (linear f mem) left right
    have sign := same.1 f mem
    omega
  intro f mem
  have direct := Array.mem_toList_iff.mp (List.mem_of_mem_drop mem)
  have sign := same.1 f (Array.mem_append.mpr (.inl direct))
  obtain ⟨lo,hi⟩ := AffineEndpoints.between (line f direct) left right
  have width := same.2 f mem
  rcases Int.le_total (eval f a) (eval f b) with up | down
  · exact (DecimalText.between (a:=eval f a) (b:=eval f b) (x:=eval f x)
      (by omega) (by omega) (by omega) width).2
  · exact width.trans (DecimalText.between (a:=eval f b) (b:=eval f a) (x:=eval f x)
      (by omega) (by omega) (by omega) width.symm).2

theorem preserves {d p extra x y} (same : profile d p extra x = profile d p extra y) :
    d.native (values p.fields x) = d.native (values p.fields y) ∧
    digits d (values p.fields x) = digits d (values p.fields y) ∧
    ∀ sites code, ReplayTrace.trace sites code (values (p.fields ++ extra) x) =
      ReplayTrace.trace sites code (values (p.fields ++ extra) y) := by
  have signs := (profile_iff.mp same).1
  refine ⟨?_,congrArg Prod.snd same,ReplayTrace.same_signs signs⟩
  funext i
  have sign : 0 ≤ (values p.fields x)[i]?.getD 0 ↔ 0 ≤ (values p.fields y)[i]?.getD 0 := by
    simp only [values,Array.getElem?_map]
    cases h : p.fields[i]? with
    | none => rfl
    | some f => exact signs f (Array.mem_append.mpr (.inl (Array.mem_of_getElem? h)))
  simp only [Application.native,sign]

-- The reader may elaborate a literal differently according to its
-- source sort. The %inputs scan charges only the magnitude digits.
structure Reader where
  sites : ReplayTrace.Sites
  code : (Nat → Bool) → List ReplayTrace.Step

def Reader.cost (r : Reader) (d : Application) (p : Line) (extra : Row) (x : Int) :=
  let vs := values p.fields x
  let code := r.code (d.native vs)
  (ReplayTrace.trace r.sites code (values (p.fields ++ extra) x)).length + (digits d vs).sum

theorem cost_eq {d p extra x y} (same : profile d p extra x = profile d p extra y)
    (r : Reader) : r.cost d p extra x = r.cost d p extra y := by
  obtain ⟨sort,width,trace⟩ := preserves same
  unfold Reader.cost
  dsimp only
  rw [sort,width,trace]

-- This is an external obligation about one source replay. The
-- original sign-only reader continues to require zero extra inputs.
def Corresponds (r : Reader) (c : SignEnvelope.Checker) (limit : Nat)
    (d : Application) (p : Line) (extra : Row) :=
  ∀ x ∈ RankedRuns.values p.runs,
    AffineLine.read c limit (plan d) p x =
      if r.cost d p extra x < limit then some (key (plan d) p x) else none

def checks (c : SignEnvelope.Checker) (limit : Nat) (d : Application) (p : Line) (extra : Row) :=
  (RunProfiles.probes p.runs (profile d p extra)).all
    fun x => (AffineLine.read c limit (plan d) p x).isSome

theorem checks_iff {d p extra c limit r} (built : compile (plan d) = some p)
    (more : ∀ f ∈ extra, f.y = 0) (reader : Corresponds r c limit d p extra) :
    checks c limit d p extra = true ↔ ∀ x ∈ RankedRuns.values p.runs,
      AffineLine.read c limit (plan d) p x = some (key (plan d) p x) := by
  have valid := AffineLine.compiled built
  rw [checks,RunProfiles.test_iff valid.normal (convex d valid.linear more)]
  · apply forall_congr'
    intro x
    apply forall_congr'
    intro ok
    rw [reader x ok]
    split <;> simp
  intro x left y right same
  rw [reader x left,reader y right,cost_eq same]
  split <;> rfl

theorem first_rank {d p extra c limit r} (built : compile (plan d) = some p)
    (more : ∀ f ∈ extra, f.y = 0) (reader : Corresponds r c limit d p extra)
    (passed : checks c limit d p extra = true) (draw : Nat → Nat) :
    AffineLine.first c limit (plan d) p draw =
      (AffineLine.keys (plan d) p)[draw (RankedRuns.size p.runs)]? := by
  rw [AffineLine.first,AffineLine.root_eq,AffineLine.keys,List.getElem?_map]
  cases hit : p.roots[draw (RankedRuns.size p.runs)]? with
  | none => rfl
  | some x =>
    have mem := List.mem_of_getElem? hit
    have legal : x ∈ RankedRuns.values p.runs := by
      unfold Line.roots at mem
      split at mem
      · exact List.mem_reverse.mp mem
      · exact mem
    exact (checks_iff built more reader).mp passed x legal

theorem allPass {d p extra c limit r} (built : compile (plan d) = some p)
    (more : ∀ f ∈ extra, f.y = 0) (reader : Corresponds r c limit d p extra) :
    AffineLine.allPass c limit (plan d) p = checks c limit d p extra := by
  apply Bool.eq_iff_iff.mpr
  rw [checks_iff built more reader]
  simp only [AffineLine.allPass,List.all_eq_true,beq_iff_eq,AffineLine.keys,List.forall_mem_map]
  apply forall_congr'
  intro x
  have legal : x ∈ p.roots ↔ x ∈ RankedRuns.values p.runs := by
    unfold Line.roots
    split <;> simp
  rw [legal]
  apply forall_congr'
  intro mem
  have inverse : AffineLine.recover (plan d) p (key (plan d) p x) =
      some (RunEnvelope.full p.fields x) := by
    apply (AffineLine.recover_iff built).mpr
    refine ⟨?_,rfl⟩
    rw [RunEnvelope.full,Array.toArray_toList]
    exact ((AffineLine.compiled built).rows _).mpr ⟨x,mem,rfl⟩
  rw [AffineLine.replayKey,inverse,Option.bind_some]
  rfl

theorem published {d p extra c limit r ts} (built : compile (plan d) = some p)
    (more : ∀ f ∈ extra, f.y = 0) (reader : Corresponds r c limit d p extra)
    (choice : ts ∈ AnswerShuffle.transcripts (RankedRuns.size p.runs)) :
    AffineLine.publish c limit (plan d) p ts =
      if checks c limit d p extra then AnswerShuffle.sample (AffineLine.projection (plan d) p) ts
      else none := by
  rw [AffineLine.published built choice,allPass built more reader]

-- The hidden sum X + Y = 201 crosses a six-digit region while both
-- inputs stay positive. The earlier sign-only test misses exhaustion.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> type = a b => " ++
    "lt -99 a & lt a 253 & not (ne (int_add a b) 203). " ++
    "%query p (int_add X 1) (int_add Y 1).") | return false
  let some p := compile (plan d) | return false
  let c : SignEnvelope.Checker := ⟨2,fun _ => true,fun src row =>
    some (AnswerSupport.select src.mask row,(digits d row.toArray).sum)⟩
  return AffineLine.recover (plan d) p [101,102] == some [101,102,100,101] &&
    (AffineLine.probes p).all (fun x => (AffineLine.read c 6 (plan d) p x).isSome) &&
    !(checks c 6 d p #[]) && checks c 7 d p #[]

#print axioms recover_iff
#print axioms support
#print axioms rendered
#print axioms compact
#print axioms profile_iff
#print axioms convex
#print axioms preserves
#print axioms cost_eq
#print axioms checks_iff
#print axioms first_rank
#print axioms allPass
#print axioms published
end No.ComputedLine
