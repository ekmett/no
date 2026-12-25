import QuadraticReplay

/- A leading affine pivot serves the entire nonlinear row. An
   arithmetic certificate proves validity on its supplied runs.
   Completeness of those runs is an independent statement. -/
namespace No.QuadraticRanks
open SignedText
open AffineLine (Line Ranked keys index recover projection)
open ComputedLine (plan)
open QuadraticProfiles (validates probes cells)
open AnswerShuffle (Key)

private instance (rs) : Decidable (RankedRuns.Normal rs) := by
  unfold RankedRuns.Normal
  infer_instance

def certify (d : Application) (runs : List RankedRuns.Span) (fs : SpanRows.Row) :
    Option Line := do
  guard (d.args.size = fs.size ∧ RankedRuns.Normal runs)
  let rev ← AffineLine.direction (AnswerSupport.select (plan d).mask fs.toList)
  let p := AffineLine.Line.mk runs fs rev
  guard (validates d p)
  return p

structure Checked (d : Application) (p : Line) : Prop where
  ranked : Ranked (plan d) p
  spans : validates d p = true

theorem certified {d runs fs p} (ok : certify d runs fs = some p) :
    p.runs = runs ∧ p.fields = fs ∧ Checked d p := by
  simp only [certify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,guard] at ok
  obtain ⟨_,valid,rev,way,_,pass,rfl⟩ := ok
  refine ⟨rfl,rfl,⟨?_,way⟩,?_⟩
  · split at valid
    · next h => exact h.2
    · contradiction
  · split at pass <;> first | assumption | contradiction

-- Membership uses the same inverse as the selected answer. Neither
-- operation traverses the other keys or materializes a dense table.
def listed (d : Application) (p : Line) (vs : Array Int) :=
  recover (plan d) p (d.shown vs).toList == some vs.toList

variable {src : String} {all : Bool} {d : Application} {p : Line}

theorem listed_iff (ok : Checked d p) (vs : Array Int) : listed d p vs = true ↔ p.image vs := by
  rw [listed,beq_iff_eq,ok.ranked.recover_iff]
  simp [plan,AnswerSupport.display_eq]

theorem source (parsed : Application.parse src all = some d) (ok : Checked d p)
    {vs} (member : p.image vs) : d.Realizes vs := by
  obtain ⟨_,mem,rfl⟩ := member
  exact QuadraticProfiles.certified parsed ok.spans mem

theorem valid (parsed : Application.parse src all = some d) (ok : Checked d p) :
    AnswerSupport.Valid d.query (AnswerSupport.display d) (listed d p) (projection (plan d) p) := by
  apply ok.ranked.valid
  intro vs
  rw [listed_iff ok,Application.realizes_iff parsed]
  exact ⟨And.right,fun h => ⟨source parsed ok h,h⟩⟩

theorem full (parsed : Application.parse src all = some d) (ok : Checked d p)
    (covers : ∀ vs, d.Realizes vs → p.image vs) :
    AnswerSupport.Valid d.query (AnswerSupport.display d) (fun _ => true) (projection (plan d) p) := by
  apply ok.ranked.valid
  intro vs
  simp only [Application.realizes_iff parsed,and_true]
  exact ⟨covers vs,source parsed ok⟩

-- The source-derived polynomial family already accounts for every
-- satisfying row. No additional coverage assumption is needed to use
-- its direct inverse as a complete projection.
theorem generated {fs runs} (parsed : Application.parse src all = some d)
    (built : PolynomialSupport.compile d.query = some (fs,runs))
    (issued : certify d runs fs = some p) :
    AnswerSupport.Valid d.query (AnswerSupport.display d) (fun _ => true) (projection (plan d) p) := by
  obtain ⟨spans,fields,ok⟩ := certified issued
  apply full parsed ok
  intro vs legal
  rw [AffineLine.Line.image,spans,fields]
  exact ((PolynomialSupport.compile_ok built).2.2.2 vs).mp ((Application.realizes_iff parsed).mpr legal)

theorem indexed (ok : Checked d p) (k : Key) (i : Nat) :
    index (plan d) p k = some i ↔ (keys (plan d) p)[i]? = some k := by
  rw [AffineLine.index_iff ok.ranked,AffineLine.root_eq,keys,List.getElem?_map]

theorem recovered (parsed : Application.parse src all = some d)
    (ok : Checked d p) (k row : Key) :
    recover (plan d) p k = some row ↔
      p.image row.toArray ∧ d.Realizes row.toArray ∧ (d.shown row.toArray).toList = k := by
  rw [ok.ranked.recover_iff]
  change (p.image row.toArray ∧ AnswerSupport.select (AnswerSupport.display d) row = k) ↔ _
  rw [AnswerSupport.display_eq]
  exact ⟨fun ⟨h,key⟩ => ⟨h,source parsed ok h,key⟩,fun ⟨h,_,key⟩ => ⟨h,key⟩⟩

def passes (d p s limit) :=
  (probes p.runs (cells d p #[])).all fun x =>
    (ComputedReplay.replay d s limit (SpanRows.values p.fields x)).result.isSome

theorem allPass {s b} (parsed : Application.parse src all = some d)
    (ok : Checked d p) (built : AnswerPhases.compile d s = some b) (limit : Nat) :
    AffineLine.allPass (ComputedReplay.checker d s limit) limit (plan d) p = passes d p s limit := by
  have legal := fun x mem => source parsed ok (vs:=SpanRows.values p.fields x) ⟨x,mem,rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [ok.ranked.allPass_iff,passes,QuadraticProfiles.replay_iff parsed built ok.ranked.normal legal]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro inside
  have visible : AffineLine.key (plan d) p x = (d.shown (SpanRows.values p.fields x)).toList := by
    simp [AffineLine.key,RunEnvelope.key,RunEnvelope.full,AffineCover.Dense.Alternative.source,
      plan,AnswerSupport.display_eq]
  rw [AffineLine.read,visible,SignEnvelope.run,ComputedReplay.checker,RunEnvelope.full]
  simp only [Array.toArray_toList,ComputedReplay.scheduled parsed built (legal x inside)]
  unfold ReplayTrace.meter
  split <;> simp [ReplayTrace.Report.result,guard, *]

theorem published {s b ts} (parsed : Application.parse src all = some d)
    (ok : Checked d p) (built : AnswerPhases.compile d s = some b)
    (choices : ts ∈ AnswerShuffle.transcripts (RankedRuns.size p.runs)) (limit) :
    AffineLine.publish (ComputedReplay.checker d s limit) limit (plan d) p ts =
      if passes d p s limit then AnswerShuffle.sample (projection (plan d) p) ts else none := by
  rw [AffineLine.published ok.ranked choices,allPass parsed ok built]

theorem printed_count {s b} {seen rest : List Key} (parsed : Application.parse src all = some d)
    (ok : Checked d p) (built : AnswerPhases.compile d s = some b)
    (perm : (seen ++ rest).Perm (keys (plan d) p)) (limit) {ks : List Nat}
    (size : ks.length = RankedRuns.size p.runs) :
    (BitTape.selected ks fun ts =>
      (AffineLine.publish (ComputedReplay.checker d s limit) limit (plan d) p ts).any
        fun issued => (seen.map (AnswerSupport.render d.query)).isPrefixOf
          (issued.map (AnswerSupport.render d.query))).length =
      if passes d p s limit then AnswerOrder.factorial rest.length * BitTape.multiplicity ks
      else 0 := by
  simp only [AnswerKey.prefix_eq]
  rw [BitTape.publication_count ok.ranked perm _ _ size,allPass parsed ok built]

-- A pin precedes a reflected pivot. A quadratic follows it and has
-- its own hidden source input. A leading quadratic blocks inversion
-- through any later coordinate.
#guard Id.run do
  let some d := Application.parse ("p : nat -> int -> int -> type = t x y => " ++
    "lt -3 x & lt x 3 & not (ne y (int_mul x x)). " ++
    "%query p 7 (sub 1 X) (int_add Y 1).") | return false
  let fs : SpanRows.Row := #[⟨0,0,7⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨1,0,1⟩,⟨0,1,-1⟩]
  let runs := [RankedRuns.Span.mk (-2) 2]
  let some p := certify d runs fs | return false
  let some partialRow := certify d [⟨0,2⟩] fs | return false
  let a := plan d
  let sample := #[(7 : Int),2,4,-1,3]
  return p.reverse && listed d p sample && !(listed d partialRow sample) &&
    index a p [7,2,4] == some 4 && recover a p [7,2,4] == some sample.toList &&
    (recover a p [7,2,3]).isNone && (recover a p [8,2,4]).isNone &&
    (AffineLine.direction [⟨0,1,0⟩,⟨1,0,0⟩]).isNone

#print axioms certified
#print axioms listed_iff
#print axioms valid
#print axioms full
#print axioms generated
#print axioms indexed
#print axioms recovered
#print axioms allPass
#print axioms published
#print axioms printed_count
end No.QuadraticRanks
