import QuadraticOrder
import QuadraticRanks
import AffineOffsets

/- Evaluate one owner at a time in the rank-zero row. Every sampled
   witness is real, and the component maxima assemble at the sum of
   their individual offsets in public mixed-radix order. -/
namespace No.QuadraticProduct
open SignedText AffineView
open AnswerSupport.Components (assemble owner_origin)
open AnswerPhases (Shape Program)
open ReplayBudget (cost winner peak)

variable {src : String} {all : Bool} {d : Application} {c : Deck}

theorem single (scope : d.query.Scoped) (c r k) :
    ReplayBudget.single d.query (owners d) (seed d c) k (row d c r) =
      SpanRows.values (slice d c k).fields (r k) := by
  rw [local_row]
  apply Array.ext (by simp [ReplayBudget.single,assemble,row,ComputedPivots.row,
    Application.query,Rectangle.display])
  intro i _ right
  have inside : i < d.args.size := by
    simpa [row,ComputedPivots.row,Rectangle.display] using right
  have slot := Array.getElem?_eq_getElem inside
  have same : (owners d).owner i = (owners d).owner d.args[i].origin := owner_origin scope slot
  simp only [ReplayBudget.single,assemble,Array.getElem_map,Array.getElem_range,seed]
  rw [← Option.some.injEq,← Array.getElem?_eq_getElem right,row_at slot]
  by_cases here : (owners d).owner d.args[i].origin = k <;>
    simp [row_at slot,heap,AffinePivots.replace,here,same]

theorem covered (parsed : Application.parse src all = some d) (ok : Exact d c) :
    ∀ k ∈ active d, ReplayBudget.Covers d (owners d) (seed d c) k (slice d c k) := by
  have scope := Application.wellScoped (Application.legal parsed).2
  intro k member
  have line := ok.lines k member
  refine ⟨line.ranked.normal,?_,?_⟩
  · intro vs real
    obtain ⟨r,legal,rfl⟩ := ok.covers vs real
    exact ⟨r k,legal k member,single scope c r k⟩
  · intro vs test
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp test
    refine ⟨QuadraticRanks.source parsed line ⟨x,ReplayBudget.legal hit,rfl⟩,?_⟩
    rw [local_row,single scope,local_row]
    simp [AffinePivots.replace]

private theorem first (ok : Checked d c) :
    Rectangle.rank (axes d c) ((order d).map (initial c)) = some 0 := by
  have result (ks : List Nat) (live : ∀ k ∈ ks, k ∈ active d) :
      Rectangle.rank (ks.map fun k => (c k).2) (ks.map (initial c)) = some 0 := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      obtain ⟨here,rest⟩ := List.forall_mem_cons.mp live
      have sorted : Rectangle.Sorted ((k::ks).map fun i => (c i).2) := by
        intro a mem
        obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
        exact (ok.lines i (live i h)).ranked.normal
      rw [List.map_cons,List.map_cons,Rectangle.rank_cons sorted]
      have normal : RankedRuns.Normal (c k).2 := (ok.lines k here).ranked.normal
      exact ⟨0,0,(normal.rank_iff ..).mpr (ok.first _ here),ih rest,by simp⟩
  exact result _ (fun k => (ok.tracks k).mp)

theorem offset_sum (scope : d.query.Scoped) (ok : Checked d c)
    {rows : Nat → Array Int} {amount : Nat → Nat}
    (image : Image d c (assemble d.query (owners d) rows))
    (each : ∀ k ∈ order d, rank d c
      (d.shown (ReplayBudget.single d.query (owners d) (seed d c) k (rows k))).toList =
        some (amount k)) :
    let total := ((order d).map amount).sum
    total < Rectangle.width (axes d c) ∧
      issue d c total = some (assemble d.query (owners d) rows) := by
  obtain ⟨r,live,same⟩ := image
  have zero := first ok
  have measured (k) (member : k ∈ order d) :
      Rectangle.rank (axes d c) ((order d).map (AffinePivots.replace (initial c) r k)) =
        some (amount k) := by
    have test := each k member
    have agree : AffinePivots.replace (initial c) (fun _ => r k) k =
        AffinePivots.replace (initial c) r k := by
      funext i
      by_cases same : i = k <;> simp [AffinePivots.replace,same]
    rwa [← ComputedPivots.one_slot,← same,single scope,local_row,agree,shown,rank_key ok] at test
  have nd : ((order d).map id).Nodup := by
    rw [List.map_id]; exact (Rectangle.fresh_axes ..).1
  have combined := AffinePivots.offsets id (fun _ x => x) (sorted ok) nd
    (seed:=initial c) (wanted:=r) (amount:=amount) zero (by simpa using measured)
  rw [List.map_id] at combined
  change Rectangle.rank (axes d c) ((order d).map r) = _ at combined
  refine ⟨Rectangle.rank_lt (sorted ok) combined,?_⟩
  have inv := (recover_iff scope ok (key d c r) (row d c r)).mpr ⟨⟨r,live,rfl⟩,shown d c r⟩
  rw [recover,rank_key ok,combined,Option.bind_some] at inv
  rwa [← same]

def peakRank (d c s b) :=
  let best := winner d s b (seed d c) (slice d c)
  ((order d).mapM fun k => rank d c (d.shown (best k)).toList).map List.sum

def charge (d c s b) := peak d s b (owners d) (seed d c) (slice d c)

private theorem seed_ok (parsed : Application.parse src all = some d) (ok : Checked d c) :
    d.Realizes (seed d c) := source parsed ok ⟨_,base ok,rfl⟩

-- The component winners and their joint row need no hidden search.
-- Local ties cost no extra rank, and the joint observation is exact.
theorem peak_rank (parsed : Application.parse src all = some d) (ok : Exact d c) (s b) :
    ∃ i vs, peakRank d c s b = some i ∧ i < Rectangle.width (axes d c) ∧
      issue d c i = some vs ∧ d.Realizes vs ∧ cost d s b vs = charge d c s b ∧
      ∀ row, d.Realizes row → cost d s b row ≤ cost d s b vs := by
  have scope := Application.wellScoped (Application.legal parsed).2
  have firstOk := seed_ok parsed ok.toChecked
  have tested := covered parsed ok
  have independent := AnswerSupport.Components.independent scope ok.live
  let best := winner d s b (seed d c) (slice d c)
  let read := fun k => rank d c (d.shown (best k)).toList
  let amount := fun k => (read k).getD 0
  have found (k) (mem : k ∈ order d) : read k = some (amount k) ∧
      ReplayBudget.single d.query (owners d) (seed d c) k (best k) = best k := by
    have member := (ok.tracks k).mp mem
    obtain ⟨real,only,_⟩ := (tested k member).best firstOk s b
    have inv := (recovered parsed ok (d.shown (best k)).toList (best k)).mpr ⟨real,rfl⟩
    obtain ⟨i,hit,_⟩ := Option.bind_eq_some_iff.mp inv
    change read k = some i at hit
    exact ⟨by simp [amount,hit],only⟩
  have offsets (ks : List Nat) (seen : ks ⊆ order d) : ks.mapM read = some (ks.map amount) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp [List.mapM_cons,(found k (seen List.mem_cons_self)).1,
        ih (fun _ h => seen (List.mem_cons_of_mem _ h))]
  obtain ⟨joint,price,maximum⟩ := ReplayBudget.joint parsed independent firstOk tested s b
  have fits := offset_sum scope ok.toChecked (rows:=best) (amount:=amount)
    (ok.covers _ joint) (fun k h => by rw [(found k h).2]; exact (found k h).1)
  exact ⟨_,_,congrArg (Option.map List.sum) (offsets _ (fun _ h => h)),
    fits.1,fits.2,joint,price,maximum⟩

theorem admitted {s b} (parsed : Application.parse src all = some d) (ok : Exact d c)
    (installed : AnswerPhases.compile d s = some b) (limit) :
    charge d c s b < limit ↔ ∀ vs, d.Realizes vs →
      (ComputedReplay.replay d s limit vs).result.isSome = true :=
  ReplayBudget.admitted parsed installed
    (AnswerSupport.Components.independent (Application.wellScoped (Application.legal parsed).2) ok.live)
    (seed_ok parsed ok.toChecked) (covered parsed ok) limit

theorem text_iff {width problem s b} (input : SignedText.problem width src = some problem)
    (ok : Exact problem.call c) (installed : AnswerPhases.compile problem.call s = some b) (limit) :
    charge problem.call c s b < limit ↔ ∀ vs, problem.call.Realizes vs →
      (ComputedReplay.read problem.call s limit (certificate problem vs)).result.isSome = true := by
  rw [admitted (problem_ok input).1 ok installed]
  apply forall_congr'
  intro vs
  apply forall_congr'
  intro real
  rw [ComputedReplay.serialized input real]

-- The first component reappears before the second pivot. Both
-- private preimages reach three digits only at their interior vertex.
-- A true cross-owner guard still joins the components. A constant
-- contradiction stays in the assigned component.
#guard Id.run do
  let text := fun extra => "p : int -> int -> int -> int -> int -> type = x u y v z => " ++
    "lt -2 x & lt x 2 & lt -2 y & lt y 2 & not (ne u (sub z (int_mul x x))) & " ++
    "not (ne v (sub z (int_mul y y)))" ++ extra ++
    ". %query p X (int_add U 0) Y (int_add V 0) 100."
  let some d := Application.parse (text "") | return false
  let some c := generate d | return false
  let s : Shape := ⟨[],[],[],[],fun _ _ _ => []⟩
  let some b := AnswerPhases.compile d s | return false
  let some i := peakRank d c s b | return false
  let some vs := issue d c i | return false
  let high := charge d c s b
  let p := projection d c
  let key := (d.shown vs).toList
  unless p.key? i == some key && p.witness key == some vs.toList do return false
  -- The same pivot digits cannot authorize a malformed suffix or
  -- override the shared literal or a non-pivot field.
  for bad in [key.dropLast,key ++ [0],key.set 4 101,key.set 1 99] do
    if p.accepts bad then return false
  for extra in [" & lt (int_add u v) 201", " & ne z 100"] do
    let some guarded := Application.parse (text extra) | return false
    if (generate guarded).isSome then return false
  return Rectangle.width (axes d c) == 9 && i == 4 && vs == #[0,100,0,100,100,100,100] &&
    recover d c [0,100,0,100,100] == some vs && (recover d c [0,99,0,100,100]).isNone &&
    (ComputedReplay.replay d s high vs).result.isNone &&
    (ComputedReplay.replay d s (high+1) vs).result.isSome

-- A public square cannot determine the hidden choice of sign.
#guard Id.run do
  let some d := Application.parse "p : int -> type = x => lt x 8. %query p (int_mul X X)."
    | return false
  return (generate d).isNone

#print axioms covered
#print axioms offset_sum
#print axioms peak_rank
#print axioms admitted
#print axioms text_iff
end No.QuadraticProduct
