import ComputedPivots
import ReplayProbes

/- One probe at a time replaces one root of the rank-zero row.
   Summing the individual ranks then addresses their joint choice,
   including repeated or reflected public occurrences. -/
namespace No.AffinePivots
open AffineView SignedText
open Rectangle (Box display pivots)
open AnswerSupport.Components (Partition assemble keys)

def replace (seed wanted : Assignment) (k i : Nat) :=
  if i = k then wanted i else seed i

def access (axis : Nat → Nat) (read : Nat → Int → Int) (r : Assignment) (i : Nat) :=
  read i (r (axis i))

theorem offsets (axis : Nat → Nat) (read : Nat → Int → Int) {ps : List Nat} {box : Box}
    (sorted : Rectangle.Sorted box) (distinct : (ps.map axis).Nodup)
    {seed wanted : Assignment} {amount : Nat → Nat}
    (first : Rectangle.rank box (ps.map (access axis read seed)) = some 0)
    (one : ∀ k ∈ ps.map axis,
      Rectangle.rank box (ps.map (access axis read (replace seed wanted k))) = some (amount k)) :
    Rectangle.rank box (ps.map (access axis read wanted)) = some ((ps.map axis).map amount).sum := by
  induction ps generalizing box with
  | nil =>
    cases box with
    | nil => rfl
    | cons a as => contradiction
  | cons i ps ih =>
    cases box with
    | nil => contradiction
    | cons a box =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp (List.map_cons ▸ distinct)
      have tail := (List.forall_mem_cons.mp sorted).2
      obtain ⟨d,j,zero,low,idx⟩ := (Rectangle.rank_cons sorted ..).mp first
      have inside := Rectangle.rank_lt tail low
      obtain rfl : j = 0 := by omega
      have product : Rectangle.width box * d = 0 := by omega
      obtain rfl := (Nat.mul_eq_zero.mp product).resolve_left (by omega)
      have head := one _ (List.mem_cons_self (a:=axis i))
      have fixed : ps.map (access axis read (replace seed wanted (axis i))) = ps.map (access axis read seed) := by
        apply List.map_congr_left
        intro t h
        have diff : axis t ≠ axis i := fun eq => fresh (eq ▸ List.mem_map_of_mem h)
        simp [access,replace,diff]
      have switched : access axis read (replace seed wanted (axis i)) i = access axis read wanted i := by
        simp [access,replace]
      rw [List.map_cons,switched,fixed] at head
      obtain ⟨digit,idx,number,still,weight⟩ := (Rectangle.rank_cons sorted ..).mp head
      obtain rfl := Option.some.inj (still.symm.trans low)
      have smaller : ∀ k ∈ ps.map axis,
          Rectangle.rank box (ps.map (access axis read (replace seed wanted k))) = some (amount k) := by
        intro k member
        have different : axis i ≠ k := fun same => fresh (same.symm ▸ member)
        have high : access axis read (replace seed wanted k) i = access axis read seed i := by
          simp [access,replace,different]
        have test := one k (List.mem_cons_of_mem _ member)
        rw [List.map_cons,high] at test
        obtain ⟨m,n,hit,done,eq⟩ := (Rectangle.rank_cons sorted ..).mp test
        obtain rfl := Option.some.inj (hit.symm.trans zero)
        simpa only [eq,Nat.mul_zero,Nat.add_zero] using done
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,Rectangle.rank_cons sorted]
      exact ⟨digit,_,number,ih tail rest low smaller,by rw [weight,Nat.zero_add,Nat.add_comm]⟩

theorem sum_rank {f t args box seed wanted amount}
    (built : axes f t args = some box)
    (zero : rank f args box (display args (f.lift seed)) = some 0)
    (one : ∀ k ∈ (pivots f.root [] args).map f.root,
      rank f args box (display args (f.lift (replace seed wanted k))) = some (amount k)) :
    let total := (((pivots f.root [] args).map f.root).map amount).sum
    total < Rectangle.width box ∧ select f args box total = some (display args (f.lift wanted)) := by
  simp only [rank_display] at zero one
  have sorted := (axes_ok built).1
  have joined := offsets (f.root) (fun i => (f.view i).eval) sorted
    (Rectangle.fresh_axes ..).1 zero one
  refine ⟨Rectangle.rank_lt sorted joined,(rank_iff built ..).mp ?_⟩
  rwa [rank_display]

#print axioms sum_rank
end No.AffinePivots

namespace No.ComputedPivots
open AffineView SignedText
open AnswerSupport.Components (assemble keys)
open ReplayBudget (single winner)

def owners (d : Application) (f : Forest) :=
  (Rectangle.pivots f.root [] (spine d)).map f.root

theorem one_slot (d : Application) (p : AnswerSupport.Components.Partition) (seed rows k) :
    single d.query p seed k (assemble d.query p rows) =
      single d.query p seed k (rows k) := by
  apply Array.ext (by simp [single,assemble])
  intro i h _
  have bound : i < d.query.args.size := by simpa [single,assemble] using h
  simp only [single,assemble,Array.getElem_map,Array.getElem_range]
  split
  · next same => simp [bound,same]
  · rfl

private theorem replaced (d f seed wanted k) :
    single d.query (partition d f) (row d (f.lift seed)) k (row d (f.lift wanted)) =
      row d (f.lift (AffinePivots.replace seed wanted k)) := by
  have view := ReplayBudget.root_row (q:=d.query) (owner d f) seed wanted k
  refine view.trans ?_
  apply Array.ext (by simp [SpanRows.values,ReplayBudget.fields,row,Rectangle.display,
    Application.query])
  intro i h _
  have bound : i < d.args.size := by
    simpa [SpanRows.values,ReplayBudget.fields,Application.query] using h
  cases pin : d.args[i].value with
  | some z =>
    simp [SpanRows.values,ReplayBudget.fields,row,Rectangle.display,Application.query,
      pin,SpanRows.eval_constant]
  | none =>
    by_cases here : f.root d.args[i].origin = k <;>
      simp [SpanRows.values,ReplayBudget.fields,row,Rectangle.display,Application.query,
        pin,SpanRows.eval_constant,SpanRows.eval_view,Forest.lift,AffinePivots.replace,here]

-- The sum selects the entire original row. The hidden preimage
-- participates in the proof even though only public pivots carry rank.
theorem assembled_rank {src all d f box seed rows amount}
    (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (base : d.Realizes seed)
    (joint : d.Realizes (assemble d.query (partition d f) rows))
    (zero : AffinePivots.rank f (spine d) box (d.shown seed).toList = some 0)
    (one : ∀ k ∈ owners d f, AffinePivots.rank f (spine d) box
      (d.shown (single d.query (partition d f) seed k (rows k))).toList = some (amount k)) :
    let total := ((owners d f).map amount).sum
    total < Rectangle.width box ∧
      (AffinePivots.issue f (spine d) box total).map (row d) =
        some (assemble d.query (partition d f) rows) := by
  obtain ⟨_,_,_,_,_,_,bounded,_⟩ := compiled parsed built
  obtain ⟨initial,begin⟩ := represented parsed built seed base
  obtain ⟨wanted,finish⟩ := represented parsed built _ joint
  change row d (f.lift initial) = seed at begin
  change row d (f.lift wanted) = _ at finish
  rw [← begin,shown] at zero
  have digit (k) (mem : k ∈ owners d f) :
      AffinePivots.rank f (spine d) box
        (Rectangle.display (spine d) (f.lift (AffinePivots.replace initial wanted k))) =
        some (amount k) := by
    have hit := one k mem
    rwa [← one_slot,← begin,← finish,replaced,shown] at hit
  obtain ⟨fits,answer⟩ := AffinePivots.sum_rank bounded zero digit
  rw [← shown,finish] at answer
  have index := (AffinePivots.rank_iff bounded ..).mpr answer
  have got := (recover_iff parsed built _ _).mpr ⟨joint,rfl⟩
  rw [recover,index,Option.bind_eq_bind,Option.bind_some] at got
  refine ⟨fits,?_⟩
  simpa [owners,Option.map_eq_some_iff,Option.bind_eq_some_iff] using got

-- Applying the offset law to the most expensive probes gives a
-- single rank whose issued assignment realizes the predicted charge.
theorem peak_rank {src all d f box seed ls s b amount}
    (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (split : separate d f)
    (base : d.Realizes seed)
    (cover : ∀ k ∈ keys d.query (partition d f),
      ReplayBudget.Covers d (partition d f) seed k (ls k))
    (zero : AffinePivots.rank f (spine d) box (d.shown seed).toList = some 0)
    (one : ∀ k ∈ owners d f, AffinePivots.rank f (spine d) box
      (d.shown (single d.query (partition d f) seed k (winner d s b seed ls k))).toList =
        some (amount k)) :
    let total := ((owners d f).map amount).sum
    total < Rectangle.width box ∧ ∃ w, AffinePivots.issue f (spine d) box total = some w ∧
      d.Realizes (row d w) ∧
      ReplayBudget.cost d s b (row d w) = ReplayBudget.peak d s b (partition d f) seed ls ∧
      ∀ vs, d.Realizes vs → ReplayBudget.cost d s b vs ≤ ReplayBudget.cost d s b (row d w) := by
  obtain ⟨valid,exactCost,maximal⟩ :=
    ReplayBudget.joint parsed (independent parsed split) base cover s b
  obtain ⟨fits,hit⟩ := assembled_rank parsed built base valid zero one
  obtain ⟨w,read,same⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨fits,w,read,?_⟩
  rw [same]
  exact ⟨valid,exactCost,maximal⟩

-- Interleaved roots with a reflected first pivot and a hole in the
-- second. Check the whole original assignment at every resulting sum.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> type = a b c => " ++
    "lt -2 a & lt a 2 & lt -2 b & lt b 3 & ne b 1. " ++
    "%query p (sub 1 X) (int_add Y 2) (int_add X 1).") | return false
  let some (f,box) := compile d | return false
  let p := partition d f
  let draw := AffinePivots.select f (spine d) box
  let some seed := (draw 0).bind (recover d f box) | return false
  for i in [:Rectangle.width box] do
    let some target := (draw i).bind (recover d f box) | return false
    let some ranks := (owners d f).mapM (fun k =>
      AffinePivots.rank f (spine d) box (d.shown (single d.query p seed k target)).toList)
      | return false
    unless ranks.sum == i &&
        (AffinePivots.issue f (spine d) box ranks.sum).map (row d) == some target do
      return false
  return (owners d f).length == 2

#print axioms assembled_rank
#print axioms peak_rank
end No.ComputedPivots
