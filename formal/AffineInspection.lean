import AffineOffsets

/- Recover a one-dimensional replay schedule directly from each
   checked public axis. The public coordinate already orders its runs.
   Compose its inverse with every occurrence of the same root. -/
namespace No.ComputedPivots
open AffineView SignedText
open AnswerSupport.Components (keys)
open Rectangle (Axis Box pivots)
open ReplayBudget (single probes Covers)

def pivot (d : Application) (f : Forest) (box : Box) (k : Nat) :=
  ((pivots f.root [] (spine d)).zip box).find? fun entry => f.root entry.1 == k

def columns (d : Application) (f : Forest) (seed : Array Int) (i : Nat) :=
  d.args.mapIdx fun j a =>
    if (partition d f).owner j = f.root i then
      match a.value with
      | some z => SpanRows.constant z
      | none => SpanRows.view ((f.view a.origin).comp (f.view i).inverse)
    else SpanRows.constant (seed[j]?.getD 0)

-- An unowned coordinate has no probe rows. Admission checks for a
-- real pivot at every key of the original source partition.
def schedule (d : Application) (f : Forest) (box : Box) (seed : Array Int) (k : Nat) :
    AffineLine.Line :=
  match pivot d f box k with
  | some (i,runs) => ⟨runs,columns d f seed i,false⟩
  | none => ⟨[],#[],false⟩

variable {d : Application} {f : Forest} {box : Box} {i k : Nat}
    {a : Axis} {seed : Array Int} {src : String} {all : Bool}

private theorem linear (d f seed i) : ∀ e ∈ columns d f seed i, e.y = 0 := by
  intro e h
  obtain ⟨j,_,rfl⟩ := Array.mem_mapIdx.mp h
  split <;> first | rfl | split <;> rfl

theorem pivot_row (d f seed i r) :
    SpanRows.values (columns d f seed i) (f.lift r i) =
      single d.query (partition d f) seed (f.root i) (row d (f.lift r)) := by
  apply Array.ext (by simp [single,AnswerSupport.Components.assemble,
    SpanRows.values,columns,Application.query])
  intro j h _
  have bound : j < d.args.size := by simpa [SpanRows.values,columns] using h
  simp only [single,AnswerSupport.Components.assemble,SpanRows.values,columns,
    Array.getElem_map,Array.getElem_range,Array.getElem_mapIdx]
  split
  · next active =>
    cases pin : d.args[j].value with
    | some z =>
      simp [row,Rectangle.display,bound,pin,SpanRows.eval_constant]
    | none =>
      have root : f.root d.args[j].origin = f.root i :=
        (owner d f j _ (Array.getElem?_eq_getElem bound) pin).symm.trans active
      simp [row,Rectangle.display,bound,pin,SpanRows.eval_view,Forest.lift,root]
  · exact SpanRows.eval_constant ..

private theorem same (d f seed i z) :
    let vs := SpanRows.values (columns d f seed i) z
    single d.query (partition d f) seed (f.root i) vs = vs := by
  dsimp only
  apply Array.ext (by simp [single,AnswerSupport.Components.assemble,
    SpanRows.values,columns,Application.query])
  intro j _ bound
  simp only [single,AnswerSupport.Components.assemble,Array.getElem_map,Array.getElem_range]
  split
  · exact by simp [bound]
  · next outside =>
    simp [SpanRows.values,columns,outside,SpanRows.eval_constant]

private theorem inside {ps : List Nat} {w : Assignment}
    (valid : ps.map w ∈ Rectangle.keys box) (atSlot : (i,a) ∈ ps.zip box) :
    w i ∈ RankedRuns.values a := by
  induction ps generalizing box with
  | nil => simp at atSlot
  | cons j ps ih =>
    cases box with
    | nil => simp at atSlot
    | cons b box =>
      simp only [List.map_cons,Rectangle.keys,List.mem_flatMap,List.mem_map,List.cons.injEq] at valid
      obtain ⟨_,head,_,tail,rfl,rfl⟩ := valid
      rw [List.zip_cons_cons] at atSlot
      rcases List.mem_cons.mp atSlot with found | later
      · cases found; exact head
      · exact ih tail later

theorem projected (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (found : pivot d f box k = some (i,a)) (seed : Array Int)
    {vs : Array Int} (ok : d.Realizes vs) :
    ∃ z ∈ RankedRuns.values a,
      single d.query (partition d f) seed k vs = SpanRows.values (columns d f seed i) z := by
  unfold pivot at found
  have owned := List.find?_some found
  have eq : f.root i = k := beq_iff_eq.mp owned
  obtain ⟨_,_,_,_,_,_,axes,_⟩ := compiled parsed built
  have sorted := (AffinePivots.axes_ok axes).1
  obtain ⟨r,eqr⟩ := represented parsed built vs ok
  change row d (f.lift r) = vs at eqr
  subst vs
  have inv := (recover_iff parsed built _ _).mpr ⟨ok,rfl⟩
  obtain ⟨rank,pos,_⟩ := Option.bind_eq_some_iff.mp inv
  rw [shown,AffinePivots.rank_display,Rectangle.rank_iff sorted,Rectangle.select_eq sorted] at pos
  refine ⟨f.lift r i,inside (List.mem_of_getElem? pos) (List.mem_of_find?_eq_some found),?_⟩
  rw [pivot_row,eq]

open AnswerPhases (Shape Program)

def tested (d f box seed s limit) :=
  (keys d.query (partition d f)).all fun k =>
    (pivot d f box k).isSome &&
      (probes d (schedule d f box seed k)).all fun vs =>
        (ComputedReplay.replay d s limit vs).result.isSome

theorem covers {s limit} (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (pass : tested d f box seed s limit = true) :
    ∀ k ∈ keys d.query (partition d f),
      Covers d (partition d f) seed k (schedule d f box seed k) := by
  obtain ⟨_,_,_,_,_,_,axes,_⟩ := compiled parsed built
  intro k member
  obtain ⟨present,tests⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass k member)
  obtain ⟨⟨i,runs⟩,found⟩ := Option.isSome_iff_exists.mp present
  have m := List.mem_of_find?_eq_some (show List.find? _ _ = some (i,runs) from found)
  have root : f.root i = k := by
    unfold pivot at found
    have exact := List.find?_some found
    exact beq_iff_eq.mp exact
  rw [schedule,found] at tests ⊢
  refine ⟨(AffinePivots.axes_ok axes).1 _ (List.of_mem_zip m).2,
    linear d f seed i,fun vs h => projected parsed built found seed h,?_⟩
  intro vs hit
  have good := List.all_eq_true.mp tests vs hit
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
  refine ⟨ReplayBudget.accepted ?_ good,?_⟩
  · simp [SpanRows.values,columns]
  · rw [← root]; exact same d f seed i x

def initial (d : Application) (f : Forest) (box : Box) :=
  (AffinePivots.issue f (spine d) box 0).map (row d)

theorem initial_ok (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (hit : initial d f box = some seed) :
    d.Realizes seed ∧ AffinePivots.rank f (spine d) box (d.shown seed).toList = some 0 := by
  obtain ⟨_,_,_,_,_,_,axes,_⟩ := compiled parsed built
  obtain ⟨w,issued,rfl⟩ := Option.map_eq_some_iff.mp hit
  have zero := (AffinePivots.rank_iff axes (d.shown (row d w)).toList 0).mpr
    (by rw [AffinePivots.select,issued,Option.map_some,shown])
  exact ⟨((recover_iff parsed built _ _).mp
    (by rw [recover,zero]; simp [issued])).1,zero⟩

-- Extract each measured offset from the checked public key. Only
-- values at actual pivots matter, and any failed lookup aborts.
private theorem measured {xs : List Nat} {get : Nat → Option Nat} {ns : List Nat}
    (hit : xs.mapM get = some ns) :
    ∃ amount : Nat → Nat, (∀ k ∈ xs, get k = some (amount k)) ∧ ns = xs.map amount := by
  let amount := fun i => (get i).getD 0
  refine ⟨amount,?_⟩
  induction xs generalizing ns with
  | nil => simp at hit; simp [hit]
  | cons k xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨v,here,ys,tail,rfl⟩ := hit
    obtain ⟨ready,rfl⟩ := ih tail
    have eq : amount k = v := by simp [amount,here]
    exact ⟨List.forall_mem_cons.mpr ⟨by rw [here,eq],ready⟩,by simp [eq]⟩

-- A successful inspection gives a rank and its charge. The joint
-- charge can exhaust even when all one-root probes succeeded.
def inspect (d : Application) (s : Shape) (limit : Nat) : Option (Nat × Nat) := do
  let (f,box) ← compile d
  guard (separate d f)
  let b ← AnswerPhases.compile d s
  let seed ← initial d f box
  guard (ComputedReplay.replay d s limit seed).result.isSome
  guard (tested d f box seed s limit)
  let lines := schedule d f box seed
  let p := partition d f
  let best := ReplayBudget.winner d s b seed lines
  let digits ← (owners d f).mapM fun k =>
    AffinePivots.rank f (spine d) box (d.shown (single d.query p seed k (best k))).toList
  return (digits.sum,ReplayBudget.peak d s b p seed lines)

theorem inspected {s limit index charge}
    (parsed : Application.parse src all = some d)
    (hit : inspect d s limit = some (index,charge)) :
    ∃ f box w, compile d = some (f,box) ∧ index < Rectangle.width box ∧
      AffinePivots.issue f (spine d) box index = some w ∧ d.Realizes (row d w) ∧
      (∀ budget, (ComputedReplay.replay d s budget (row d w)).result =
        if charge < budget then some ((d.shown (row d w)).toList,charge) else none) ∧
      (∀ budget, charge < budget ↔
        ∀ vs, d.Realizes vs → (ComputedReplay.replay d s budget vs).result.isSome = true) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,guard] at hit
  obtain ⟨⟨f,box⟩,built,more⟩ := hit
  dsimp only at more
  obtain ⟨_,ind,b,code,seed,init,_,_,_,pass,ns,read,eq⟩ := more
  have separateOk : separate d f = true := by split at ind <;> first | assumption | contradiction
  have testedOk : tested d f box seed s limit = true := by
    split at pass <;> first | assumption | contradiction
  obtain ⟨amount,offsets,rfl⟩ := measured read
  cases eq
  obtain ⟨base,zero⟩ := initial_ok parsed built init
  have cover := covers parsed built testedOk
  obtain ⟨fits,w,issued,real,price,_⟩ := peak_rank parsed built separateOk base cover zero offsets
  refine ⟨f,box,w,built,fits,issued,real,?_,
    ReplayBudget.admitted parsed code (independent parsed separateOk) base cover⟩
  intro budget
  rw [ComputedReplay.scheduled parsed code real]
  unfold ReplayBudget.cost at price
  rw [ReplayTrace.meter,price]
  split <;> simp [ReplayTrace.Report.result,price]

-- For a checked problem, the same boundary applies to processing
-- the entire generated certificate from its first token.
theorem text_threshold {width source p s limit index charge}
    (problem : SignedText.problem width source = some p)
    (hit : inspect p.call s limit = some (index,charge)) (budget) :
    charge < budget ↔ ∀ vs, p.call.Realizes vs →
      (ComputedReplay.read p.call s budget (certificate p vs)).result.isSome = true := by
  obtain ⟨_,_,_,_,_,_,_,_,threshold⟩ := inspected (problem_ok problem).1 hit
  rw [threshold]
  apply forall_congr'
  intro vs
  apply forall_congr'
  intro ok
  rw [ComputedReplay.serialized problem ok]

-- Both individual maxima fit the allowance for the combined
-- assignment. The combined witness spends exactly its last tick.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> type = a b c => " ++
    "lt -3 a & lt a 12 & lt -4 b & lt b 13. " ++
    "%query p (sub 1 X) (int_add Y 1) (int_add X 1).") | return false
  let s : Shape := ⟨[],[],[],[],fun _ _ _ => []⟩
  let some (f,box) := compile d | return false
  let some (i,high) := inspect d s 100 | return false
  let some w := AffinePivots.issue f (spine d) box i | return false
  let vs := row d w
  return inspect d s high == some (i,high) &&
    (ComputedReplay.replay d s high vs).result.isNone &&
    (ComputedReplay.replay d s (high+1) vs).result == some ((d.shown vs).toList,high)

#print axioms pivot_row
#print axioms projected
#print axioms covers
#print axioms initial_ok
#print axioms inspected
#print axioms text_threshold
end No.ComputedPivots
