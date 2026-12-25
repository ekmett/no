import AffineInspection

/- Necessity of the replay preflight. For a live product every active
   owner has a public pivot. Every probe of that pivot is a genuine
   source witness, including when the pivot view is reflected. -/
namespace No.ComputedPivots
open SignedText AffineView
open AnswerSupport.Components (keys mem_keys assemble_by restrict)
open Rectangle (Box Axis pivots)

variable {src : String} {all : Bool} {d : Application} {f : Forest}
  {box : Box} {k : Nat} {seed : Array Int}

private theorem visible_root (d : Application) (f : Forest) (live : ids d ≠ [])
    (member : k ∈ keys d.query (partition d f)) : ∃ i ∈ ids d, f.root i = k := by
  obtain ⟨i,bound,rfl⟩ := mem_keys.mp member
  have slot : d.args[i]? = some d.args[i] := Array.getElem?_eq_getElem bound
  cases pin : d.args[i].value with
  | some z =>
    refine ⟨(ids d).headD 0,?_,by simp [partition,slot,pin]⟩
    cases h : ids d with
    | nil => contradiction
    | cons => simp
  | none => exact ⟨d.args[i].origin,free_iff.mpr
      ⟨_,Array.mem_of_getElem? slot,pin,rfl⟩,(owner d f i _ slot pin).symm⟩

theorem pivot_present (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (live : ids d ≠ [])
    (member : k ∈ keys d.query (partition d f)) : (pivot d f box k).isSome := by
  obtain ⟨es,t,rfl,_,_,visible,axes,_⟩ := compiled parsed built
  obtain ⟨i,h,rfl⟩ := visible_root _ _ live member
  have seen := visible i h
  have width := (AffinePivots.axes_ok axes).2.1
  rw [← List.map_fst_zip (Nat.le_of_eq width.symm),List.map_map,List.mem_map] at seen
  obtain ⟨p,m,eq⟩ := seen
  exact List.find?_isSome.mpr ⟨p,m,beq_iff_eq.mpr eq⟩

private theorem recorded {ps : List Nat} {g : Nat → Option Axis} {i : Nat} {a : Axis}
    (hit : ps.mapM g = some box) (slot : (i,a) ∈ ps.zip box) : g i = some a := by
  induction ps generalizing box with
  | nil => simp at slot
  | cons j ps ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hit
    obtain ⟨b,read,bs,more,rfl⟩ := hit
    rw [List.zip_cons_cons] at slot
    rcases List.mem_cons.mp slot with eq | later
    · cases eq; exact read
    · exact ih more later

private theorem one_class (parsed : Application.parse src all = some d)
    (checked : separate d f) (base : d.Realizes seed)
    {vs} (real : k ∈ keys d.query (partition d f) → d.Realizes vs) :
    d.Realizes (ReplayBudget.single d.query (partition d f) seed k vs) := by
  apply (Application.realizes_iff parsed).mp
  apply assemble_by (Application.wellScoped (Application.legal parsed).2)
    (independent parsed checked)
  intro j member
  split
  · next eq => exact restrict ((Application.realizes_iff parsed).mpr (real (eq ▸ member)))
  · exact restrict ((Application.realizes_iff parsed).mpr base)

-- Replacing one root by the inverse of a legal public value preserves
-- the simultaneous projected domains. The original assignment and
-- the new lifted assignment can therefore be joined at this class.
theorem legal_value {i : Nat} {a : Axis} {x : Int}
    (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (checked : separate d f) (base : d.Realizes seed)
    (found : pivot d f box k = some (i,a)) (point : x ∈ RankedRuns.values a) :
    d.Realizes (SpanRows.values (columns d f seed i) x) := by
  obtain ⟨es,t,rfl,cover,projected,_,axes,valid⟩ := compiled parsed built
  let g := (Projection.build (steps es)).forest
  obtain ⟨w,ok,_⟩ := (valid _).mp base
  obtain ⟨u,r,also,domainOk,_⟩ := (Projection.reconstruct cover _ _).mp ok
  obtain rfl := Option.some.inj (also.symm.trans projected)
  unfold pivot at found
  have iso := recorded axes (List.mem_of_find?_eq_some found)
  have root := ((AffinePivots.axis_ok iso).2 x).mp point
  let v : Assignment := fun j => if j = g.root i then (g.view i).inverse.eval x else r j
  have accepts : Projection.Permits u v := by
    intro j
    unfold v
    split
    · next eq => subst j; exact root
    · exact domainOk j
  have lifted : d.Realizes (row d (g.lift v)) :=
    (valid _).mpr ⟨_,(Projection.reconstruct cover _ _).mpr ⟨u,v,projected,accepts,rfl⟩,rfl⟩
  have pivotValue : g.lift v i = x := by simp [Forest.lift,v]
  rw [← pivotValue,pivot_row]
  exact one_class parsed checked base (fun _ => lifted)

variable {s : AnswerPhases.Shape} {b : AnswerPhases.Program} {limit : Nat}

private theorem probe_success (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (live : ids d ≠ [])
    (checked : separate d f) (base : d.Realizes seed)
    (passes : ∀ vs, d.Realizes vs → (ComputedReplay.replay d s limit vs).result.isSome = true) :
    tested d f box seed s limit = true := by
  apply List.all_eq_true.mpr
  intro k member
  have yes := pivot_present parsed built live member
  refine Bool.and_eq_true_iff.mpr ⟨yes,List.all_eq_true.mpr ?_⟩
  obtain ⟨⟨i,a⟩,found⟩ := Option.isSome_iff_exists.mp yes
  rw [schedule,found]
  intro vs probe
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp probe
  exact passes _ (legal_value parsed built checked base found
    (ReplayBudget.legal inside))

private theorem first
    (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (positive : 0 < Rectangle.width box) :
    ∃ vs, initial d f box = some vs := by
  obtain ⟨_,_,rfl,cover,projected,visible,axes,_⟩ := compiled parsed built
  obtain ⟨w,issued,_⟩ := (AffinePivots.issue_ok cover projected visible axes 0).mp positive
  exact ⟨_,by rw [initial,issued]; rfl⟩

private theorem gathered {get : Nat → Option Nat}
    (total : ∀ k, ∃ i, get k = some i) (ks : List Nat) :
    ∃ entries, ks.mapM get = some entries := by
  induction ks with
  | nil => exact ⟨[],rfl⟩
  | cons k ks ih =>
    obtain ⟨i,read⟩ := total k
    obtain ⟨xs,rest⟩ := ih
    exact ⟨i::xs,by simp [List.mapM_cons,read,rest]⟩

theorem complete (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (live : ids d ≠ [])
    (positive : 0 < Rectangle.width box) (checked : separate d f)
    (installed : AnswerPhases.compile d s = some b)
    (passes : ∀ vs, d.Realizes vs → (ComputedReplay.replay d s limit vs).result.isSome = true) :
    ∃ i c, inspect d s limit = some (i,c) ∧ c < limit := by
  obtain ⟨vs,init⟩ := first parsed built positive
  have base := (initial_ok parsed built init).1
  have tests := probe_success parsed built live checked base passes
  have cover := covers parsed built tests
  let p := partition d f
  let lines := schedule d f box vs
  let best := ReplayBudget.winner d s b vs lines
  let offset := fun k => AffinePivots.rank f (spine d) box
    (d.shown (ReplayBudget.single d.query p vs k (best k))).toList
  have found (k : Nat) : ∃ i, offset k = some i := by
    have yes : d.Realizes (ReplayBudget.single d.query p vs k (best k)) :=
      one_class parsed checked base fun h => ((cover k h).best base s b).1
    have inv := (recover_iff parsed built _ _).mpr ⟨yes,rfl⟩
    obtain ⟨i,hit,_⟩ := Option.bind_eq_some_iff.mp inv
    exact ⟨i,hit⟩
  obtain ⟨digits,ranked⟩ := gathered found (owners d f)
  refine ⟨digits.sum,ReplayBudget.peak d s b p vs lines,?_,
    (ReplayBudget.admitted parsed installed (independent parsed checked) base cover limit).mpr passes⟩
  dsimp only [offset,best,p,lines] at ranked
  simp [inspect,built,checked,installed,init,passes _ base,tests,guard,ranked,p,lines]

-- The forward direction needs just a successful inspection. For
-- completeness we additionally need a nonempty active product.
theorem admission_iff (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (live : ids d ≠ [])
    (positive : 0 < Rectangle.width box) (checked : separate d f)
    (installed : AnswerPhases.compile d s = some b) (cap : Nat) :
    (inspect d s cap).any (fun result => decide (result.2 < cap)) = true ↔
      ∀ vs, d.Realizes vs → (ComputedReplay.replay d s cap vs).result.isSome = true := by
  rw [Option.any_eq_true]
  constructor
  · rintro ⟨⟨i,c⟩,hit,lt⟩
    obtain ⟨_,_,_,_,_,_,_,_,threshold⟩ := inspected parsed hit
    exact (threshold cap).mp (of_decide_eq_true lt)
  · intro allPass
    obtain ⟨i,c,found,lt⟩ := complete parsed built live positive checked installed allPass
    exact ⟨(i,c),found,decide_eq_true lt⟩

theorem text_iff {width source problem}
    (input : SignedText.problem width source = some problem)
    (built : compile problem.call = some (f,box)) (live : ids problem.call ≠ [])
    (positive : 0 < Rectangle.width box) (checked : separate problem.call f)
    (installed : AnswerPhases.compile problem.call s = some b) (cap : Nat) :
    (inspect problem.call s cap).any (fun result => decide (result.2 < cap)) = true ↔
      ∀ vs, problem.call.Realizes vs →
        (ComputedReplay.read problem.call s cap (certificate problem vs)).result.isSome = true := by
  rw [admission_iff (problem_ok input).1 built live positive checked installed]
  apply forall_congr'
  intro vs
  apply forall_congr'
  intro ok
  rw [ComputedReplay.serialized input ok]

#print axioms pivot_present
#print axioms legal_value
#print axioms complete
#print axioms admission_iff
#print axioms text_iff
end No.ComputedPivots
