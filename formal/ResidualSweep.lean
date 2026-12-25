import Residual
import DeltaTape
import BoundaryPlan
import Streaming
import Extraction

/- Only retained rows consume interpolation weights. Dropped rows still
   transport adjoints across affine definitions at their original positions.
   The release schedule uses logical addresses, before physical slot reuse. -/
namespace No.ResidualSweep
open Wiring LiveTape AffineTape Boundary
variable {F : Type} [Lean.Grind.Field F]

inductive Mode where
  | expanded
  | residual
  deriving DecidableEq

def column (j : Extraction.Slot) (r : Air.Row Source) :=
  Extraction.column (fun _ => r) j .zero

theorem operand {g : Gate} {r i} (j : Extraction.Slot)
    (row : layout g = some r) (hit : column j r = .wire i) : i ∈ g.reads := by
  cases g <;> simp [layout] at row
  all_goals subst r; cases j <;> simp_all [column, Extraction.column, Gate.reads]

-- A zero in a retained column *does* consume a weight. An omitted
-- operation has no source and consumes none.
structure Event where
  reads : List Nat
  full : Source
  seed : Option Source
  action : Action
  -- Fresh products remain committed. Two-endpoint replay may also
  -- transfer their weights at the same occurrence as their row seed.
  product : Option Def

def event (j : Extraction.Slot) (g : Gate) (r : Air.Row Source)
    (d fresh : Option Def) (live : List Nat) : Event :=
  ⟨g.reads, column j r, if d.isSome then none else some (column j r),
    ⟨d, fun i => decide (i ∈ g.reads ∧ i ∉ live ∧ d.map Def.z ≠ some i)⟩,
    if d.isSome then none else fresh⟩

-- Seen includes comparisons for definition selection. Only earlier ring
-- reads count towards the live set, just as in the forward pass.
def timeline (slots : Array (Option Nat)) (j : Extraction.Slot) :
    List Gate → Std.HashSet Nat → List Nat → List Event
  | [], _, _ => []
  | g :: gs, seen, live =>
    let next := seen.insertMany g.reads
    match layout g with
    | none => timeline slots j gs next live
    | some r => event j g r (select .affine slots seen g) (select .opening slots seen g) live ::
        timeline slots j gs next (g.reads ++ live)

-- Validation can cover every one of the 16,384 allowed gates. Keep
-- the structural equations for proofs, and use a forward accumulator
-- in the evaluator, just as for the plan's definition scan.
private def timelineTR (slots : Array (Option Nat)) (j : Extraction.Slot)
    (gs : List Gate) (seen : Std.HashSet Nat) (live : List Nat) :=
  go gs seen live #[] where
  go : List Gate → Std.HashSet Nat → List Nat → Array Event → List Event
    | [], _, _, acc => acc.toList
    | g :: gs, seen, live, acc =>
      let next := seen.insertMany g.reads
      match layout g with
      | none => go gs next live acc
      | some r =>
        let e := event j g r (select .affine slots seen g) (select .opening slots seen g) live
        go gs next (g.reads ++ live) (acc.push e)

@[csimp] private theorem timeline_eq : timeline = timelineTR := by
  funext slots j gs seen live
  have go (xs used prior acc) : timelineTR.go slots j xs used prior acc =
      acc.toList ++ timeline slots j xs used prior := by
    induction xs generalizing used prior acc with
    | nil => simp [timelineTR.go,timeline]
    | cons g xs ih =>
      rw [timelineTR.go,timeline]
      cases layout g <;> simp [ih]
  exact (go gs seen live #[]).symm

theorem occurrence {slots j gs seen live t}
    (mem : t ∈ timeline slots j gs seen live) :
    ∃ g ∈ gs, ∃ row pre prior, layout g = some row ∧
      t = event j g row (Boundary.select .affine slots pre g)
        (Boundary.select .opening slots pre g) prior := by
  induction gs generalizing seen live with
  | nil => contradiction
  | cons g gs ih =>
    rw [timeline] at mem
    cases h : layout g with
    | none =>
      rw [h] at mem
      obtain ⟨a,m,eq⟩ := ih mem
      exact ⟨a,List.mem_cons_of_mem _ m,eq⟩
    | some r =>
      rw [h] at mem
      rcases List.mem_cons.mp mem with here|later
      · exact ⟨g,List.mem_cons_self,r,seen,live,h,here⟩
      obtain ⟨a,m,eq⟩ := ih later
      exact ⟨a,List.mem_cons_of_mem _ m,eq⟩

theorem seeds (slots j gs seen live) :
    (timeline slots j gs seen live).filterMap Event.seed =
      ((keep .affine slots gs seen).filterMap layout).map (column j) := by
  induction gs generalizing seen live with
  | nil => rfl
  | cons g gs ih =>
    rw [timeline, keep, collectGates]
    unfold keep at ih
    cases layoutEq : layout g <;> cases selectEq : select .affine slots seen g <;>
      simp [event, ih, layoutEq]

-- Both layouts use this same chronology and slot assignment. An expanded
-- table consumes a seed at every ring row, even at an affine definition.
theorem full_columns (slots j gs seen live) :
    (timeline slots j gs seen live).map Event.full =
      (gs.filterMap layout).map (column j) := by
  induction gs generalizing seen live with
  | nil => rfl
  | cons g gs ih =>
    rw [timeline]
    cases layoutEq : layout g <;> simp [event,ih,layoutEq]

private inductive Ready (width : Nat) (ds : List Def) : (Nat → Prop) → List Event → Prop where
  | nil {prior} : Ready width ds prior []
  | cons {prior e es} (valid : e.action.Valid ds)
      (scope : inScope width (e.seed.getD .zero))
      (read : ∀ i, e.seed.getD .zero = .wire i → e.action.before prior i)
      (defn : ∀ d, e.action.defn = some d →
        d.x ≠ d.z ∧ d.y ≠ d.z ∧ e.action.before prior d.x ∧ e.action.before prior d.y)
      (tail : Ready width ds (e.action.before prior) es) : Ready width ds prior (e :: es)

private theorem ready {slots width ds gs seen live prior} (j : Extraction.Slot)
    (scope : ∀ g ∈ gs, ∀ i ∈ g.reads, i < width)
    (includes : ∀ d ∈ scan .affine slots gs seen, d ∈ ds)
    (later : ∀ d ∈ ds, d.z ∈ live ∨ d ∈ scan .affine slots gs seen)
    (priorOk : ∀ i ∈ live, prior i) :
    Ready width ds prior (timeline slots j gs seen live) := by
  induction gs generalizing seen live prior with
  | nil => exact .nil
  | cons g gs ih =>
    have inc : ∀ d ∈ scan .affine slots gs (seen.insertMany g.reads), d ∈ ds := by
      intro d hd
      apply includes
      rw [scan, collectGates]
      cases select .affine slots seen g <;> simp [scan] at hd ⊢ <;> simp [hd]
    have old (d : Def) (mem : d ∈ ds) :
        d.z ∈ live ∨ select .affine slots seen g = some d ∨ d ∈ scan .affine slots gs (seen.insertMany g.reads) := by
      specialize later d mem
      rw [scan, collectGates] at later
      cases sel : select .affine slots seen g <;> simp [sel, scan] at later ⊢ <;> grind
    have sub := (List.forall_mem_cons.mp scope)
    rw [timeline]
    cases row : layout g with
    | none =>
      refine ih sub.2 inc (fun d hd => ?_) priorOk
      rcases old d hd with seen | pick | late
      · exact .inl seen
      · have eq := (selected pick).1
        rw [← eq] at row
        cases op : d.op <;> simp [Def.gate, op, layout] at row
      · exact .inr late
    | some r =>
      let ev := event j g r (select .affine slots seen g) (select .opening slots seen g) live
      have here (d : Def) (pick : select .affine slots seen g = some d) :
          d.x ∈ g.reads ∧ d.y ∈ g.reads ∧ d.z ∈ g.reads := by
        rw [← (selected pick).1]
        cases op : d.op <;> simp [Def.gate, op, Gate.reads]
      have use (i : Nat) (hit : i ∈ g.reads) : ev.action.before prior i := by
        by_cases early : i ∈ live
        · exact .inl (priorOk i early)
        cases pick : select .affine slots seen g with
        | none => exact .inr (.inl (by simp [ev, event, hit, early, pick]))
        | some d =>
          by_cases same : d.z = i
          · exact .inr (.inr ⟨d,pick,same⟩)
          · exact .inr (.inl (by simp [ev, event, hit, early, pick, same]))
      have source (i : Nat) (hit : ev.seed.getD .zero = .wire i) : i ∈ g.reads := by
        cases pick : select .affine slots seen g <;> simp [ev,event,pick] at hit
        exact operand j row hit
      apply Ready.cons (e := ev)
      · constructor
        · intro d pick
          change select .affine slots seen g = some d at pick
          apply includes
          rw [scan, collectGates, pick]
          exact List.mem_cons_self
        · intro i retired mem
          obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
          simp only [ev,event,decide_eq_true_eq] at retired
          rcases old d hd with early | pick | late
          · exact retired.2.1 early
          · exact retired.2.2 (by rw [pick]; rfl)
          · exact fresh late (by simp [retired.1])
      · cases h : ev.seed.getD .zero with
        | wire i => exact sub.1 i (source i h)
        | _ => trivial
      · exact fun i hi => use i (source i hi)
      · intro d pick
        obtain ⟨x,y,_⟩ := here d pick
        have ne : d.x ≠ d.z ∧ d.y ≠ d.z := by
          change select .affine slots seen g = some d at pick
          simp [select, guard, Option.bind_eq_some_iff] at pick
          exact pick.2.2.2
        exact ⟨ne.1, ne.2, use _ x, use _ y⟩
      · apply ih sub.2 inc
        · intro d hd
          rcases old d hd with early | pick | late
          · exact .inl (List.mem_append_right _ early)
          · exact .inl (List.mem_append_left _ (here d pick).2.2)
          · exact .inr late
        · intro i hi
          exact (List.mem_append.mp hi).elim (use i) (fun h => .inl (priorOk i h))

-- The forward slot proof needs that an omitted destination can never
-- retire as a compact input, including when earlier rows only compare it.
theorem valid_action {p : Record.Plan} {j t}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (mem : t ∈ timeline p.slots.toArray j p.gates ∅ []) :
    t.action.Valid (definitions .affine p) := by
  have valid {prior es} (ready : Ready p.slots.length (definitions .affine p) prior es)
      (h : t ∈ es) : t.action.Valid (definitions .affine p) := by
    induction ready with
    | nil => contradiction
    | cons ok _ _ _ _ ih =>
      rcases List.mem_cons.mp h with rfl|later
      · exact ok
      · exact ih later
  exact valid (ready (prior := fun _ => False) j scope (fun _ h => h)
    (fun _ h => .inr h) (by simp)) mem

-- This list is a specification of the paired reverse iterators. It
-- explicitly fails if either stream has unconsumed weights or rows.
def attach : List Event → List F → Option (List (Event × F))
  | [], [] => some []
  | [], _ :: _ => none
  | e :: es, ws =>
    match e.seed with
    | none => (attach es ws).map ((e,0) :: ·)
    | some _ => match ws with
      | [] => none
      | w :: tail => (attach es tail).map ((e,w) :: ·)

def source (x : Event × F) := x.1.seed.getD .zero
def action (x : Event × F) := x.1.action

-- A weight belongs to a retained source and never to a skipped
-- definition. Keep the ordered scatter identity independent of values.
private theorem aligned {width ds prior es} (valid : Ready width ds prior es)
    (n : Nat) (z : F) (xs : List F) (len : xs.length = (es.filterMap Event.seed).length) :
    ∃ ts, attach es (xs.map (weight n z)) = some ts ∧
      (∀ t ∈ ts, inScope width (source t)) ∧ (∀ t ∈ ts, (action t).Valid ds) ∧
      Releases source action ts prior ∧
      (∀ a, pull source Prod.snd ts a =
        pull Prod.snd (weight n z ∘ Prod.fst) (xs.zip (es.filterMap Event.seed)) a) ∧
      ∀ (w : Nat → F) (p : F → F), xs.map p = (es.filterMap Event.seed).map (Wiring.read w) →
      ∀ a, eval width w (pull source Prod.snd ts a) =
        eval width w a + Opening.barycentric n p xs z := by
  induction valid generalizing xs with
  | nil =>
    simp at len
    subst xs
    refine ⟨[],rfl,by simp,by simp,trivial,fun _ => rfl,?_⟩
    simp [pull,Opening.barycentric] <;> grind
  | @cons prior e es ok scope read defn tail ih =>
    cases seed : e.seed with
    | none =>
      simp only [List.filterMap_cons,seed] at len
      obtain ⟨ts,eq,scope',ok',rel,form,pulled⟩ := ih xs len
      refine ⟨(e,0)::ts, by simp [attach,seed,eq],
        List.forall_mem_cons.mpr ⟨scope,scope'⟩, List.forall_mem_cons.mpr ⟨ok,ok'⟩,
        ⟨read,defn,rel⟩, ?_, ?_⟩
      · simpa [pull,source,seed,step] using form
      · simpa [pull,source,seed,step] using pulled
    | some s =>
      cases xs with
      | nil => simp [seed] at len
      | cons x xs =>
        obtain ⟨ts,eq,scope',ok',rel,form,pulled⟩ := ih xs (by simpa [seed] using len)
        refine ⟨(e,weight n z x)::ts, by simp [attach,seed,eq],
          List.forall_mem_cons.mpr ⟨scope,scope'⟩, List.forall_mem_cons.mpr ⟨ok,ok'⟩,
          ⟨read,defn,rel⟩, ?_, ?_⟩
        · intro a
          simpa [pull,source,seed] using form (step a s (weight n z x))
        · intro w p rows a
          simp [seed] at rows
          change eval width w (pull source Prod.snd ts (step a (e.seed.getD .zero) (weight n z x))) = _
          rw [pulled _ _ rows.2,eval_step _ _ _ scope,Opening.barycentric,rows.1,seed,weight]
          simp only [Option.getD_some]
          grind

theorem align {plan : Record.Plan} (j : Extraction.Slot)
    (scope : ∀ g ∈ plan.gates, ∀ i ∈ g.reads, i < plan.slots.length)
    {n : Nat} {z : F} {xs : List F}
    (count : xs.length = (Residual.active (residuals plan)).length) :
    let es := timeline plan.slots.toArray j plan.gates ∅ []
    ∃ ts, attach es (xs.map (weight n z)) = some ts ∧
      (∀ t ∈ ts, inScope plan.slots.length (source t)) ∧
      (∀ t ∈ ts, (action t).Valid (definitions .affine plan)) ∧
      Releases source action ts (fun _ => False) ∧
      ∀ a, pull source Prod.snd ts a =
        pull (fun t => column j t.2) (fun t => weight n z t.1)
          (xs.zip (Residual.active (residuals plan))) a := by
  have valid : Ready plan.slots.length (definitions .affine plan) (fun _ => False)
      (timeline plan.slots.toArray j plan.gates ∅ []) :=
    ready j scope (fun _ h => h) (fun _ h => .inr h) (by simp)
  obtain ⟨ts,eq,fit,acts,release,form,_⟩ := aligned valid n z xs
    (by simp [seeds,count,residuals,remaining,Residual.active])
  refine ⟨ts,eq,fit,acts,release,?_⟩
  intro a
  rw [form,seeds,List.zip_map_right,pull,pull,List.foldl_map]
  rfl

theorem pad_zero (p : F → F) (n : Nat) (z : F) (xs ys : List F)
    (empty : ys.map p = List.replicate ys.length 0) :
    Opening.barycentric n p (xs ++ ys) z = Opening.barycentric n p xs z := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at empty
      rw [Opening.barycentric.eq_2, empty.1, ih empty.2]
      grind
  | cons x xs ih => rw [List.cons_append, Opening.barycentric, ih, Opening.barycentric]

-- The selector is fixed by the requested column, including the two
-- public columns. The outside point does not influence the row schedule.
def weighted (plan : Record.Plan) (j : Extraction.Slot) (n : Nat) (z : F)
    (active pad : List F) : Option (List (Event × F)) :=
  let es := timeline plan.slots.toArray j plan.gates ∅ []
  let seeds := (Streaming.scan (fun _ w tail => w :: tail) [] z (Streaming.factors pad z)
    active (1 / Opening.count n)).2
  attach es seeds

def stream (plan : Record.Plan) (b : Nat → F) (j : Extraction.Slot)
    (n : Nat) (z : F) (active pad : List F) : Option F := do
  let ts ← weighted plan j n z active pad
  return (sweep plan.slots.length b source action Prod.snd ts).bias

private theorem supplied (j : Extraction.Slot) (w : Nat → F) (r : Air.Row Source) :
    Extraction.column (fun _ => gather w r) j 0 = Wiring.read w (column j r) := by
  cases j <;> rfl

theorem streamed_opening {q n : Nat} (e : Air.Encoding F q)
    (plan : Record.Plan) (b : Values) (j : Extraction.Slot)
    (scope : ∀ g ∈ plan.gates, ∀ i ∈ g.reads, i < plan.slots.length)
    {active pad : List F} {z : F} {p : F → F}
    (count : active.length = (Residual.active (residuals plan)).length)
    (positive : 0 < n) (nonzero : (Opening.count n : F) ≠ 0)
    (sep : (active ++ pad).Nodup) (length : (active ++ pad).length = n)
    (roots : ∀ x ∈ active ++ pad, x^n = 1) (away : z^n ≠ 1)
    (small : Polynomial.Degree (n-1) p)
    (rows : (active ++ pad).map p =
      (Residual.table plan (e.cast ∘ replay (definitions .affine plan) b) n).map
        (fun r => Extraction.column (fun _ => r) j 0)) :
    stream plan (e.cast ∘ b) j n z active pad = some (p z) := by
  let w := e.cast ∘ replay (definitions .affine plan) b
  have padding : n - (Residual.active (residuals plan)).length = pad.length := by
    rw [List.length_append] at length
    omega
  have off : Extraction.column (fun _ => Air.idle (0 : F) 0 0) j 0 = 0 := by
    cases j <;> rfl
  rw [List.map_append, Residual.table, List.map_append, List.map_replicate, off, List.length_map, padding] at rows
  obtain ⟨values,zeros⟩ := List.append_inj rows (by simp [count])
  have valid : Ready plan.slots.length (definitions .affine plan) (fun _ => False)
      (timeline plan.slots.toArray j plan.gates ∅ []) :=
    ready j scope (fun _ h => h) (fun _ h => .inr h) (by simp)
  have agree : active.map p =
      ((timeline plan.slots.toArray j plan.gates ∅ []).filterMap Event.seed).map (Wiring.read w) := by
    rw [values, seeds]
    simp only [List.map_map, Function.comp_def, supplied, residuals, remaining, Residual.active, w]
  obtain ⟨ts,attached,ok,acts,done,_,eqn⟩ := aligned valid n z active
    (by simp [seeds,count,residuals,remaining,Residual.active])
  have pull_eq := eqn w p agree
  rw [stream, weighted, Streaming.reverse_lagrange _ _ positive sep length roots away]
  rw [show active.foldr (fun x tail => weight n z x :: tail) [] = active.map (weight n z)
      from (List.map_eq_foldr ..).symm, attached]
  have vanish : eval plan.slots.length w ⟨0, fun _ => 0⟩ = 0 := by
    have zero (m : Nat) : dot w (fun _ => 0) m = 0 := by
      induction m with
      | zero => rfl
      | succ _ ih => rw [dot, ih]; grind
    simp [eval,zero] <;> grind
  have out := LiveTape.transpose e (region plan scope) b Prod.snd ok acts done
  rw [pull_eq, vanish, ← pad_zero p n z active pad zeros,
    Opening.agreement p z positive nonzero sep length roots away small (fun _ _ => rfl)] at out
  exact congrArg some (out.trans (by grind))

#print axioms timeline_eq
#print axioms seeds
#print axioms align
#print axioms full_columns
#print axioms streamed_opening
end No.ResidualSweep
