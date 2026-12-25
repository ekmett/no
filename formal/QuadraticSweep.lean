import GroundedSecants
import OrderedDefinitions
import Grouped

/- One reverse visit per ordered producer. Consumers accumulate signed
   demand on the original coordinate. Multiple owners leave a boundary
   instead of copying a producer into every observation. -/
namespace No.QuadraticBounds
open AffineView SignedText

private def zero : Domain := ⟨some 0,some 0,[]⟩

structure Producer where
  target : Nat
  equation : Form

-- Canonicalization can change the orientation of a slot. Only an
-- original representative with earlier dependencies is a producer.
private def producer {q} (axes : ScalarBounds.Axes q) (p : Nat × Operand) : Option Producer := do
  let e ← expression axes (fun _ => none) p.2.erase
  guard (e.entries.all fun t => decide (t.root < p.1))
  return ⟨p.1,e.add (Form.line p.1 ⟨true,0⟩)⟩

def schedule {q} (axes : ScalarBounds.Axes q) :=
  ((Definitions.table q).toList.mergeSort (fun x y => decide (y.1 ≤ x.1))).filterMap (producer axes)

-- Every retained edge points to an earlier coordinate and every
-- target receives at most one visit in the descending sweep.
theorem schedule_order {q} (axes : ScalarBounds.Axes q) :
    (schedule axes).Pairwise (fun p r => p.target > r.target) := by
  let xs := (Definitions.table q).toList
  let prior := fun x y : Nat × Operand => decide (y.1 ≤ x.1)
  have sorted := List.sorted_mergeSort (le:=prior)
    (fun _ _ _ => by simp [prior]; omega) (fun _ _ => by simp [prior]; omega) xs
  have one : (xs.map Prod.fst).Nodup := by
    rw [show xs = (Definitions.table q).toList from rfl,Std.HashMap.map_fst_toList_eq_keys]
    exact Std.HashMap.nodup_keys
  have unique := ((List.mergeSort_perm xs prior).symm.map Prod.fst).nodup one
  rw [List.Nodup,List.pairwise_map] at unique
  rw [schedule,List.pairwise_filterMap]
  apply (sorted.and unique).imp
  intro x y h a ha b hb
  have target {p r} (ok : producer axes p = some r) : r.target = p.1 := by
    simp [producer,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    rfl
  rw [target ha,target hb]
  simp only [prior,decide_eq_true_eq] at h
  omega

#print axioms schedule_order

private theorem scheduled {q a axes p} (stmt : Statement q a)
    (hit : p ∈ schedule (q:=q) axes) : p.equation.eval (assignment a) = 0 := by
  obtain ⟨⟨i,e⟩,mem,ok⟩ := List.mem_filterMap.mp hit
  have eq := Definitions.value stmt
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_mergeSort.mp mem))
  simp [producer,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rhs,_,rfl⟩ := ok
  rw [Form.eval_add,Form.eval_line,expression_ok stmt (by simp) rhs]
  simp [View.eval,assignment,eq]; omega

private inductive Demand where
  | use (owner : Nat) (weight : Int)
  | boundary

-- A zero linear coefficient has no edge. A demand that becomes
-- excessive leaves the original equation as a separate observation.
private def bounded (k : Int) := decide (k.natAbs < 10^(2*integerDigits))

private def request (old : Option Demand) (owner : Nat) (k : Int) : Option Demand :=
  if k = 0 then old else
  match old with
  | none => some (if bounded k then .use owner k else .boundary)
  | some (.use i w) =>
    some (if owner = i ∧ bounded (k+w) then .use owner (k+w) else .boundary)
  | some .boundary => some .boundary

private theorem fanout_ok (i : Nat) (k w : Int) (ok : bounded (k+w) = true) :
    request (some (.use i w)) i k = some (.use i (k+w)) := by
  by_cases z : k = 0 <;> simp [request,z,ok]

private structure State where
  fresh : Nat := 0
  demand : Std.HashMap Nat Demand := {}
  sent : List (Nat × Observation) := []

private def post (s : State) (owner : Nat) (row : Observation) : State :=
  let next := row.body.entries.foldl
    (fun m t => m.alter t.root (fun old => request old owner t.linear)) s.demand
  ⟨max (owner+1) s.fresh,next,(owner,row)::s.sent⟩

private def start (s : State) (row : Observation) := post s s.fresh row

private def route (s : State) (p : Producer) : State :=
  match s.demand[p.target]? with
  | some (.use owner k) => post s owner ⟨zero,p.equation.scale k⟩
  | _ => start s ⟨zero,p.equation⟩

def emit (obs : List Observation) (ps : List Producer) :=
  (ps.foldl route (obs.foldl start {})).sent

def cost (rows : List (Nat × Observation)) :=
  (rows.map (fun p => p.2.body.entries.length)).sum

-- Neither fanout nor a large weight increases the number of entries
-- dispatched. Every selected producer contributes exactly its own size.
theorem work (obs ps) :
    cost (emit obs ps) = (obs.map (fun row => row.body.entries.length)).sum +
      (ps.map (fun p => p.equation.entries.length)).sum := by
  have seed (xs : List Observation) (s) :
      cost (xs.foldl start s).sent = cost s.sent + (xs.map (fun row => row.body.entries.length)).sum := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      simp [start,post,cost]
      omega
  have visit (xs : List Producer) (s) :
      cost (xs.foldl route s).sent = cost s.sent + (xs.map (fun p => p.equation.entries.length)).sum := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      unfold route
      split <;> simp [start,post,cost,Form.scale] <;> omega
  rw [emit,visit,seed]
  simp [cost]

private theorem emit_ok {w : Assignment} {obs ps}
    (initial : ∀ row ∈ obs, Observation.valid w row)
    (eqs : ∀ p ∈ ps, Form.eval w (Producer.equation p) = 0) :
    ∀ item ∈ emit obs ps, item.2.valid w := by
  let safe (s : State) := ∀ p ∈ s.sent, p.2.valid w
  have post_ok {s : State} {row} (prior : safe s) (ok : Observation.valid w row) (owner) :
      safe (post s owner row) := List.forall_mem_cons.mpr ⟨ok,prior⟩
  have seed (xs : List Observation) (s) (prior : safe s) (ok : ∀ t ∈ xs, t.valid w) :
      safe (xs.foldl start s) := by
    induction xs generalizing s with
    | nil => exact prior
    | cons x xs ih =>
      obtain ⟨h,rest⟩ := List.forall_mem_cons.mp ok
      exact ih _ (post_ok prior h _) rest
  have go (xs : List Producer) (s) (prior : safe s) (ok : ∀ p ∈ xs, p.equation.eval w = 0) :
      safe (xs.foldl route s) := by
    induction xs generalizing s with
    | nil => exact prior
    | cons x xs ih =>
      obtain ⟨h,rest⟩ := List.forall_mem_cons.mp ok
      apply ih _ _ rest
      unfold route
      split
      · apply post_ok prior; simp [Observation.valid,zero,Domain.allows,h]
      · apply post_ok prior; simp [Observation.valid,zero,Domain.allows,h]
  exact go ps _ (seed obs {} (by simp [safe]) initial) eqs

private def aggregate (rows : List (Nat × Observation)) :=
  rows.foldl (fun acc r =>
    Observation.mk (ScalarBounds.image .add false acc.out r.2.out) (r.2.body.add acc.body))
    ⟨zero,Form.literal 0⟩

private theorem aggregate_ok {rows w} (ok : ∀ p ∈ rows, Observation.valid w (Prod.snd p)) :
    (aggregate rows).valid w := by
  have acc (xs : List (Nat × Observation)) (s : Observation) (init : s.valid w)
      (valid : ∀ p ∈ xs, p.2.valid w) :
      (xs.foldl (fun acc r =>
        Observation.mk (ScalarBounds.image .add false acc.out r.2.out) (r.2.body.add acc.body)) s).valid w := by
    induction xs generalizing s with
    | nil => exact init
    | cons x xs ih =>
      obtain ⟨h,rest⟩ := List.forall_mem_cons.mp valid
      apply ih _ _ rest
      rw [Observation.valid,Form.eval_add,Int.add_comm]
      exact ScalarBounds.image_ok .add false init h (by simp)
  exact acc _ _ (by simp [Observation.valid,Domain.allows,zero,Form.eval,total,Form.literal]) ok

private def regions {q} (axes : ScalarBounds.Axes q) :=
  let tests := q.atoms.toList.filter (fun t => (t.less || t.negated) && (Definitions.target t).isNone)
  let tape := emit (tests.filterMap (observe axes (fun _ => none))) (schedule axes)
  let groups := tape.groupByKey Prod.fst
  groups.toList.map (fun p => aggregate p.2)

private theorem regions_ok {q a axes row} (stmt : Statement q a)
    (hit : row ∈ regions (q:=q) axes) : row.valid (assignment a) := by
  obtain ⟨⟨i,items⟩,mem,rfl⟩ := List.mem_map.mp hit
  apply aggregate_ok
  have found := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
  let tests := q.atoms.toList.filter (fun t => (t.less || t.negated) && (Definitions.target t).isNone)
  let tape := emit (tests.filterMap (observe axes (fun _ => none))) (schedule axes)
  have same := Grouped.lookup Prod.fst tape i
  rw [found,Option.getD_some] at same
  dsimp only
  rw [same]
  intro p hp
  apply emit_ok _ (fun _ => scheduled stmt) p (List.mem_filter.mp hp).1
  intro t ht
  obtain ⟨u,mu,read⟩ := List.mem_filterMap.mp ht
  exact observe_ok stmt (by simp) (stmt.2.2 u (Array.mem_toList_iff.mp (List.mem_filter.mp mu).1)) read

-- A repeated coefficient is collected once. Read the same normalized
-- rows independently and in groups with a common signed target.
private def prepare (row : Observation) : Option Observation := do
  guard (bounded row.body.bias &&
    row.body.entries.all fun e => bounded e.square && bounded e.linear)
  return ⟨row.out,⟨row.body.bias,collect row.body.entries⟩⟩

def rows {q} (axes : ScalarBounds.Axes q) (seed : Nat → Domain) :=
  (q.atoms.toList.filterMap (observe axes (ScalarBounds.singleton ∘ seed)) ++
    regions axes).filterMap prepare

theorem rows_ok {q a seed} (axes : ScalarBounds.Axes q) (stmt : Statement q a)
    (known : ∀ i, Domain.allows (seed i) (a[i]?.getD 0)) :
    ∀ row ∈ rows axes seed, row.valid (assignment a) := by
  intro row hit
  obtain ⟨src,found,built⟩ := List.mem_filterMap.mp hit
  have valid : src.valid (assignment a) := by
    rcases List.mem_append.mp found with localRow | region
    · obtain ⟨t,mt,got⟩ := List.mem_filterMap.mp localRow
      refine observe_ok stmt ?_ (stmt.2.2 _ (Array.mem_toList_iff.mp mt)) got
      intro i z hit
      exact ScalarBounds.singleton_ok (known i) (by simpa using hit)
    · exact regions_ok stmt region
  simp [prepare,guard,Option.bind_eq_some_iff] at built
  obtain ⟨_,rfl⟩ := built
  simpa only [Observation.valid,Form.eval,collect_ok] using valid

-- Disequalities participate in the later conflict check. Only
-- interval endpoints are useful for numerical projection here.
private def boundedRows (rs : List Observation) :=
  rs.filter fun r => r.out.low.isSome || r.out.high.isSome

def hints (seed : Nat → Domain) (rows : List Observation) :=
  let rs := boundedRows rows
  let single := rs.flatMap (fun row => project seed row.out row.body)
  (single ++ Grounded.derive rs).filter fun hint =>
    hint.2.low.all bounded && hint.2.high.all bounded

theorem hints_ok {seed w rs} (known : ∀ i, Domain.allows (seed i) (w i))
    (valid : ∀ row ∈ rs, Observation.valid w row)
    {p} (hit : p ∈ hints seed rs) : p.2.allows (w p.1) := by
  have live : ∀ row ∈ boundedRows rs, row.valid w :=
    fun row h => valid row (List.mem_filter.mp h).1
  rcases List.mem_append.mp (List.mem_filter.mp hit).1 with single | grouped
  · obtain ⟨row,mem,yes⟩ := List.mem_flatMap.mp single
    exact project_ok known (live row mem) yes
  · exact Grounded.derive_ok live grouped

#print axioms rows_ok
#print axioms fanout_ok
#print axioms work
#print axioms hints_ok
end No.QuadraticBounds
