import FixedPorts
import SourceText

/- Public replay of a discovery split. A child identifies original factor
   occurrences and values at original private addresses. The cut and
   fixed literals come from the same externally supplied record. -/
namespace No.Separator.ComponentReplay
open Record Incidence

structure Child where
  ids : List Nat
  sites : List (Nat × Nat)
  deriving DecidableEq

-- Structural information depends only on the graph and the cut.
-- Store the dense owner of each original position once.
structure Routing (p : Plan) (w : Nat) (fs : Graph) where
  names : Array Nat
  slots : Array (Block p w fs)
  guard : Block p w fs
  blocks : List (Block p w fs)

def route (p : Plan) (w : Nat) (fs : Graph) : Routing p w fs :=
  let names := labels p w fs
  let keys := groupIds p w names
  let last := Fin.last keys.length
  let slots := (Array.range p.slots.length).map fun i =>
    if Local p w i then
      ⟨keys.idxOf (lookup names i),Nat.lt_succ_of_le List.idxOf_le_length⟩
    else last
  ⟨names,slots,last,List.finRange (keys.length+1)⟩

variable {p : Plan} {w : Nat} {fs : Graph} {back : Links} {data xs : List Nat}
  {parts : List Child}

def Routing.atSlot (r : Routing p w fs) (i : Nat) := r.slots[i]?.getD r.guard

theorem atSlot_eq (p w fs i) : (route p w fs).atSlot i = owner p w fs i := by
  simp only [Routing.atSlot,route,Array.getElem?_map,Array.getElem?_range]
  split
  · rfl
  · rename_i out
    have dead : ¬ Local p w i := by simp [Local,List.getElem?_eq_none (Nat.not_lt.mp out)]
    rw [owner,if_neg dead]
    rfl

def Routing.bucketOf (r : Routing p w fs) (item : Factor × Nat) : Block p w fs :=
  ((active p w item.1).head?.map r.atSlot).getD r.guard

theorem bucketOf_eq (p w fs t) :
    (route p w fs).bucketOf t = tag p w fs t.1 := by
  simp only [Routing.bucketOf,tag,funext (atSlot_eq p w fs)]
  rfl

structure Job where
  ids : List Nat
  columns : List Nat
  gates : List Gate

private def batch (p : Plan) (w : Nat) (rows : List (Factor × Nat)) : Job :=
  let facts := rows.map Prod.fst
  ⟨rows.map Prod.snd,(distinct (facts.flatMap (active p w))).mergeSort,facts.flatMap Factor.emit⟩

def Routing.jobs (r : Routing p w fs) : List Job :=
  let bins := fs.zipIdx.groupByKey r.bucketOf
  r.blocks.map fun b => batch p w (bins[b]?.getD [])

def schedule (p : Plan) (w : Nat) (fs : Graph) := (route p w fs).jobs

private def spec (p : Plan) (w : Nat) (fs : Graph) (b : Block p w fs) : Job :=
  let rows := fs.zipIdx.filter (fun t => tag p w fs t.1 == b)
  ⟨rows.map Prod.snd, (wires p w fs b).mergeSort, (bucket p w fs b).flatMap Factor.emit⟩

theorem schedule_eq (p w fs) :
    schedule p w fs = (List.finRange _).map (spec p w fs) := by
  have keys : (route p w fs).blocks = List.finRange _ := rfl
  simp only [schedule,Routing.jobs,keys]
  apply List.map_congr_left
  intro b _
  rw [Grouped.lookup]
  have original :
      (fs.zipIdx.filter (fun t => tag p w fs t.1 == b)).map Prod.fst = bucket p w fs b := by
    have h := List.filter_map (p := fun f => tag p w fs f == b)
      (f := Prod.fst) (l := fs.zipIdx)
    rw [List.zipIdx_map_fst] at h
    exact h.symm
  simp only [batch,bucketOf_eq,spec,wires,original]

variable {shared : List Nat} {pins more : Pins}

-- A prepared partition is independent of the current supplied values,
-- including the order of local columns and the original occurrence IDs.
private theorem same_job (ok : FixedPorts.ready p shared pins)
    (next : FixedPorts.ready p shared more)
    {i : Block (FixedPorts.condition p shared pins) w fs}
    {j : Block (FixedPorts.condition p shared more) w fs} (eq : i.val = j.val) :
    spec (FixedPorts.condition p shared pins) w fs i =
    spec (FixedPorts.condition p shared more) w fs j := by
  have same (f : Factor) : (tag (FixedPorts.condition p shared pins) w fs f == i) =
      (tag (FixedPorts.condition p shared more) w fs f == j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Fin.ext_iff,eq,FixedPorts.same_bucket ok next]
  simp only [spec,wires,bucket,same,FixedPorts.reads ok next]

theorem schedule_stable (ok : FixedPorts.ready p shared pins)
    (next : FixedPorts.ready p shared more) (w : Nat) (fs : Graph) :
    schedule (FixedPorts.condition p shared pins) w fs =
    schedule (FixedPorts.condition p shared more) w fs := by
  rw [schedule_eq,schedule_eq]
  apply List.ext_getElem
  · simp [FixedPorts.same_groups ok next]
  · intro i left right
    rw [List.getElem_map,List.getElem_map]
    exact same_job ok next (by simp)

def Job.packet (j : Job) (v : Values) : Child :=
  ⟨j.ids,j.columns.map fun i => (i,v i)⟩

def children (jobs : List Job) (v : Values) : List Child := jobs.map fun j => j.packet v

theorem occurrences (p w fs v) :
    ((children (schedule p w fs) v).flatMap Child.ids).Perm (List.range fs.length) := by
  let key := fun a : Factor × Nat => tag p w fs a.1
  have cover := Grouped.gather key _ (once _) fs.zipIdx (fun _ _ => in_range _)
  have indexed := cover.map Prod.snd
  simpa [children,schedule_eq,spec,Job.packet,List.flatMap_map,List.map_flatMap,
    key,List.zipIdx_map_snd,List.range_eq_range'] using indexed

-- Only the cells on those local lists, the shared key and the plan's
-- literals are read by the child gates (Incidence.cut.ports).
def replay (jobs : List Job) (v : Values) (parts : List Child) : Bool :=
  decide (parts.Perm (children jobs v)) && jobs.all fun j => j.gates.all (test v)

theorem replay_iff {q : Plan} (checked : valid p w fs back = true) (ready : prepare q data = some xs)
    (same : q.gates = p.gates := by rfl) :
    replay (schedule p w fs) (values xs) parts = true ↔
    parts.Perm (children (schedule p w fs) (values xs)) ∧ check q data = true := by
  rw [replay,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  have covered : ((schedule p w fs).flatMap Job.gates).Perm p.gates := by
    rw [schedule_eq,List.flatMap_map]
    exact (cut checked).cover
  rw [check,ready,same]
  simp only [List.all_eq_true]
  constructor
  · intro ok g hit
    obtain ⟨job,inJobs,used⟩ := List.mem_flatMap.mp (covered.mem_iff.mpr hit)
    exact ok job inJobs g used
  · exact fun ok job inJobs g used => ok g (covered.mem_iff.mp
      (List.mem_flatMap.mpr ⟨job,inJobs,used⟩))

theorem replay_ids (v : Values)
    (hit : replay (schedule p w fs) v parts = true) :
    (parts.flatMap Child.ids).Perm (List.range fs.length) :=
  ((of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1).flatMap_right Child.ids).trans
    (occurrences p w fs v)


-- A valid child of another record may agree on the cut while carrying
-- a different local witness. It cannot replace this record's child.
theorem no_splice {v : Values} {a b : Child} {rest : List Child}
    {jobs : List Job} (old : replay jobs v (a :: rest) = true)
    (new : replay jobs v (b :: rest) = true) : a = b := by
  have first := of_decide_eq_true (Bool.and_eq_true_iff.mp old).1
  have second := of_decide_eq_true (Bool.and_eq_true_iff.mp new).1
  have same := List.perm_iff_count.mp (first.trans second.symm) a
  by_cases eq : a = b
  · exact eq
  · simp [Ne.symm eq] at same

-- The natural source adapter expects an explicit family. Scope 0 is
-- the query setup, scope 1 its one transparent body. Number every
-- occurrence, including domain facts which emit no numeric gate.
structure Site where
  level : Nat
  declared : Nat
  factor : Factor
  deriving DecidableEq

structure Report where
  family : String
  boundary : List Nat
  sites : List Site
  links : Links
  wire : Nat
  shared : List Nat
  deriving DecidableEq

private def original : Gate → Factor
  | .add x y z => .define ⟨.add,x,y,z⟩ true
  | .mul x y z => .define ⟨.mul,x,y,z⟩ true
  | .lt x y => .less x y
  | .le x y => .atMost x y
  | .ne x y => .different x y
  | .eq x y => .equal x y

-- An atom refers to original binders as well as physical ports.
-- Neighboring inclusive bounds can form one between occurrence only
-- when the middle term matched before query arguments were substituted.
private def atoms : Index.Ty → Scalar.Formula → List (Index.Ty × List Gate × Gate)
  | .both a b,.both x y => atoms a x ++ atoms b y
  | t,.atom test a b =>
    let operands := match test with
      | .notNE | .notLT => [b,a]
      | _ => [a,b]
    [(t,operands.flatMap Scalar.definitions,Scalar.test test (Scalar.wire a) (Scalar.wire b))]
  | _,_ => []

private def terms (d : SourceText.Problem) : List Factor :=
  let out := (atoms d.query.body d.formula).foldl (fun (prev,rev) (t,defs,test) =>
    let acc := (defs.map original).reverse ++ rev
    match prev,t,test,rev with
    | some x,.neg (.lt (.lit _) y),.le v hi,.atMost lo u :: tail =>
      if x = y ∧ u = v then
        (none,(defs.map original).reverse ++ .between lo hi u :: tail)
      else (none,original test :: acc)
    | _,.neg (.lt (.lit _) _),_,_ => (none,original test :: acc)
    | _,.neg (.lt x (.lit _)),_,_ => (some x,original test :: acc)
    | _,_,_,_ => (none,original test :: acc)
    ) (none,[])
  out.2.reverse

private def frontier (n : Nat) (ids : List Nat) : Nat :=
  ids.foldl (fun m i => max m (i+1)) n

-- Shared expressions have a single producer. Repeated guards keep
-- separate addresses. A later gate may read a previously allocated wire.
private def stamp (scope : Nat) (entries : List Factor)
    (init : Nat × List Site) : Nat × List Site :=
  entries.foldl (fun (n,sites) f =>
    let stop := frontier n f.ports
    match f with
    | .define .. =>
      if sites.any (fun s => decide (s.factor = f)) then (n,sites)
      else (stop,⟨scope,stop,f⟩::sites)
    | _ => (stop,⟨scope,stop,f⟩::sites)) init

def declarations (d : SourceText.Problem) : Option (List Nat × List Site) := do
  let args ← d.query.args.mapM (SourceText.annotate d.plan)
  let boundary := args.map Scalar.wire
  let (n,q) := stamp 0 ((args.flatMap Scalar.definitions).map original) (0,[])
  let mid := stamp 1 (terms d ++ boundary.map Factor.domain) (frontier n boundary,q)
  return (boundary,(stamp 0 (d.hidden.map Factor.domain) mid).2.reverse)

def Report.graph (o : Report) := o.sites.map Site.factor

def aligned (d : SourceText.Problem) (index : Nat) (o : Report) : Prop :=
  d.name = o.family ∧ declarations d = some (o.boundary,o.sites) ∧
    o.boundary[index]? = some o.wire ∧ o.graph.flatMap Factor.emit = d.plan.gates ∧
    o.links = (List.range d.plan.slots.length).map (incident o.graph)

instance (d : SourceText.Problem) (index : Nat) (o : Report) : Decidable (aligned d index o) := by
  unfold aligned
  infer_instance

-- One compilation per source, original plan and proposed partition.
-- No row or separator value participates in compilation.
structure Compiled where
  plan : Plan
  wire : Nat
  shared : List Nat
  jobs : List Job

-- Only presence affects a slot's role in the graph. The placeholder
-- values never enter an equation, a supplied assignment or its record.
private def shape (ids : List Nat) : Pins := ids.map (·,0)

def compile (source plan : String) (index : Nat) (o : Report) : Option Compiled := do
  let d ← SourceText.problemWith source plan []
  guard (Source.certified d.query d.plan d.formula)
  guard (aligned d index o)
  guard o.shared.Nodup
  let choices := Producer.choices d.plan (producers o.graph)
  guard (o.shared.all fun i => o.boundary.contains i && choices.contains i)
  let split := FixedPorts.condition d.plan o.shared (shape o.shared)
  guard (validGraph split o.wire o.graph o.links)
  let r := route split o.wire o.graph
  guard (separatesWith split o.wire o.graph r.names)
  return ⟨d.plan,o.wire,o.shared,r.jobs⟩

-- Revisions supply the shared coordinates by original wire ID.
-- Without a required binding even an unchanged local row must fail.
def Compiled.accepts (c : Compiled) (data : List Nat) (key : Nat) (parts : List Child)
    (pins : Pins := []) : Bool :=
  decide ((pins.map Prod.fst).Perm c.shared) &&
    (prepare c.plan data).any fun xs =>
      (pins.all fun entry => values xs entry.1 == entry.2) &&
      key == values xs c.wire && replay c.jobs (values xs) parts

theorem missing_pin {c : Compiled} {i key : Nat} (required : i ∈ c.shared)
    (absent : i ∉ pins.map Prod.fst) : c.accepts data key parts pins = false := by
  have no : ¬ (pins.map Prod.fst).Perm c.shared := fun h => absent (h.symm.subset required)
  simp [Compiled.accepts,no]

private theorem ready_of {o : Report}
    (legal : ∀ i ∈ o.shared, i ∈ o.boundary ∧ i ∈ Producer.choices p (producers o.graph))
    (all : (pins.map Prod.fst).Perm o.shared) : FixedPorts.ready p o.shared pins = true := by
  apply List.all_eq_true.mpr
  intro i h
  obtain ⟨entry,hit,eq⟩ := List.mem_map.mp (all.symm.subset h)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Producer.choice_iff.mp (legal i h).2).1,
    List.lookup_isSome_iff.mpr ⟨entry,hit,beq_iff_eq.mpr eq.symm⟩⟩

theorem verified {source plan : String} {index key : Nat} {o : Report} {c : Compiled}
    (built : compile source plan index o = some c) (ok : c.accepts data key parts pins = true) :
    ∃ d, SourceText.problemWith source plan data = some d ∧ aligned d index o ∧
      (parts.flatMap Child.ids).Perm (List.range o.sites.length) ∧
      check d.plan data = true ∧ (pins.map Prod.fst).Perm o.shared ∧ o.shared.Nodup ∧
      (∀ i ∈ o.shared, i ∈ o.boundary ∧ i ∈ Producer.choices d.plan (producers o.graph)) ∧
      FixedPorts.ready d.plan o.shared pins = true ∧
      ∃ (checked : valid (FixedPorts.condition d.plan o.shared pins) o.wire o.graph o.links = true)
        (xs : List Nat), prepare d.plan data = some xs ∧ Pinned pins (values xs) ∧
        key = values xs o.wire ∧ parts.Perm (children c.jobs (values xs)) ∧
        (∀ j, Part (cut checked) key j (restrict (cut checked) (values xs) j)) ∧
        ∀ v R, Index.holds v R (values (Source.answer d.query xs)) d.query.body := by
  simp [compile,guard,Option.bind_eq_some_iff] at built
  obtain ⟨d,parsed,certified,origin,unique,legal,validPorts,nontrivial,rfl⟩ := built
  have h : valid (FixedPorts.condition d.plan o.shared (shape o.shared)) o.wire o.graph o.links = true :=
    Bool.and_eq_true_iff.mpr ⟨validPorts,nontrivial⟩
  simp only [Compiled.accepts,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨all,xs,prep,⟨fixed,eq⟩,localOk⟩ := ok
  have base := ready_of (p:=d.plan) (o:=o) (pins:=shape o.shared) legal (by simp [shape,Function.comp_def])
  have now := ready_of (p:=d.plan) (o:=o) (pins:=pins) legal all
  have current := (FixedPorts.stable base now).symm.trans h
  change replay (schedule _ _ _) _ _ = true at localOk
  rw [schedule_stable base now] at localOk
  have row := (replay_iff current prep).mp localOk
  have seen := replay_ids _ localOk
  rw [← schedule_stable base now] at row
  simp only [Report.graph,List.length_map] at seen
  have within : Scoped d.plan := fun g hg i hi => by
    simpa [FixedPorts.condition] using scope current g hg i hi
  have fits := (checked_iff within _).mp ⟨data,xs,prep,row.2,rfl⟩
  refine ⟨_,SourceText.problemWith_replace parsed data,origin,seen,row.2,all,unique,legal,now,current,xs,prep,
    fixed,eq,row.1,?_,?_⟩
  · rw [eq]
    exact Separator.split (cut current) ((FixedPorts.fits_iff now _ fixed).mpr fits.1) fits.2
  · intro v R
    rw [Source.quoted]
    exact ((Source.exact certified prep v R).mp row.2).2

#print axioms missing_pin
#print axioms schedule_stable
#print axioms atSlot_eq
#print axioms schedule_eq
#print axioms verified
#print axioms no_splice
#print axioms occurrences
#print axioms replay_iff
#print axioms replay_ids
end No.Separator.ComponentReplay
