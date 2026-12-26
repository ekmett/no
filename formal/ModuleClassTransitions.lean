import RefineSource
import ModuleClassHeads
import ClassEvaluation
import UnitFlow
import ObservationHorizon

/- Each action is a checked source slot specialized at the same carrier
   and dictionary. States are constructor positions, independent of the
   order in which an instance writes its case arms. -/
namespace No.ModuleClassTransitions
set_option autoImplicit false
open EventText
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads (Legal Call)
open Index (Ty Proof normal)
open UnitFlow (Edge)
open Explicit (Raw)

def stateTy (k : Nat) : Ty := .base (.atom k)
def outer {a : Assembly} (c : Certificate a.probe) :=
  PlanTree.outer (c.declarations.map normal) c.registration.header.objects.length

def scope {a : Assembly} (c : Certificate a.probe) (k : Nat) :=
  (outer c).obj (stateTy k)

def command (k dict label : Nat) : Raw :=
  .app (.app (.atom (objectKey label)) (Form.atom k).dataRaw) (.atom (objectKey dict))

def state (d : DataBlock) (i : Nat) : Raw := .atom (objectKey (d.first+i))

-- Even equal transition functions remain distinct at their own source
-- slots. The carrier, dictionary and method are all recoverable.
theorem command_iff {k dict label k' dict' label' : Nat} :
    command k dict label = command k' dict' label' ↔
      k = k' ∧ dict = dict' ∧ label = label' := by
  cases k <;> cases k' <;> simp [command,Form.dataRaw,objectKey] <;> omega

theorem state_iff {d : DataBlock} {i j : Nat} :
    state d i = state d j ↔ i = j := by
  simp only [state,objectKey,Raw.atom.injEq]
  omega

structure Action (a : Assembly) (c : Certificate a.probe) (k dict label : Nat) (term : Proof) : Prop where
  typed : PlanTree.Result (scope c k) (.arr .one (stateTy k) (stateTy k)) term ⟨0,0⟩
  legal : Legal a c 1 true term
  shape : ∃ dom b, term = .app .many dom (.atTy b (stateTy k) (.localVar (1+label)))
    (.localVar (1+dict))

def pairs (n : Nat) (labels : List Nat) :=
  (List.range n).flatMap fun i => labels.map (i,·)

-- The full compiler tries the original horizon first. The alternative
-- may use the distinctness forced by the requested final states.
inductive Policy where
  | original | tight
  deriving DecidableEq, Repr

def Policy.steps : Policy → Nat → ObservationHorizon.Samples → Nat
  | .original => ObservationHorizon.horizon
  | .tight => ObservationHorizon.tight

def Policy.bounded : Policy → Nat → Nat → ObservationHorizon.Samples → Option Nat
  | .original => ObservationHorizon.bounded
  | .tight => ObservationHorizon.boundedTight

theorem Policy.bounded_iff {p : Policy} {cap n h : Nat} {obs : ObservationHorizon.Samples} :
    p.bounded cap n obs = some h ↔ n ≤ cap ∧ p.steps n obs ≤ cap ∧ h = p.steps n obs := by
  cases p
  · exact ObservationHorizon.bounded_iff
  · exact ObservationHorizon.boundedTight_iff

structure Inventory (a : Assembly) (c : Certificate a.probe) where
  k : Nat
  dict : Nat
  d : DataBlock
  samples : Foundation.Samples Nat
  policy : Policy
  labels : List Nat
  edges : List Edge
  head : Nat → Proof
  goal : normal c.target = .arr .one (stateTy k) (stateTy k)
  source : d ∈ a.probe.header.data
  carrier : d.head = .atom k
  simple : d.params = []
  visible : ∀ ctor ∈ d.ctors, ctor.2 = .atom k ∧ ctor.1 ∈ a.visible
  limits : ∀ p ∈ samples.pairs, p.1 < d.ctors.length ∧ p.2 < d.ctors.length
  active : labels ≠ []
  keys : edges.map (fun e => (e.src,e.label)) = pairs d.ctors.length labels
  distinct : (edges.map (fun e => (e.src,e.label))).Nodup
  admitted : ∀ e ∈ edges, Action a c k dict e.label (head e.label)
  bounds : ∀ e ∈ edges, e.src < d.ctors.length ∧ e.dst < d.ctors.length
  size : (d.ctors.length+2)*(d.ctors.length+1) + d.ctors.length*(d.ctors.length*labels.length)
    + 2*d.ctors.length ≤ 4096
  capped : policy.steps d.ctors.length samples.pairs ≤ 4096
  computed : ∃ fuel, fuel ≤ 256 ∧
    max edges.length (samples.pairs.length *
      policy.steps d.ctors.length samples.pairs) * fuel ≤ 16384 ∧ ∀ e ∈ edges,
    ClassEvaluation.reduce (ClassEvaluation.environment c.registration) fuel
      (.app (command k dict e.label) (state d e.src)) = some (state d e.dst)

variable {a : Assembly} {c : Certificate a.probe}

namespace Inventory
variable (inv : Inventory a c) {e : Edge}

def raw := command inv.k inv.dict

def horizon := inv.policy.steps inv.d.ctors.length inv.samples.pairs

theorem tight_le :
    ObservationHorizon.tight inv.d.ctors.length inv.samples.pairs ≤ inv.horizon := by
  unfold horizon
  cases inv.policy
  · exact ObservationHorizon.tight_le ..
  · exact Nat.le_refl _

theorem horizon_formula :
    let d := (ObservationHorizon.inputs inv.d.ctors.length inv.samples.pairs).length
    ∃ k, k ≤ d ∧ inv.horizon =
      inv.d.ctors.length ^ (d-k) * ObservationHorizon.falling inv.d.ctors.length k := by
  unfold horizon
  cases inv.policy
  · exact ⟨0,Nat.zero_le _,by simp [Policy.steps,ObservationHorizon.horizon,
      ObservationHorizon.falling]⟩
  · exact ⟨_,Nat.min_le_left ..,rfl⟩

#print axioms horizon_formula

theorem nonempty : inv.samples.pairs ≠ [] := by
  induction inv.samples with
  | leaf => simp [Foundation.Samples.pairs]
  | both _ _ ih _ => simp [Foundation.Samples.pairs,ih]

theorem states : 0 < inv.d.ctors.length := by
  obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  exact Nat.zero_lt_of_lt (inv.limits p hit).1

theorem atLeast : inv.d.ctors.length ≤ inv.horizon :=
  Nat.le_trans (ObservationHorizon.tight_lower inv.nonempty fun p hit =>
    (inv.limits p hit).1) inv.tight_le

theorem positive : 0 < inv.horizon := Nat.lt_of_lt_of_le inv.states inv.atLeast

theorem single_horizon {x y : Nat} (one : inv.samples = .leaf x y) :
    inv.horizon = inv.d.ctors.length := by
  have valid := inv.limits
  rw [one] at valid
  rw [horizon,one]
  cases inv.policy
  · exact ObservationHorizon.single (valid (x,y) List.mem_cons_self).1
  · exact ObservationHorizon.tight_single (valid (x,y) List.mem_cons_self).1

theorem edge_count : inv.edges.length = inv.d.ctors.length * inv.labels.length := by
  have len := congrArg List.length inv.keys
  simpa [pairs,List.length_flatMap,List.map_const',List.sum_replicate_nat] using len

theorem labels_distinct : inv.labels.Nodup := by
  have nd := inv.distinct
  rw [inv.keys] at nd
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt inv.states)
  rw [eq,pairs,List.range_succ,List.flatMap_append] at nd
  have last := (List.nodup_append.mp nd).2.1
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at last
  exact (List.pairwise_map.mp last).imp fun ne same => ne (by rw [same])

theorem label_count (j : Nat) :
    (inv.edges.map Edge.label).count j ≤ inv.d.ctors.length := by
  have eq := congrArg (List.map Prod.snd) inv.keys
  simp only [List.map_map,Function.comp_def] at eq
  rw [eq]
  simp [pairs,List.map_flatMap,List.count_flatMap,Function.comp_def,
    List.map_const',List.sum_replicate_nat,inv.labels_distinct.count]
  split <;> simp

theorem source_count (j : Nat) :
    (inv.edges.map Edge.src).count j ≤ inv.labels.length := by
  have eq := congrArg (List.map Prod.fst) inv.keys
  simp only [List.map_map,Function.comp_def] at eq
  rw [eq]
  suffices ∀ n, ((pairs n inv.labels).map Prod.fst).count j =
      if j < n then inv.labels.length else 0 by
    rw [this]
    split <;> simp
  intro n
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    unfold pairs at *
    rw [List.range_succ,List.flatMap_append,List.map_append,List.count_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,
      Function.comp_def,List.map_const',List.count_replicate,beq_iff_eq]
    split <;> split <;> split <;> omega

#print axioms edge_count
#print axioms single_horizon
#print axioms labels_distinct
#print axioms label_count
#print axioms source_count

theorem typed (h : e ∈ inv.edges) :
    PlanTree.Result (scope c inv.k) (.arr .one (stateTy inv.k) (stateTy inv.k))
      (inv.head e.label) ⟨0,0⟩ :=
  (inv.admitted e h).typed

theorem legal (h : e ∈ inv.edges) : Legal a c 1 true (inv.head e.label) :=
  (inv.admitted e h).legal

theorem shape (h : e ∈ inv.edges) :
    ∃ dom b, inv.head e.label =
      .app .many dom (.atTy b (stateTy inv.k) (.localVar (1+e.label))) (.localVar (1+inv.dict)) :=
  (inv.admitted e h).shape

theorem call (h : e ∈ inv.edges) : Call a c e.label inv.k inv.dict := by
  obtain ⟨dom,b,eq⟩ := inv.shape h
  apply (inv.legal h).calls (depth:=1)
  rw [eq]
  exact .call rfl rfl

-- A bare action lives outside the path's lambda. Lower exactly the
-- two global addresses, keeping the original domain and specialization.
def closedHead (j : Nat) : Proof :=
  match inv.head j with
  | .app .many dom (.atTy b ty (.localVar i)) (.localVar d) =>
    .app .many dom (.atTy b ty (.localVar (i-1))) (.localVar (d-1))
  | t => t

theorem closedShape (h : e ∈ inv.edges) :
    ∃ dom b, inv.closedHead e.label =
      .app .many dom (.atTy b (stateTy inv.k) (.localVar e.label)) (.localVar inv.dict) := by
  obtain ⟨dom,b,eq⟩ := inv.shape h
  exact ⟨dom,b,by simp [closedHead,eq]⟩

theorem closedLegal (h : e ∈ inv.edges) : Legal a c 0 true (inv.closedHead e.label) := by
  obtain ⟨dom,b,eq⟩ := inv.closedShape h
  rw [eq]
  simpa only [Nat.zero_add] using
    Legal.call (n:=0) (dom:=dom) (b:=b) (inv.call h)

theorem closedTyped (h : e ∈ inv.edges) :
    PlanTree.Result (outer c) (.arr .one (stateTy inv.k) (stateTy inv.k))
      (inv.closedHead e.label) ⟨0,0⟩ := by
  obtain ⟨dom,b,eq⟩ := inv.shape h
  have checked := inv.typed h
  rw [eq] at checked
  simp only [closedHead,eq,Nat.add_sub_cancel_left]
  have slots := checked.2.1
  simp only [scope,outer,PlanTree.outer,PlanTree.Scope.obj,PlanTree.Scope.context,
    Index.check,List.nil_append,List.cons_append,Nat.one_add,List.getElem?_cons_succ] at slots
  refine ⟨checked.1,?_,?_⟩
  · simpa only [outer,PlanTree.outer,PlanTree.Scope.context,Index.check,List.nil_append] using slots
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at slots
    simp only [outer,PlanTree.outer,Proof.flow,CaseFlow.lookup slots.1.2,CaseFlow.lookup slots.2]
    exact .seq .skip (.many .skip)

theorem step (h : e ∈ inv.edges) :
    Eliminators.Forward (ClassEvaluation.environment c.registration)
      (.app (inv.raw e.label) (state inv.d e.src)) (state inv.d e.dst) := by
  obtain ⟨_,_,_,checked⟩ := inv.computed
  exact ClassEvaluation.forward (checked e h)

-- Every advertised action produces one successor from every state.
theorem total {i j : Nat} (state : i < inv.d.ctors.length) (action : j ∈ inv.labels) :
    ∃ e ∈ inv.edges, e.src = i ∧ e.label = j := by
  have key : (i,j) ∈ inv.edges.map (fun e => (e.src,e.label)) := by
    rw [inv.keys]
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr state,List.mem_map_of_mem action⟩
  obtain ⟨e,hit,eq⟩ := List.mem_map.mp key
  exact ⟨e,hit,Prod.mk.inj eq⟩

theorem deterministic {f : Edge} (left : e ∈ inv.edges) (right : f ∈ inv.edges)
    (src : e.src = f.src) (label : e.label = f.label) : e.dst = f.dst := by
  obtain ⟨_,_,_,checked⟩ := inv.computed
  have eq := checked e left
  rw [src,label,checked f right] at eq
  simp only [state,objectKey,Option.some.injEq,Raw.atom.injEq] at eq
  omega

-- Constructor ordinals still name the same objects after class lowering.
theorem constructorAt {i : Nat} (inside : i < inv.d.ctors.length) :
    ∃ name ∈ a.visible, inv.d.ctors[i]? = some (name,.atom inv.k) ∧
      c.registration.header.objects[inv.d.first+i]? = some (name,.atom inv.k) := by
  obtain ⟨⟨name,ty⟩,slot⟩ : ∃ row, inv.d.ctors[i]? = some row :=
    ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨eq,seen⟩ := inv.visible _ (List.mem_of_getElem? slot)
  change ty = _ at eq
  subst ty
  refine ⟨name,seen,slot,?_⟩
  obtain ⟨_,_,_,layout⟩ := c.ordered
  have prior := (a.probe.header.history.slots _ inv.source).ctorAt slot
  rw [layout.entries,List.append_assoc,List.append_assoc,List.getElem?_append_left]
  · exact prior
  · exact (List.getElem?_eq_some_iff.mp prior).choose

theorem endpoints {pair : Nat × Nat} (hit : pair ∈ inv.samples.pairs) :
    ∃ x ∈ a.visible, ∃ y ∈ a.visible,
      c.registration.header.objects[inv.d.first+pair.1]? = some (x,.atom inv.k) ∧
      c.registration.header.objects[inv.d.first+pair.2]? = some (y,.atom inv.k) := by
  obtain ⟨left,right⟩ := inv.limits pair hit
  obtain ⟨x,seen,_,start⟩ := inv.constructorAt left
  obtain ⟨y,known,_,finish⟩ := inv.constructorAt right
  exact ⟨x,seen,y,known,start,finish⟩

theorem head_iff {f : Edge} (left : e ∈ inv.edges) (right : f ∈ inv.edges) :
    inv.head e.label = inv.head f.label ↔ e.label = f.label := by
  constructor
  · obtain ⟨_,_,first⟩ := inv.shape left
    obtain ⟨_,_,last⟩ := inv.shape right
    simp only [first,last,Proof.app.injEq,Proof.atTy.injEq,Proof.localVar.injEq]
    rintro ⟨_,_,_,_,_,eq,_⟩
    omega
  exact congrArg inv.head

#print axioms endpoints
#print axioms head_iff
end Inventory

-- Keep the proof term admitted by the head reader. Decode the two
-- shifted addresses only after checking its type and empty footprint.
private structure Entry (a : Assembly) (c : Certificate a.probe) (k dict : Nat) where
  label : Nat
  term : Proof
  action : Action a c k dict label term

variable {k dict : Nat}

private def choose (dict : Nat) (h : ModuleClassHeads.Head a c (scope c k)) :
    Option (Entry a c k dict) := do
  match shape : h.term with
  | .app .many dom (.atTy b ty (.localVar m)) (.localVar d) =>
    let label := m-1
    if ok : h.active = true ∧ h.ty = .arr .one (stateTy k) (stateTy k) ∧
        h.usage = ⟨0,0⟩ ∧ ty = stateTy k ∧ m = 1+label ∧ d = 1+dict then
      return ⟨label,h.term,
        by rw [← ok.2.1,← ok.2.2.1]; exact h.result,
        by rw [← ok.1]; exact h.legal,
        dom,b,by rw [shape,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2]⟩
    failure
  | _ => failure

private def headAt (xs : List (Entry a c k dict)) (j : Nat) : Proof :=
  ((xs.find? (·.label == j)).map Entry.term).getD (.localVar 0)

private theorem headAt_origin {xs : List (Entry a c k dict)} {j : Nat}
    (hit : j ∈ xs.map Entry.label) :
    ∃ y ∈ xs, y.label = j ∧ y.term = headAt xs j := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨y,atSlot⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (xs:=xs) (p:=fun e => e.label == x.label)).mpr ⟨x,mem,by simp⟩)
  have same : y.label = x.label := by simpa using List.find?_some atSlot
  simp only [headAt,atSlot,Option.map_some,Option.getD_some]
  exact ⟨y,List.mem_of_find?_eq_some atSlot,same,rfl⟩

private theorem headAt_valid {xs : List (Entry a c k dict)} {j : Nat}
    (hit : j ∈ xs.map Entry.label) : Action a c k dict j (headAt xs j) := by
  obtain ⟨y,_,rfl,eq⟩ := headAt_origin hit
  rw [← eq]
  exact y.action

private structure Row (p : Eliminators.Prefix) (d : DataBlock) (k dict fuel : Nat) where
  edge : Edge
  bounds : edge.src < d.ctors.length ∧ edge.dst < d.ctors.length
  used : Nat
  limit : used ≤ fuel
  result : ∀ n, ClassEvaluation.reduce p n
    (.app (command k dict edge.label) (state d edge.src)) = some (state d edge.dst) ↔ used ≤ n

-- A terminal must be exactly the key of a constructor of this block.
-- Check the original key after recovering the candidate ordinal.
private def evaluate (p : Eliminators.Prefix) (d : DataBlock) (k dict fuel : Nat)
    (key : Nat × Nat) : Option (Row p d k dict fuel) := do
  match done : ClassEvaluation.measure p fuel (.app (command k dict key.2) (state d key.1)) with
  | some (.atom x,used) =>
    let j := x/3-d.first
    if valid : key.1 < d.ctors.length ∧ j < d.ctors.length ∧ x = objectKey (d.first+j) then
      have law := ClassEvaluation.measured done
      return ⟨⟨key.2,key.1,j⟩,⟨valid.1,valid.2.1⟩,used,law.1,by
        rw [valid.2.2] at law
        exact law.2⟩
    failure
  | _ => failure

-- Split the same bounded evaluator budget across the inventory or
-- across the calls in one supplied function.
def fuelPerAction (calls : Nat) := min 256 (16384 / calls)

theorem fuel_budget (n : Nat) :
    fuelPerAction n ≤ 256 ∧ n * fuelPerAction n ≤ 16384 :=
  ⟨Nat.min_le_left ..,Nat.le_trans (Nat.mul_le_mul_left n (Nat.min_le_right ..))
    (Nat.mul_div_le 16384 n)⟩

#print axioms fuel_budget

-- Measuring once with the table allowance preserves the old check at
-- either horizon, including the case where the path budget is smaller.
theorem price_iff {count lanes h : Nat} (pos : 0 < count)
    {p : Eliminators.Prefix} {t u : Raw} :
    ClassEvaluation.reduce p (fuelPerAction (max count (lanes*h))) t = some u ↔
    ∃ used, ClassEvaluation.measure p (fuelPerAction count) t = some (u,used) ∧
      used ≤ fuelPerAction (max count (lanes*h)) := by
  apply ClassEvaluation.afford_iff
  obtain ⟨limit,all⟩ := fuel_budget (max count (lanes*h))
  refine Nat.le_min.mpr ⟨limit,(Nat.le_div_iff_mul_le pos).mpr ?_⟩
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left ..)) all

#print axioms price_iff

-- The old table charge suffices for a singleton sample and its
-- unmodified single-lane horizon.
theorem Inventory.single_workload (inv : Inventory a c) {x y : Nat}
    (one : inv.samples = .leaf x y) :
    max inv.edges.length (inv.samples.pairs.length * inv.horizon) = inv.edges.length := by
  rw [inv.single_horizon one,one,inv.edge_count]
  simp only [Foundation.Samples.pairs,List.length_singleton,Nat.one_mul]
  exact Nat.max_eq_left (Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr inv.active))

-- A checked table is evaluated with at most the shared budget. The
-- same reduction therefore succeeds with the full per-action allowance.
theorem Inventory.table_reduce (inv : Inventory a c) {e : Edge} (hit : e ∈ inv.edges) :
    ClassEvaluation.reduce (ClassEvaluation.environment c.registration)
      (fuelPerAction (max inv.edges.length (inv.samples.pairs.length * inv.horizon)))
      (.app (inv.raw e.label) (state inv.d e.src)) = some (state inv.d e.dst) := by
  obtain ⟨fuel,limit,budget,checked⟩ := inv.computed
  apply ClassEvaluation.reduce_mono (checked e hit)
  apply Nat.le_min.mpr
  refine ⟨limit,(Nat.le_div_iff_mul_le
    (Nat.lt_of_lt_of_le (List.length_pos_of_mem hit) (Nat.le_max_left ..))).mpr ?_⟩
  rw [Nat.mul_comm]
  exact budget

#print axioms Inventory.single_workload
#print axioms Inventory.table_reduce

-- Reserve enough calls both for the transition table and for replay
-- of one bounded function at every written occurrence.
theorem Inventory.reduce (inv : Inventory a c) {e : Edge} (hit : e ∈ inv.edges)
    {n : Nat} (pos : 0 < n) (size : n ≤ inv.horizon) :
    ClassEvaluation.reduce (ClassEvaluation.environment c.registration)
      (fuelPerAction (n * inv.samples.pairs.length))
      (.app (inv.raw e.label) (state inv.d e.src)) = some (state inv.d e.dst) := by
  have enough := Nat.mul_pos pos (List.length_pos_iff.mpr inv.nonempty)
  have calls : n * inv.samples.pairs.length ≤
      max inv.edges.length (inv.samples.pairs.length * inv.horizon) := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ size) (Nat.le_max_right ..)
  obtain ⟨fuel,limit,budget,checked⟩ := inv.computed
  apply ClassEvaluation.reduce_mono (checked e hit)
  apply Nat.le_min.mpr
  refine ⟨limit,(Nat.le_div_iff_mul_le enough).mpr ?_⟩
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right fuel calls) budget

#print axioms Inventory.reduce

variable {src : ModuleSource.Source}

-- Use the request's already resolved carrier and endpoint ordinals.
def Matches (q : RefineSource.Request src) {c : Certificate q.assembly.probe}
    (inv : Inventory q.assembly c) : Prop :=
  inv.k = q.atom ∧ inv.d = q.data ∧ inv.samples = q.samples

-- The same filtered list supplies the selected slot and its annotations.
private theorem headAt_dispatch {i : ModuleClassHeads.Inventory a c} {j : Nat}
    (hit : j ∈ ((ModuleClassHeads.heads i (scope c k) k).filterMap (choose dict)).map Entry.label) :
    ∃ h, ModuleClassHeads.dispatch i (scope c k) k j = some h ∧
      h.term = headAt ((ModuleClassHeads.heads i (scope c k) k).filterMap (choose dict)) j ∧
      h.ty = .arr .one (stateTy k) (stateTy k) := by
  obtain ⟨y,origin,rfl,term⟩ := headAt_origin hit
  obtain ⟨h,member,selected⟩ := List.mem_filterMap.mp origin
  rw [← term]
  unfold choose at selected
  split at selected <;> try contradiction
  rename_i dom b _ _ _ shape
  dsimp only at selected
  split at selected <;> try contradiction
  rename_i enabled
  cases selected
  refine ⟨h,ModuleClassHeads.dispatch_of_heads (dom:=dom) (b:=b) (d:=dict) member enabled.1 ?_,
    rfl,enabled.2.1⟩
  dsimp only
  conv => lhs; rw [shape,enabled.2.2.2.1,enabled.2.2.2.2.1,enabled.2.2.2.2.2]
  rfl

variable {q : RefineSource.Request src}

private def Sourced (q : RefineSource.Request src) {c : Certificate q.assembly.probe}
    (inv : Inventory q.assembly c) : Prop :=
  ∀ {i : ModuleClassHeads.Inventory q.assembly c} {e : Edge},
    ModuleClassHeads.inventory q.assembly c = some i → e ∈ inv.edges →
    ∃ h, ModuleClassHeads.dispatch i (scope c inv.k) inv.k e.label = some h ∧
      h.term = inv.head e.label ∧ h.ty = .arr .one (stateTy inv.k) (stateTy inv.k)

-- Both policies reuse the same measured rows. The closure checks the
-- saturated horizon and its charge without replaying any reduction.
structure Builder (q : RefineSource.Request src) (c : Certificate q.assembly.probe) where
  private get : (policy : Policy) → Option {inv : Inventory q.assembly c //
    inv.policy = policy ∧ Matches q inv ∧ Sourced q inv}

def Builder.select {c : Certificate q.assembly.probe} (b : Builder q c)
    (policy : Policy) : Option (Inventory q.assembly c) := (b.get policy).map Subtype.val

theorem chosen {c : Certificate q.assembly.probe} {b : Builder q c}
    {policy : Policy} {inv : Inventory q.assembly c} (ok : b.select policy = some inv) :
    inv.policy = policy := by
  obtain ⟨row,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact row.property.1

def prepare (q : RefineSource.Request src) (c : Certificate q.assembly.probe) :
    Option (Builder q c) := do
  let k := q.atom
  let d := q.data
  let n := d.ctors.length
  let ⟨inv,available⟩ ← (ModuleClassHeads.inventory q.assembly c).attach
  let s := scope c k
  guard (ModuleClassHeads.cost inv s k ≤ 16384)
  let (dict,_) ← c.registration.instances.lookup k
  let entries := (ModuleClassHeads.heads inv s k).filterMap (choose dict)
  let labels := entries.map Entry.label
  let count := n * labels.length
  if valid : labels ≠ [] ∧ (n+2)*(n+1) + n*count + 2*n ≤ 4096 ∧
      normal c.target = .arr .one (stateTy k) (stateTy k) ∧
      (∀ ctor ∈ d.ctors, ctor.1 ∈ q.assembly.visible) then
    let keys := pairs n labels
    let p := ClassEvaluation.environment c.registration
    let rows ← keys.mapM (evaluate p d k dict (fuelPerAction count))
    let edges := rows.map Row.edge
    let actual := edges.map fun e => (e.src,e.label)
    if checked : actual = keys ∧ actual.Nodup then
      have membership {e : Edge} (hit : e ∈ edges) : e.label ∈ labels := by
        have key : (e.src,e.label) ∈ actual := List.mem_map_of_mem hit
        rw [checked.1] at key
        obtain ⟨_,_,found⟩ := List.mem_flatMap.mp key
        obtain ⟨label,mem,eq⟩ := List.mem_map.mp found
        exact (Prod.mk.inj eq).2 ▸ mem
      return ⟨fun policy => do
        let ⟨h,capped⟩ ← (policy.bounded 4096 n q.samples.pairs).attach
        have safety := Policy.bounded_iff.mp capped
        guard (policy = .original ∨ ObservationHorizon.bounded 4096 n q.samples.pairs ≠ some h)
        let calls := max edges.length (q.samples.pairs.length * h)
        let fuel := fuelPerAction calls
        if affordable : rows.all (fun row => decide (row.used ≤ fuel)) then
          let result : Inventory q.assembly c := {
            k,dict,d,samples := q.samples,policy,labels,edges,head := headAt entries
            goal := valid.2.2.1,source := q.declared,carrier := q.head,simple := q.simple
            visible := fun ctor mem => ⟨q.nullary ctor mem,valid.2.2.2 ctor mem⟩
            limits := q.bounds
            active := valid.1,keys := checked.1,distinct := checked.2
            admitted := fun _ hit => headAt_valid (membership hit)
            bounds := by
              intro e hit
              obtain ⟨r,_,rfl⟩ := List.mem_map.mp hit
              exact r.bounds
            size := valid.2.1
            capped := safety.2.1
            computed := by
              refine ⟨fuel,(fuel_budget calls).1,?_,?_⟩
              · rw [← safety.2.2]
                exact (fuel_budget calls).2
              intro e hit
              obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
              exact (r.result fuel).mpr (of_decide_eq_true (List.all_eq_true.mp affordable r mem))
          }
          return ⟨result,rfl,⟨rfl,rfl,rfl⟩,by
            intro i e seen hit
            cases Option.some.inj (seen.symm.trans available)
            exact headAt_dispatch (membership hit)⟩
        failure⟩
  failure

def build (q : RefineSource.Request src) (c : Certificate q.assembly.probe)
    (policy : Policy := .original) : Option (Inventory q.assembly c) :=
  (prepare q c).bind fun b => b.select policy

theorem selection {c : Certificate q.assembly.probe} {b : Builder q c}
    {policy : Policy} {inv : Inventory q.assembly c}
    (ready : prepare q c = some b) (ok : b.select policy = some inv) :
    build q c inv.policy = some inv := by
  rw [chosen ok]
  simp [build,ready,ok]

private theorem origin {c : Certificate q.assembly.probe} {policy : Policy}
    {inv : Inventory q.assembly c} (ok : build q c policy = some inv) :
    inv.policy = policy ∧ Matches q inv ∧ Sourced q inv := by
  obtain ⟨b,_,selected⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp selected
  exact v.property

theorem build_ok {c : Certificate q.assembly.probe} {policy : Policy}
    {inv : Inventory q.assembly c} (ok : build q c policy = some inv) :
    inv.k = q.atom ∧ inv.d = q.data ∧ inv.samples = q.samples :=
  (origin ok).2.1

theorem Inventory.dispatch {c : Certificate q.assembly.probe} (inv : Inventory q.assembly c)
    {i : ModuleClassHeads.Inventory q.assembly c} {e : Edge}
    (built : build q c inv.policy = some inv) (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (hit : e ∈ inv.edges) :
    ∃ h, ModuleClassHeads.dispatch i (scope c inv.k) inv.k e.label = some h ∧
      h.term = inv.head e.label ∧ h.ty = .arr .one (stateTy inv.k) (stateTy inv.k) :=
  (origin built).2.2 seen hit

#print axioms chosen
#print axioms selection

theorem Inventory.closedDispatch {c : Certificate q.assembly.probe} (inv : Inventory q.assembly c)
    {i : ModuleClassHeads.Inventory q.assembly c} {e : Edge}
    (built : build q c inv.policy = some inv) (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (hit : e ∈ inv.edges) :
    ∃ h, ModuleClassHeads.dispatch i (outer c) inv.k e.label = some h ∧
      h.term = inv.closedHead e.label ∧ h.ty = .arr .one (stateTy inv.k) (stateTy inv.k) := by
  obtain ⟨h,read,term,ty⟩ := inv.dispatch built seen hit
  obtain ⟨dom,b,shape⟩ := inv.shape hit
  have lowered : inv.closedHead e.label =
      .app .many dom (.atTy b (stateTy inv.k) (.localVar e.label)) (.localVar inv.dict) := by
    simp [closedHead,shape]
  have valid := inv.closedTyped hit
  rw [lowered,← ty] at valid
  rw [lowered,← ty]
  exact ModuleClassHeads.dispatch_outer (d:=inv.dict) (dom:=dom) (b:=b)
    read (term.trans shape) valid

#print axioms Inventory.dispatch
#print axioms Inventory.closedDispatch

#print axioms command_iff
#print axioms state_iff
#print axioms build
#print axioms build_ok
#print axioms Inventory.call
#print axioms Inventory.closedShape
#print axioms Inventory.closedLegal
#print axioms Inventory.closedTyped
#print axioms Inventory.step
#print axioms Inventory.total
#print axioms Inventory.deterministic
#print axioms Inventory.constructorAt
end No.ModuleClassTransitions
