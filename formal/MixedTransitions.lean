import SortReach
import SortTrim
import MixedSource
import GroupedActions
import SyncPath
import ObservationBound

/- A label identifies one registered linear operation at one visible
   carrier. Its transitions exist only on constructors of its domain.
   The shared path tape consumes the dense state numbers below. -/
namespace No.MixedTransitions
set_option autoImplicit false
open EventText (objectKey DataBlock Form)
open EventText.ModuleSource (Source)
open EventText.ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate)
open ModuleGroupedPlan (Specialized Access)
open MixedSource (Request)
open ModuleClassPath (erase)
open ModuleClassTransitions (stateTy fuelPerAction)
open GroupedActions (Authorized action)
open ClassDispatch.Catalog (distinct distinct_iff slotIndex)
open Index (Proof Ty normal)
open UnitFlow (Edge)
open Explicit (Raw)

variable {src : Source} {q : Request src} {a : Assembly} {c : Certificate q.assembly}

structure Enum (a : Assembly) where
  data : DataBlock
  atom : Nat
  declared : data ∈ a.bundle.header.data
  head : data.head = .atom atom
  live : data.ctors ≠ []
  simple : data.params = []
  seen : data.name ∈ a.visible
  visible : ∀ ctor ∈ data.ctors, ctor.2 = .atom atom ∧ ctor.1 ∈ a.visible

private def enums (a : Assembly) : List (Enum a) :=
  let seen := Std.HashSet.ofList a.visible
  a.bundle.header.data.attach.filterMap fun ⟨d,mem⟩ => do
    let .atom k := d.head | failure
    if ok : d.ctors ≠ [] ∧ d.head = .atom k ∧ d.params = [] ∧ seen.contains d.name ∧
        d.ctors.all (fun ctor => ctor.2 == .atom k && seen.contains ctor.1) then
      return ⟨d,k,mem,ok.2.1,ok.1,ok.2.2.1,by simpa [seen,Std.HashSet.contains_ofList] using ok.2.2.2.1,
        by simpa [seen,List.all_eq_true,Std.HashSet.contains_ofList] using ok.2.2.2.2⟩
    failure

abbrev Cell := Nat × Nat

def Enum.cells (d : Enum a) : List Cell :=
  (List.range d.data.ctors.length).map (fun i => (d.atom,objectKey (d.data.first+i)))

structure Space (a : Assembly) where
  blocks : List (Enum a)
  cells : Array Cell
  exact : cells.toList = blocks.flatMap Enum.cells
  sorts : (blocks.map Enum.atom).Nodup
  names : (cells.toList.map Prod.snd).Nodup

def Space.n (s : Space a) := s.cells.size
def Space.widths (s : Space a) := s.blocks.map (fun d => d.data.ctors.length)
def Space.atKey (s : Space a) (i : Nat) := s.cells[i]?.getD (0,0)
def Space.sortOf (s : Space a) (i : Nat) := (s.atKey i).1
def Space.key (s : Space a) (i : Nat) := (s.atKey i).2
def Space.state (s : Space a) (i : Nat) := Raw.atom (s.key i)

theorem Space.size (s : Space a) : s.widths.sum = s.n := by
  rw [Space.n,← Array.length_toList,s.exact,List.length_flatMap]
  simp [Space.widths,Enum.cells]

private def layout (bs : List (Enum a)) : Option {s : Space a // s.blocks = bs} := do
  let cells := bs.flatMap Enum.cells
  if ok : distinct (bs.map Enum.atom) ∧ distinct (cells.map Prod.snd) then
    return ⟨⟨bs,cells.toArray,by simp [cells],(distinct_iff _).mp ok.1,
      by simpa using (distinct_iff _).mp ok.2⟩,rfl⟩
  failure

def space (a : Assembly) := (layout (enums a)).map Subtype.val

def outer (c : Certificate a) :=
  PlanTree.outer (c.declarations.map normal) a.bundle.header.objects.length

def scope (q : Request src) (c : Certificate q.assembly) := (outer c).obj (stateTy q.input.atom)

-- A specialization is identified by the declaration slot and actual
-- carrier, even when another action has exactly the same table.
def code (width n : Nat) (f : Proof) : Option Nat := do
  let (j,[k],_) ← ClassDispatch.trace f | failure
  guard (n ≤ j ∧ k < width)
  return (j-n)*width + k

def width (a : Assembly) := a.bundle.header.atoms.length

structure Label (q : Request src) (c : Certificate q.assembly) where
  id : Nat
  dom : Nat
  cod : Nat
  opened : Proof
  closed : Proof
  domain : dom ∈ (enums q.assembly).map Enum.atom
  inside : Authorized q.assembly c 1 dom cod opened
  outside : Authorized q.assembly c 0 dom cod closed
  body : PlanTree.Result (scope q c) (action dom cod) opened ⟨0,0⟩
  bare : PlanTree.Complete (outer c) (action dom cod) closed
  same : erase 1 opened = erase 0 closed
  openAt : code (width q.assembly) 1 opened = some id
  closedAt : code (width q.assembly) 0 closed = some id

def Label.raw (l : Label q c) := erase 0 l.closed

private theorem authorized {a : Assembly} {c : Certificate a} {n x y}
    (d : Specialized a c n) (eq : d.ty = action x y) :
    Authorized a c n x y d.term := by
  refine ⟨d.call,⟨d,eq,rfl⟩,?_⟩
  obtain ⟨_,_,_,call⟩ := d.call
  obtain ⟨s,direct⟩ := call.direct
  exact GroupedActions.closed (ClassDispatch.trace_iff.mp call.trace) (Nat.le_add_right ..)
    (fun _ mem => (s.allowed_iff.mp direct _ mem).1)

private def verify (s : PlanTree.Scope) (ty : Ty) (f : Proof) :
    Option (PLift (PlanTree.Result s ty f ⟨0,0⟩)) := do
  let ⟨use,ok⟩ ← ModuleClassHeads.checked s ty f
  if empty : use = ⟨0,0⟩ then return ⟨empty ▸ ok⟩
  failure

-- Once a visible linear arrow between enumerations has been found,
-- any failed typing, position or budget check aborts the inventory.
private def candidate (q : Request src) (c : Certificate q.assembly)
    (s t : PlanTree.Scope) (isOuter : s = outer c) (isInner : t = scope q c)
    (idx : Access q.assembly c) (known : Std.HashSet Nat)
    (aligned : known = Std.HashSet.ofList ((enums q.assembly).map Enum.atom)) (j k : Nat) :
    Option (Option (Label q c)) := do
  let some x := idx.dispatch 0 j k | return none
  let .arr .one (.base (.atom i)) (.base (.atom o)) := x.ty | return none
  let some ⟨_,live⟩ := (guard (known.contains i && known.contains o) : Option Unit).attach | return none
  let z ← idx.dispatch 1 j k
  let id := j * width q.assembly + k
  let ty := action i o
  let ⟨checked⟩ ← verify s ty x.term
  let ⟨typed⟩ ← verify t ty z.term
  if good : z.ty = ty ∧ x.ty = ty ∧ erase 1 z.term = erase 0 x.term ∧
      code (width q.assembly) 1 z.term = some id ∧ code (width q.assembly) 0 x.term = some id then
    return some ⟨id,i,o,z.term,x.term,by
      simp only [guard,Bool.and_eq_true,aligned,Std.HashSet.contains_ofList,List.contains_iff_mem] at live
      split at live <;> try contradiction
      rename_i knownSorts
      exact knownSorts.1,authorized z good.1,authorized x good.2.1,
      isInner ▸ typed,by subst s; exact checked,good.2.2.1,good.2.2.2.1,good.2.2.2.2⟩
  failure

def labels (q : Request src) (c : Certificate q.assembly) (s : Space q.assembly)
    (aligned : s.blocks = enums q.assembly) :
    Option (List (Label q c)) := do
  let a := q.assembly
  let fs := a.bundle.functions
  let work := (fs.map fun f => 1 + f.keys.length).sum
  guard (1 + c.declarations.length + a.providers.length + width a * (1 + work) ≤ 16384)
  let idx := ModuleGroupedPlan.access a c
  let known := Std.HashSet.ofList (s.blocks.map Enum.atom)
  let bare := outer c
  let inner := bare.obj (stateTy q.input.atom)
  let mut res := []
  for f in fs do
    for k in [:width a] do
      if let some v ← candidate q c bare inner rfl rfl idx known (by rw [← aligned]) f.slot k then
        res := v :: res
  return res.reverse

structure Table (q : Request src) (c : Certificate q.assembly) where
  ids : List Nat
  get : Nat → Label q c
  unique : ids.Nodup
  named : ∀ j ∈ ids, (get j).id = j

def table (xs : List (Label q c)) : Option (Table q c) := do
  let first::_ := xs | failure
  let ids := xs.map Label.id
  let index := slotIndex (xs.map fun l => (l.id,l))
  let get := fun (j : Nat) => index[j]?.getD first
  if ok : distinct ids ∧ ids.all (fun j => (get j).id == j) then
    return ⟨ids,get,(distinct_iff _).mp ok.1,by simpa [List.all_eq_true] using ok.2⟩
  failure

#print axioms labels
#print axioms table

def Space.rawPair (s : Space a) (p : Nat × Nat) := (s.key p.1,s.key p.2)

def Endpoints (q : Request src) (s : Space q.assembly) (p : Nat × Nat) :=
  p.1 < s.n ∧ p.2 < s.n ∧ s.sortOf p.1 = q.input.atom ∧ s.sortOf p.2 = q.output.atom

instance {q : Request src} {s : Space q.assembly} {p} : Decidable (Endpoints q s p) := by
  unfold Endpoints
  infer_instance

-- Each data block contributes one contiguous group of dense states.
-- Pair only actual domain states with each label.
def sources (s : Space a) :=
  s.cells.toList.zipIdx.groupByKey (fun v => v.1.1)

def required (s : Space q.assembly) (t : Table q c) :=
  let domains := sources s
  t.ids.flatMap fun j =>
    (domains[(t.get j).dom]?.getD []).map (fun v => (v.2,j))

def applications (s : Space q.assembly) (t : Table q c) :=
  let domains := sources s
  (t.ids.map fun j => (domains[(t.get j).dom]?.getD []).length).sum

theorem applications_eq (s : Space q.assembly) (t : Table q c) :
    applications s t = (required s t).length := by
  simp [applications,required,List.length_flatMap]

abbrev Points := List (Nat × Nat)

def Sorted (s : Space q.assembly) (t : Table q c) (e : Edge) :=
  e.src < s.n ∧ e.dst < s.n ∧
  s.sortOf e.src = (t.get e.label).dom ∧ s.sortOf e.dst = (t.get e.label).cod

instance {s : Space q.assembly} {t : Table q c} {e} : Decidable (Sorted s t e) := by
  unfold Sorted
  infer_instance

def Input (s : Space q.assembly) (t : Table q c) (e : Edge) :=
  Raw.app (t.get e.label).raw (s.state e.src)

-- Every selected label has a nonempty domain, hence at least one
-- transition. Count these actual source lists before allocating edges.
theorem actions_le (s : Space q.assembly) (t : Table q c)
    (known : ∀ j ∈ t.ids, (t.get j).dom ∈ s.blocks.map Enum.atom) :
    t.ids.length ≤ applications s t := by
  have one (j : Nat) (mem : j ∈ t.ids) : 0 < ((sources s)[(t.get j).dom]?.getD []).length := by
    unfold sources
    rw [Grouped.lookup]
    have found := known j mem
    obtain ⟨d,row,tag⟩ := List.mem_map.mp found
    obtain ⟨cell,mem⟩ := List.exists_mem_of_ne_nil d.cells (by
      simp [Enum.cells,d.live])
    have present : cell ∈ s.cells.toList := by
      rw [s.exact]; exact List.mem_flatMap.mpr ⟨d,row,mem⟩
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp present
    have tagEq : cell.1 = (t.get j).dom := by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact tag
    exact List.length_pos_of_mem (a:=(cell,i)) (List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr pos,beq_iff_eq.mpr tagEq⟩)
  unfold applications
  clear known
  generalize t.ids = ids at one ⊢
  induction ids with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm ..)) (Nat.add_le_add
      (one j List.mem_cons_self) (ih fun i mem => one i (List.mem_cons_of_mem _ mem)))

private theorem lanes (ps : Points) : (Std.HashSet.ofList ps).size = ps.eraseDups.length := by
  have same : Std.HashSet.Equiv (Std.HashSet.ofList ps) (Std.HashSet.ofList ps.eraseDups) :=
    Std.HashSet.Equiv.of_forall_mem_iff (by
      intro x
      simp [Std.HashSet.mem_ofList,Permutation.mem_eraseDups])
  exact same.size_eq.trans (Std.HashSet.size_ofList
    ((Permutation.nodup_eraseDups ps).imp fun ne => beq_eq_false_iff_ne.mpr ne))

private def Fits (n h p e m : Nat) :=
  if p ≤ 1 then (h+2)*(n+1) + h*e + 2*h ≤ 4096
  else SyncPath.capacity n h p e m ≤ 4096

private instance {n h p e m} : Decidable (Fits n h p e m) := by unfold Fits; infer_instance

private theorem probes {n h p e m} (pos : 0 < h) (labels : m ≤ e) (fit : Fits n h p e m) :
    (h+1)*m*(p+1) ≤ 16384 := by
  have bound : max 1 p * (h*e) ≤ 4096 := by
    unfold Fits at fit
    split at fit
    · rw [Nat.max_eq_left (by omega),Nat.one_mul]
      omega
    · rw [Nat.max_eq_right (by omega)]
      exact Nat.le_trans (Nat.mul_le_mul_left p (by omega : h*e ≤ (h+2)*(n+1)+h*e+2*h))
        (by unfold SyncPath.capacity at fit; omega)
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega : h+1 ≤ 2*h) labels)
    (by omega : p+1 ≤ 2*max 1 p)) ?_
  rw [show 2*h*e*(2*max 1 p) = 4*(max 1 p*(h*e)) by rw [show 4 = (2:Nat)*2 by rfl]; ac_rfl]
  omega

def Table.dom (t : Table q c) (j : Nat) := (t.get j).dom
def Table.cod (t : Table q c) (j : Nat) := (t.get j).cod

structure Restriction (original kept : Table q c) : Prop where
  ids : kept.ids.Sublist original.ids
  get : kept.get = original.get
  path : ∀ xs, SortTrim.Path kept.ids kept.dom kept.cod q.input.atom xs q.output.atom ↔
    SortTrim.Path original.ids original.dom original.cod q.input.atom xs q.output.atom

structure Layout (q : Request src) (c : Certificate q.assembly) where
  space : Space q.assembly
  table : Table q c
  points : Points
  position : Nat → Option Nat
  goal : normal c.target = action q.input.atom q.output.atom
  mapped : points.map space.rawPair = q.keys.pairs
  endpoints : ∀ p ∈ points, Endpoints q space p
  domains : ∀ j ∈ table.ids, table.dom j ∈ space.blocks.map Enum.atom

-- A layout never changes the source. Rebuild only the dense ordinal
-- index and resolve the same constructor keys in their original order.
private def place (q : Request src) (c : Certificate q.assembly) (s : Space q.assembly)
    (t : Table q c) (known : ∀ j ∈ t.ids, t.dom j ∈ s.blocks.map Enum.atom) :
    Option (Layout q c) := do
  let slots := slotIndex (s.cells.toList.zipIdx.map fun p => (p.1.2,p.2))
  let pos := fun k => slots[k]?
  let ps ← q.keys.pairs.mapM fun pair => do return (← pos pair.1,← pos pair.2)
  if points : ps.map s.rawPair = q.keys.pairs ∧ ps.all (fun p => decide (Endpoints q s p)) ∧
      normal c.target = action q.input.atom q.output.atom then
    return ⟨s,t,ps,pos,points.2.2,points.1,by simpa [List.all_eq_true] using points.2.1,known⟩
  failure

def initial (q : Request src) (c : Certificate q.assembly) : Option (Layout q c) := do
  let ⟨s,all⟩ ← layout (enums q.assembly)
  let t ← table (← labels q c s all)
  place q c s t (fun j _ => by rw [all]; exact (t.get j).domain)

-- Count the outgoing additions from source keys before reducing any
-- edge. The destination additions can only increase the final size.
def minimum (n h p labels : Nat) (keys : List (Nat × Nat)) :=
  let sums := UnitFlow.cost (UnitFlow.rows (n+1) (keys.map Prod.fst))
  p * ((h+2)*(n+1) + h*(keys.length + 2 + sums)) +
    (if p ≤ 1 then 0 else h * labels) + 2

private theorem lanes_min {n h rows points i ls}
    (built : SyncPath.buildLanes n h rows points i = some ls) :
    points.length * ((h+2)*(n+1) + h*(rows.length + 2 +
      UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.src)))) ≤
      (SyncPath.slots ls).length := by
  induction points generalizing i ls with
  | nil => simp
  | cons pt rest ih =>
    rw [SyncPath.buildLanes] at built
    obtain ⟨l,head,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨ls,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add (PathTape.lowerLane head) (ih tail))
      (by simp [SyncPath.slots])

theorem minimum_le {n h points rows labels form}
    (built : SyncPath.buildForm n h points rows labels 0 = some form) :
    minimum n h points.eraseDups.length labels.length (rows.map (fun e => (e.src,e.label))) ≤
      form.slots.length := by
  unfold minimum
  simp only [List.map_map,Function.comp_def,List.length_map]
  rcases SyncPath.built built with ⟨pt,one,rfl,single⟩|⟨two,_,_,l,ls,b,lanes,marked,rfl,_⟩
  · simpa only [one,List.length_cons,List.length_nil,Nat.zero_add,Nat.le_refl,ite_true,
      Nat.one_mul,Nat.add_zero] using PathTape.lowerForm single
  have heads := lanes_min lanes
  have banks := (Marginal.emitted marked).2.1
  have count : (SyncPath.banks h labels (l::ls)).length = h * labels.length := by
    simp [SyncPath.banks,List.length_flatMap,List.map_const']
  have shared : h * labels.length ≤ b.slots.length := by omega
  rw [if_neg (by omega)]
  simpa only [SyncPath.finish,SyncPath.bundle,PathTape.form,List.length_append,
    List.length_cons,List.length_nil] using Nat.add_le_add_right (Nat.add_le_add heads shared) 2

#print axioms minimum_le

structure Budget (m : Layout q c) where
  horizon : Nat
  count : Nat
  lanes : Nat
  bounded : ObservationHorizon.boundedSorted 4096 m.space.widths m.points = some horizon
  extent : count = applications m.space m.table
  shared : lanes = m.points.eraseDups.length
  fits : Fits m.space.n horizon lanes count m.table.ids.length
  keys : List (Nat × Nat)
  ordered : keys = required m.space m.table

def budget (m : Layout q c) : Option (Budget m) := do
  let ⟨h,bounded⟩ ← (ObservationHorizon.boundedSorted 4096 m.space.widths m.points).attach
  let count := applications m.space m.table
  let p := (Std.HashSet.ofList m.points).size
  if ok : count ≤ 4096 ∧ Fits m.space.n h p count m.table.ids.length then
    return ⟨h,count,p,bounded,rfl,lanes _,ok.2,required m.space m.table,rfl⟩
  failure


-- The two final tags and packed source are independent of the graph.
-- Zero reserve is the previous, unframed admission policy.
def Budget.fitsFrame {m : Layout q c} (b : Budget m) (reserve : Nat) : Bool :=
  reserve == 0 ||
    decide (minimum m.space.n b.horizon b.lanes m.table.ids.length b.keys + reserve ≤ 4096)

def Room (m : Layout q c) (reserve : Nat) :=
  ∃ b, budget m = some b ∧ b.fitsFrame reserve

def Oversized (m : Layout q c) :=
  let h := ObservationHorizon.sortedTight m.space.widths m.points
  let e := applications m.space m.table
  m.space.n > 4096 ∨ h > 4096 ∨ e > 4096 ∨
    ¬Fits m.space.n h m.points.eraseDups.length e m.table.ids.length

theorem budget_none {m : Layout q c} (miss : budget m = none) : Oversized m := by
  unfold Oversized
  dsimp only
  cases bound : ObservationHorizon.boundedSorted 4096 m.space.widths m.points with
  | none =>
    have no : ¬ (m.space.widths.sum ≤ 4096 ∧
        ObservationHorizon.sortedTight m.space.widths m.points ≤ 4096) := by
      rintro ⟨n,h⟩
      have hit := ObservationHorizon.boundedSorted_iff.mpr ⟨n,h,rfl⟩
      rw [bound] at hit
      contradiction
    rw [m.space.size] at no
    omega
  | some h =>
    rw [budget,Option.attach_eq_some _ ⟨h,bound⟩] at miss
    simp only [Option.bind_eq_bind,Option.bind_some] at miss
    split at miss <;> try contradiction
    rename_i bad
    rw [lanes,(ObservationHorizon.boundedSorted_iff.mp bound).2.2] at bad
    by_cases ok : 4096 < applications m.space m.table
    · exact .inr (.inr (.inl ok))
    exact .inr (.inr (.inr fun fit => bad ⟨Nat.le_of_not_gt ok,fit⟩))
-- One arc per original ID, including parallel actions. The two
-- traversals use the source order and its reverse adjacency.
def Table.arcs (t : Table q c) := t.ids.map fun j => (t.dom j,t.cod j)
def Table.backward (t : Table q c) := t.ids.map fun j => (t.cod j,t.dom j)

abbrev Forward (t : Table q c) := SortReach.Closure t.arcs q.input.atom
abbrev Backward (t : Table q c) := SortReach.Closure t.backward q.output.atom

theorem metered (t : Table q c) (f : Forward t) (r : Backward t) :
    f.visits + r.visits ≤ 2 * t.ids.length := by
  simpa [Table.arcs,Table.backward,Nat.two_mul] using Nat.add_le_add f.work r.work

theorem closed (t : Table q c) (f : Forward t) (r : Backward t) :
    SortTrim.Closed t.ids t.dom t.cod q.input.atom q.output.atom f.seen r.seen := by
  refine ⟨(f.exact _).mpr .refl,(r.exact _).mpr .refl,?_,?_⟩
  · intro j mem known
    exact (f.exact _).mpr (.step ((f.exact _).mp known) (List.mem_map_of_mem mem))
  · intro j mem known
    exact (r.exact _).mpr (.step ((r.exact _).mp known) (List.mem_map_of_mem mem))

def Filtered (m : Layout q c) (s : Space q.assembly) (t : Table q c) :=
  ∃ (f : Forward m.table) (r : Backward m.table),
    s.blocks = m.space.blocks.filter (fun d => SortTrim.retain f.seen r.seen
      q.input.atom q.output.atom d.atom) ∧
    t.ids = m.table.ids.filter (SortTrim.keep f.seen r.seen m.table.dom m.table.cod)


def Trimmed (m : Layout q c) (s : Space q.assembly) (t : Table q c) :=
  Oversized m ∧ Filtered m s t

structure Selection (m : Layout q c) where
  full : Bool
  active : Layout q c
  priced : Budget active
  kept : Restriction m.table active.table
  ordered : active.space.blocks.Sublist m.space.blocks
  cause : (active = m ∧ (budget m).isSome) ∨ Filtered m active.space active.table

-- Keep the original order and lookup function. In particular the
-- assigned IDs, declaration slots and dictionary order cannot change.
private def trim (m : Layout q c)
    (front : Forward m.table) (back : Backward m.table) : Option (Selection m) := do
  let f := front.seen
  let r := back.seen
  have closed := closed m.table front back
  let keep := SortTrim.keep f r m.table.dom m.table.cod
  let live := SortTrim.retain f r q.input.atom q.output.atom
  let ⟨s,filtered⟩ ← layout (m.space.blocks.filter fun d => live d.atom)
  let t : Table q c := ⟨m.table.ids.filter keep,m.table.get,m.table.unique.filter keep,
    fun j h => m.table.named j (List.mem_filter.mp h).1⟩
  have domains : ∀ j ∈ t.ids, t.dom j ∈ s.blocks.map Enum.atom := by
    intro j hit
    have valid := m.domains j (List.mem_filter.mp hit).1
    obtain ⟨d,mem,same⟩ := List.mem_map.mp valid
    rw [filtered]
    exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨mem,same.symm ▸ (closed.ends hit).1⟩,same⟩
  let ⟨picked,placed⟩ ← (place q c s t domains).attach
  let price ← budget picked
  have actual : picked.space = s ∧ picked.table = t := by
    simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at placed
    obtain ⟨_,_,placed⟩ := placed
    split at placed <;> try contradiction
    cases placed
    exact ⟨rfl,rfl⟩
  have kept : Restriction m.table picked.table := by
    rw [actual.2]
    exact ⟨List.filter_sublist,rfl,closed.path⟩
  return ⟨false,picked,price,kept,by rw [actual.1,filtered]; exact List.filter_sublist,
    .inr ⟨front,back,actual.1 ▸ filtered,by rw [actual.2]⟩⟩

private def unchanged (m : Layout q c) (p : Budget m) (ok : budget m = some p) : Selection m :=
  ⟨true,m,p,⟨.refl _,rfl,fun _ => Iff.rfl⟩,.refl _,.inl ⟨rfl,Option.isSome_of_eq_some ok⟩⟩

private def compact (allow : Bool) (m : Layout q c) (reserve : Nat) : Option (Selection m) := do
  guard allow
  let f := SortReach.close m.table.arcs q.input.atom
  let r := SortReach.close m.table.backward q.output.atom
  let out ← trim m f r
  guard (out.priced.fitsFrame reserve)
  return out

-- Only a structural shortfall can reach compact. Both layouts are
-- priced before any transition is evaluated.
private def select (allow : Bool) (m : Layout q c) (reserve : Nat := 0) : Option (Selection m) :=
  match priced : budget m with
  | some p => if p.fitsFrame reserve then some (unchanged m p priced)
              else compact allow m reserve
  | none => compact allow m reserve

structure Inventory (q : Request src) (c : Certificate q.assembly) where
  space : Space q.assembly
  table : Table q c
  original : Table q c
  kept : Restriction original table
  points : Points
  horizon : Nat
  edges : List Edge
  goal : normal c.target = action q.input.atom q.output.atom
  mapped : points.map space.rawPair = q.keys.pairs
  endpoints : ∀ p ∈ points, Endpoints q space p
  affordable : (horizon+1) * table.ids.length * (points.eraseDups.length+1) ≤ 16384
  bounded : ObservationHorizon.boundedSorted 4096 space.widths points = some horizon
  keys : edges.map (fun e => (e.src,e.label)) = required space table
  distinct : (edges.map (fun e => (e.src,e.label))).Nodup
  sorted : ∀ e ∈ edges, Sorted space table e
  computed : ∀ e ∈ edges, ClassEvaluation.reduce (ClassEvaluation.Grouped.environment q.assembly.bundle)
    (fuelPerAction (max edges.length (points.length * horizon))) (Input space table e) =
      some (space.state e.dst)

namespace Inventory
variable (inv : Inventory q c)

theorem nonempty : inv.points ≠ [] := by
  intro no
  exact q.keys.pairs_ne_nil (by rw [← inv.mapped,no]; rfl)

theorem label {e : Edge} (hit : e ∈ inv.edges) : e.label ∈ inv.table.ids := by
  have key : (e.src,e.label) ∈ inv.edges.map (fun x => (x.src,x.label)) := List.mem_map_of_mem hit
  rw [inv.keys,required] at key
  obtain ⟨j,seen,inside⟩ := List.mem_flatMap.mp key
  obtain ⟨_,_,eq⟩ := List.mem_map.mp inside
  exact (Prod.mk.inj eq).2 ▸ seen

theorem named {e : Edge} (hit : e ∈ inv.edges) :
    (inv.table.get e.label).id = e.label := inv.table.named _ (inv.label hit)
end Inventory

abbrev Env (q : Request src) := ClassEvaluation.Grouped.environment q.assembly.bundle

private structure Row (s : Space q.assembly) (t : Table q c)
    (env : Eliminators.Prefix) (fuel : Nat) where
  edge : Edge
  sorted : Sorted s t edge
  done : ClassEvaluation.reduce env fuel (Input s t edge) = some (s.state edge.dst)

private def evaluate (s : Space q.assembly) (t : Table q c)
    (env : Eliminators.Prefix) (fuel : Nat) (position : Nat → Option Nat)
    (key : Nat × Nat) : Option (Row s t env fuel) := do
  let source := Raw.app (t.get key.2).raw (s.state key.1)
  let ⟨v,reduced⟩ ← (ClassEvaluation.reduce env fuel source).attach
  let .atom k := v | failure
  let dst ← position k
  let edge : Edge := ⟨key.2,key.1,dst⟩
  if ok : Sorted s t edge ∧ Raw.atom k = s.state dst then
    return ⟨edge,ok.1,reduced.trans (congrArg some ok.2)⟩
  failure

-- Dense state ordinals may change. Index evaluated edges by original
-- label and source constructor, retaining actual edge membership.
private abbrev allowance (old : Inventory q c) :=
  fuelPerAction (max old.edges.length (old.points.length * old.horizon))

private structure Cache (old : Inventory q c) where
  fuel : Nat
  exact : fuel = allowance old
  index : Std.HashMap (Nat × Nat) {e // e ∈ old.edges}

private def memo (old : Inventory q c) : Cache old :=
  ⟨allowance old,rfl,Std.HashMap.ofList (old.edges.attach.map fun e =>
    ((e.val.label,old.space.key e.val.src),e))⟩

def Origin (old : Inventory q c) (s : Space q.assembly) (e : Edge) :=
  ∃ prev ∈ old.edges, prev.label = e.label ∧ old.space.key prev.src = s.key e.src ∧
    old.space.key prev.dst = s.key e.dst

private def restore (m : Layout q c) (pick : Selection m)
    (old : Inventory q c) (origin : old.original = m.table) (cache : Cache old)
    (fuel : Nat) (key : Nat × Nat) :
    Option (Row pick.active.space pick.active.table (Env q) fuel) := do
  let s := pick.active.space
  let src := s.key key.1
  let ⟨e,member⟩ ← cache.index[(key.2,src)]?
  let out := old.space.key e.dst
  let dst ← pick.active.position out
  let edge : Edge := ⟨key.2,key.1,dst⟩
  if ok : e.label = key.2 ∧ old.space.key e.src = src ∧ out = s.key dst ∧
      cache.fuel ≤ fuel ∧ Sorted s pick.active.table edge then
    return ⟨edge,ok.2.2.2.2,by
      have le : allowance old ≤ fuel := cache.exact ▸ ok.2.2.2.1
      have known := ClassEvaluation.reduce_mono (old.computed e member) le
      unfold Input Space.state at known ⊢
      rw [ok.1,ok.2.1,show old.space.key e.dst = s.key dst from ok.2.2.1,old.kept.get,origin] at known
      rw [pick.kept.get]
      exact known⟩
  failure

private def finish (m : Layout q c) (pick : Selection m)
    (env : Eliminators.Prefix) (same : env = Env q)
    (load : (fuel : Nat) → Nat × Nat → Option (Row pick.active.space pick.active.table env fuel) :=
      fun fuel => evaluate pick.active.space pick.active.table env fuel pick.active.position) :
    Option (Inventory q c) := do
  let a := pick.active
  let b := pick.priced
  let h := b.horizon
  let count := b.count
  let s := a.space
  let t := a.table
  let ⟨_,positive⟩ ← (guard (0 < h) : Option Unit).attach
  guard (0 < count ∧ (b.lanes ≤ 1 → h = s.n))
  let fuel := fuelPerAction (max count (a.points.length * h))
  guard (0 < fuel)
  let keys := b.keys
  let rows ← keys.mapM (load fuel)
  let edges := rows.map Row.edge
  let actual := edges.map fun e => (e.src,e.label)
  if good : actual = keys ∧ distinct actual then
    have len : count = edges.length :=
      b.extent.trans ((applications_eq s t).trans
        (by simpa only [actual,List.length_map] using congrArg List.length (good.1.trans b.ordered).symm))
    return ⟨s,t,m.table,pick.kept,a.points,h,edges,a.goal,a.mapped,a.endpoints,
      by
        rw [← b.shared]
        exact probes (Nat.pos_of_ne_zero (by simpa [guard] using positive)) (by rw [b.extent]; exact actions_le s t a.domains) b.fits,
      b.bounded,good.1.trans b.ordered,(distinct_iff _).mp good.2,by
        intro e hit
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hit
        exact r.sorted,by
        intro e hit
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hit
        rw [← len,← show env = ClassEvaluation.Grouped.environment q.assembly.bundle from same]
        exact r.done⟩
  failure

def build (allow : Bool) (q : Request src) (c : Certificate q.assembly)
    (env : Eliminators.Prefix) (same : env = Env q) (reserve : Nat := 0) : Option (Inventory q c) := do
  let m ← initial q c
  let chosen ← select allow m reserve
  finish m chosen env same

def prepareUsing (q : Request src) (c : Certificate q.assembly)
    (env : Eliminators.Prefix) (same : env = Env q) : Option (Inventory q c) :=
  build true q c env same

def prepare (q : Request src) (c : Certificate q.assembly) :=
  prepareUsing q c (Env q) rfl

def full (q : Request src) (c : Certificate q.assembly) :=
  build false q c (Env q) rfl

variable {inv : Inventory q c}

-- On every admitted full layout the result, including all failures
-- in reduction or table validation, is the same.
theorem stable {m : Layout q c} (first : initial q c = some m)
    (fits : (budget m).isSome) : prepare q c = full q c := by
  obtain ⟨p,ok⟩ := Option.isSome_iff_exists.mp fits
  unfold prepare prepareUsing full build
  rw [first]
  simp only [Option.bind_eq_bind,Option.bind_some,select]
  split
  · simp [Budget.fitsFrame]
  · rename_i bad; rw [ok] at bad; contradiction

private theorem full_layout (hit : full q c = some inv) :
    ∃ m, initial q c = some m ∧ (budget m).isSome ∧ inv.original = inv.table := by
  obtain ⟨m,start,chosen,ok,done⟩ :=
    (show ∃ m, initial q c = some m ∧ ∃ chosen, select false m = some chosen ∧
      finish m chosen (Env q) rfl = some inv by
      simpa only [full,build,Option.bind_eq_bind,Option.bind_eq_some_iff] using hit)
  unfold select at ok
  split at ok
  · rename_i p found
    simp only [Budget.fitsFrame,beq_self_eq_true,Bool.true_or,↓reduceIte] at ok
    cases ok
    refine ⟨m,start,Option.isSome_of_eq_some found,?_⟩
    simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
    obtain ⟨_,_,_,_,_,_,_,_,done⟩ := done
    split at done <;> try contradiction
    cases done
    rfl
  · simp [compact,guard] at ok; contradiction

theorem original_of_full (hit : full q c = some inv) : inv.original = inv.table := by
  obtain ⟨_,_,_,same⟩ := full_layout hit
  exact same

theorem full_preserved (hit : full q c = some inv) : prepare q c = some inv := by
  obtain ⟨_,start,room,_⟩ := full_layout hit
  exact (stable start room).trans hit

-- A successful extension after failure of the full route records the
-- precise structural obstruction and the original table for replay.
theorem compacted (miss : full q c = none) (hit : prepare q c = some inv) :
    ∃ m, initial q c = some m ∧ inv.original = m.table ∧
      inv.space.blocks.Sublist m.space.blocks ∧ Trimmed m inv.space inv.table := by
  obtain ⟨m,start,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨pick,_,done⟩ := Option.bind_eq_some_iff.mp rest
  rcases pick.cause with ⟨_,fits⟩ | compact
  · rw [stable start fits,miss] at hit
    contradiction
  simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,_,_,_,_,_,done⟩ := done
  split at done <;> try contradiction
  cases done
  have over : budget m = none := by
    cases found : budget m with
    | none => rfl
    | some p =>
      have hit' := (stable start (Option.isSome_of_eq_some found)).symm.trans hit
      rw [miss] at hit'; contradiction
  exact ⟨m,start,rfl,pick.ordered,budget_none over,compact⟩

-- A positive reserve prices the actual source and both public tags.
def framed (q : Request src) (c : Certificate q.assembly) (reserve : Nat) :=
  build true q c (Env q) rfl reserve

def Inventory.minimumSlots (i : Inventory q c) :=
  minimum i.space.n i.horizon i.points.eraseDups.length i.table.ids.length
    (i.edges.map fun e => (e.src,e.label))

private theorem charged {m : Layout q c} {pick : Selection m}
    (done : finish m pick (Env q) rfl = some inv) {reserve}
    (fits : inv.minimumSlots + reserve ≤ 4096) : pick.priced.fitsFrame reserve := by
  simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,_,_,_,_,_,done⟩ := done
  split at done <;> try contradiction
  rename_i good
  cases done
  simp only [Budget.fitsFrame,Bool.or_eq_true,decide_eq_true_eq]
  right
  unfold Inventory.minimumSlots at fits
  rw [pick.priced.shared]
  simpa only [good.1] using fits

private theorem reselect {m : Layout q c} {pick : Selection m} {reserve}
    (hit : select true m = some pick) (fits : pick.priced.fitsFrame reserve) :
    select true m reserve = some pick := by
  unfold select at hit ⊢
  split at hit
  · rename_i p ok
    simp only [Budget.fitsFrame,beq_self_eq_true,Bool.true_or,↓reduceIte] at hit
    cases hit
    exact if_pos fits
  · simp only [compact,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,allowed,p,trimmed,_,_,eq⟩ := hit
    cases eq
    simp [compact,trimmed,guard,fits]

theorem framed_preserved {reserve} (hit : prepare q c = some inv)
    (fits : inv.minimumSlots + reserve ≤ 4096) : framed q c reserve = some inv := by
  obtain ⟨m,start,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨pick,chosen,done⟩ := Option.bind_eq_some_iff.mp rest
  have kept := reselect chosen (charged done fits)
  simp only [framed,build,start,Option.bind_eq_bind,Option.bind_some,kept,done]


-- When the old public layout clears the new arithmetic guard, the
-- result is unchanged even for later evaluation failures.
theorem within {m : Layout q c} {reserve}
    (start : initial q c = some m) (room : Room m reserve) :
    framed q c reserve = full q c := by
  obtain ⟨p,priced,fits⟩ := room
  unfold framed full build
  rw [start]
  simp only [Option.bind_eq_bind,Option.bind_some,select]
  split
  · rename_i b same
    cases Option.some.inj (priced.symm.trans same)
    rw [if_pos fits,if_pos (by simp [Budget.fitsFrame])]
  · rename_i absent
    rw [priced] at absent
    contradiction

theorem barrier {m : Layout q c} {reserve}
    (start : initial q c = some m) (changed : framed q c reserve ≠ full q c) :
    Oversized m ∨ ∃ p, budget m = some p ∧
      4096 < minimum m.space.n p.horizon p.lanes m.table.ids.length p.keys + reserve := by
  cases priced : budget m with
  | none => exact .inl (budget_none priced)
  | some p =>
    by_cases fits : p.fitsFrame reserve = true
    · exact (changed (within start ⟨p,priced,fits⟩)).elim
    refine .inr ⟨p,rfl,Nat.lt_of_not_ge ?_⟩
    intro small
    exact fits (by simp [Budget.fitsFrame,small])


def Inventory.slots (inv : Inventory q c) :=
  SyncPath.exactSlots inv.space.n inv.horizon inv.points inv.edges inv.table.ids

private theorem source_table {m : Layout q c} {pick : Selection m}
    {env : Eliminators.Prefix} {same : env = Env q}
    (done : finish m pick env same = some inv) : inv.original = m.table := by
  simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,_,_,_,_,_,done⟩ := done
  split at done <;> try contradiction
  cases done
  rfl

-- Reuse each retained row by original label and constructor. This
-- branch has no evaluator. Only the two dense positions are new.
private def reuse (m : Layout q c) (old : Inventory q c)
    (origin : old.original = m.table) (reserve : Nat) : Option (Inventory q c) := do
  let pick ← compact true m reserve
  finish m pick (Env q) rfl (restore m pick old origin (memo old))

-- A full evaluation must succeed before its destinations can affect
-- placement. A layout already trimmed by the cheap guard is final.
def placeUsing (q : Request src) (c : Certificate q.assembly)
    (env : Eliminators.Prefix) (same : env = Env q) (reserve : Nat) :
    Option (Inventory q c) := do
  let m ← initial q c
  let pick ← select true m reserve
  let ⟨old,done⟩ ← (finish m pick env same).attach
  if pick.full && decide (4096 < old.slots + reserve) then
    reuse m old (source_table done) reserve
  else return old

def placed (q : Request src) (c : Certificate q.assembly) (reserve : Nat) :=
  placeUsing q c (Env q) rfl reserve

theorem placed_preserved {reserve} (hit : framed q c reserve = some inv)
    (fits : inv.slots + reserve ≤ 4096) : placed q c reserve = some inv := by
  obtain ⟨m,start,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨pick,chosen,done⟩ := Option.bind_eq_some_iff.mp rest
  simp only [placed,placeUsing,start,Option.bind_eq_bind,Option.bind_some,chosen]
  rw [Option.attach_eq_some _ ⟨inv,done⟩]
  simp [Nat.not_lt.mpr fits]

#print axioms placed_preserved

private theorem origin_of_restore {m : Layout q c} {pick : Selection m}
    {old : Inventory q c} {origin : old.original = m.table}
    {cache : Cache old} {fuel key result}
    (hit : restore m pick old origin cache fuel key = some result) :
    Origin old pick.active.space result.edge := by
  simp only [restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨e,mem⟩,_,dst,_,done⟩ := hit
  split at done <;> try contradiction
  rename_i guard
  cases done
  exact ⟨e,mem,guard.1,guard.2.1,guard.2.2.1⟩

private theorem from_map {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (hit : xs.mapM f = some ys) {y} (hy : y ∈ ys) : ∃ x, f x = some y := by
  induction xs generalizing ys with
  | nil => cases hit; contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
    obtain ⟨u,first,v,tail,eq⟩ := hit
    cases eq
    rcases List.mem_cons.mp hy with rfl|later
    · exact ⟨_,first⟩
    exact ih tail later

private theorem reused {m : Layout q c} {old : Inventory q c} {origin : old.original = m.table}
    {reserve} (hit : reuse m old origin reserve = some inv) :
    inv.original = old.original ∧ inv.space.blocks.Sublist m.space.blocks ∧
      ∀ e ∈ inv.edges, Origin old inv.space e := by
  obtain ⟨pick,_,done⟩ := Option.bind_eq_some_iff.mp hit
  simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,_,_,_,rows,found,done⟩ := done
  split at done <;> try contradiction
  cases done
  refine ⟨origin.symm,pick.ordered,?_⟩
  intro e he
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp he
  obtain ⟨key,kept⟩ := from_map found mem
  exact origin_of_restore kept

private theorem compressed {m : Layout q c} {reserve} {pick : Selection m}
    (hit : compact true m reserve = some pick) : pick.full = false := by
  simp only [compact,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
  obtain ⟨_,_,_,trimmed,_,_,eq⟩ := hit
  cases eq
  simp only [trim,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at trimmed
  obtain ⟨_,_,_,_,_,_,eq⟩ := trimmed
  cases eq
  rfl

private theorem original {m : Layout q c} {reserve} {pick : Selection m}
    (chosen : select true m reserve = some pick) (was : pick.full) : Room m reserve := by
  unfold select at chosen
  split at chosen
  · rename_i p priced
    split at chosen
    · exact ⟨p,priced,by assumption⟩
    rw [compressed chosen] at was
    contradiction
  rw [compressed chosen] at was
  contradiction

-- A changed placement needs a successful full evaluation and an
-- exact public slot overflow. Each retained edge had both original
-- constructor keys and the same dispatch label in that evaluation.
theorem placed_origin {reserve} (hit : placed q c reserve = some inv) :
    ∃ old, framed q c reserve = some old ∧
      (old = inv ∨ full q c = some old ∧ 4096 < old.slots + reserve ∧
        inv.original = old.original ∧ ∀ e ∈ inv.edges, Origin old inv.space e) := by
  simp only [placed,placeUsing,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨m,start,pick,chosen,⟨old,done⟩,_,last⟩ := hit
  have earlier : framed q c reserve = some old := by
    simp only [framed,build,start,Option.bind_eq_bind,Option.bind_some,chosen,done]
  refine ⟨old,earlier,?_⟩
  dsimp only at last
  split at last
  · rename_i changed
    simp only [Bool.and_eq_true,decide_eq_true_eq] at changed
    have eq := within start (original chosen changed.1)
    obtain ⟨source,_,prior⟩ := reused last
    exact .inr ⟨eq.symm.trans earlier,changed.2,source,prior⟩
  cases last
  exact .inl rfl

#print axioms placed_origin

#print axioms within
#print axioms barrier
#print axioms framed_preserved

#print axioms budget_none
#print axioms compacted
#print axioms prepare
#print axioms metered
#print axioms stable
#print axioms original_of_full
#print axioms full_preserved
end No.MixedTransitions
