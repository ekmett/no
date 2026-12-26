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
  simple : data.params = []
  seen : data.name ∈ a.visible
  visible : ∀ ctor ∈ data.ctors, ctor.2 = .atom atom ∧ ctor.1 ∈ a.visible

private def enums (a : Assembly) : List (Enum a) :=
  let seen := Std.HashSet.ofList a.visible
  a.bundle.header.data.attach.filterMap fun ⟨d,mem⟩ => do
    let .atom k := d.head | failure
    guard (!d.ctors.isEmpty)
    if ok : d.head = .atom k ∧ d.params = [] ∧ seen.contains d.name ∧
        d.ctors.all (fun ctor => ctor.2 == .atom k && seen.contains ctor.1) then
      return ⟨d,k,mem,ok.1,ok.2.1,by simpa [seen,Std.HashSet.contains_ofList] using ok.2.2.1,
        by simpa [seen,List.all_eq_true,Std.HashSet.contains_ofList] using ok.2.2.2⟩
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

def space (a : Assembly) : Option (Space a) := do
  let bs := enums a
  let cells := bs.flatMap Enum.cells
  if ok : distinct (bs.map Enum.atom) ∧ distinct (cells.map Prod.snd) then
    return ⟨bs,cells.toArray,by simp [cells],(distinct_iff _).mp ok.1,
      by simpa using (distinct_iff _).mp ok.2⟩
  failure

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
    (idx : Access q.assembly c) (known : Std.HashSet Nat) (j k : Nat) :
    Option (Option (Label q c)) := do
  let some x := idx.dispatch 0 j k | return none
  let .arr .one (.base (.atom i)) (.base (.atom o)) := x.ty | return none
  unless known.contains i && known.contains o do return none
  let z ← idx.dispatch 1 j k
  let id := j * width q.assembly + k
  let ty := action i o
  let ⟨checked⟩ ← verify s ty x.term
  let ⟨typed⟩ ← verify t ty z.term
  if good : z.ty = ty ∧ x.ty = ty ∧ erase 1 z.term = erase 0 x.term ∧
      code (width q.assembly) 1 z.term = some id ∧ code (width q.assembly) 0 x.term = some id then
    return some ⟨id,i,o,z.term,x.term,authorized z good.1,authorized x good.2.1,
      isInner ▸ typed,by subst s; exact checked,good.2.2.1,good.2.2.2.1,good.2.2.2.2⟩
  failure

def labels (q : Request src) (c : Certificate q.assembly) (s : Space q.assembly) :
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
      if let some v ← candidate q c bare inner rfl rfl idx known f.slot k then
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

structure Inventory (q : Request src) (c : Certificate q.assembly) where
  space : Space q.assembly
  table : Table q c
  points : Points
  horizon : Nat
  edges : List Edge
  goal : normal c.target = action q.input.atom q.output.atom
  mapped : points.map space.rawPair = q.keys.pairs
  endpoints : ∀ p ∈ points, Endpoints q space p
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

-- Share the same transition index and the same environment over
-- the entire inventory. Any missing result aborts the pass.
def prepareUsing (q : Request src) (c : Certificate q.assembly)
    (env : Eliminators.Prefix) (same : env = Env q) : Option (Inventory q c) := do
  let s ← space q.assembly
  let slots := slotIndex (s.cells.toList.zipIdx.map fun p => (p.1.2,p.2))
  let pos := fun k => slots[k]?
  let ps ← q.keys.pairs.mapM fun pair => do return (← pos pair.1,← pos pair.2)
  if points : ps.map s.rawPair = q.keys.pairs ∧ ps.all (fun p => decide (Endpoints q s p)) ∧
      normal c.target = action q.input.atom q.output.atom then
    let ⟨h,bounded⟩ ← (ObservationHorizon.boundedSorted 4096 s.widths ps).attach
    guard (0 < h)
    let t ← table (← labels q c s)
    let count := applications s t
    let lanes := (Std.HashSet.ofList ps).size
    guard (0 < count ∧ count ≤ 4096)
    if lanes ≤ 1 then
      guard (h = s.n ∧ (h+2)*(s.n+1) + h*count + 2*h ≤ 4096)
    else
      guard (SyncPath.capacity s.n h lanes count t.ids.length ≤ 4096)
    let fuel := fuelPerAction (max count (ps.length * h))
    guard (0 < fuel)
    let keys := required s t
    let rows ← keys.mapM (evaluate s t env fuel pos)
    let edges := rows.map Row.edge
    let actual := edges.map fun e => (e.src,e.label)
    if shape : actual = keys ∧ distinct actual then
      have len : count = edges.length :=
        (applications_eq s t).trans (by simpa only [actual,List.length_map] using congrArg List.length shape.1.symm)
      return ⟨s,t,ps,h,edges,points.2.2,points.1,
        by simpa [List.all_eq_true] using points.2.1,
        bounded,shape.1,(distinct_iff _).mp shape.2,by
          intro e hit
          obtain ⟨r,_,rfl⟩ := List.mem_map.mp hit
          exact r.sorted,by
          intro e hit
          obtain ⟨r,_,rfl⟩ := List.mem_map.mp hit
          rw [← len,← show env = ClassEvaluation.Grouped.environment q.assembly.bundle from same]
          exact r.done⟩
  failure

def prepare (q : Request src) (c : Certificate q.assembly) :=
  prepareUsing q c (Env q) rfl

#print axioms prepare
end No.MixedTransitions
