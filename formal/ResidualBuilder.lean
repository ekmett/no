import ResidualWalk
import ReaderIndex

/- The graph-changing operations of src/scalar.rs after call expansion.
   A local key includes its call scope. Literals and expressions share
   global keys. The operands of a new ANF temporary are already named in
   the source node vector, even when the right operand has no wire yet. -/
namespace No.Separator.Forms.Builder
open Incidence WordPool

inductive Key where
  | slot (scope node : Nat)
  | literal (w : Word)
  | expr (signed : Bool) (op : Operation) (x y : Nat)
  deriving DecidableEq

structure State where
  input : Input
  width : Nat
  known : Key → Option Nat

structure Good (s : State) : Prop where
  names : ∀ {key i}, s.known key = some i → i < s.width
  ports : ∀ f ∈ s.input.graph, ∀ i ∈ f.ports, i < s.width
  fresh : FirstUse s.input

def empty (pool : Store) (reserve : Reserve) : State :=
  ⟨⟨pool,[],fun _ => .choice,reserve⟩,0,fun _ => none⟩

theorem begin_ok (pool : Store) (reserve : Reserve) : Good (empty pool reserve) := by
  constructor <;> simp [empty,FirstUse]

-- A port is registered once per occurrence, including a repeated input.
theorem incident_snoc (fs : Graph) (f : Factor) (i : Nat) :
    incident (fs ++ [f]) i =
      incident fs i ++ (if i ∈ f.ports then [fs.length] else []) := by
  unfold incident subscribers
  rw [List.length_append,List.length_singleton,List.range_succ,List.filter_append]
  congr 1
  · apply List.filter_congr
    intro j hit
    rw [List.getElem?_append_left (List.mem_range.mp hit)]
  · by_cases h : i ∈ f.ports <;> simp [List.filter,h]

variable {s : State} {i : Nat} {f : Factor}

def bind (s : State) (key : Key) (i : Nat) : State :=
  {s with known := fun k => if k = key then some i else s.known k}

theorem Good.bind (ok : Good s) (key : Key) (lt : i < s.width) : Good (bind s key i) := by
  refine ⟨?_,ok.ports,ok.fresh⟩
  intro k j hit
  simp only [Builder.bind] at hit
  split at hit
  · cases hit; exact lt
  · exact ok.names hit

private def origin : Key → Source
  | .literal w => .literal w
  | _ => .choice

def allocate (s : State) (key : Key) : State :=
  let g := s.input
  bind ⟨{g with source := fun i => if i = s.width then origin key else g.source i},
    s.width+1,s.known⟩ key s.width

theorem Good.allocate (ok : Good s) (key : Key) : Good (allocate s key) := by
  apply Good.bind _ _ (Nat.lt_succ_self _)
  constructor
  · exact fun h => Nat.lt_succ_of_lt (ok.names h)
  · exact fun f hf i hi => Nat.lt_succ_of_lt (ok.ports f hf i hi)
  · intro i k hit
    dsimp at hit
    split at hit
    · cases key <;> contradiction
    · exact ok.fresh hit

def scalar (s : State) (key : Key) : State × Nat :=
  match s.known key with
  | some i => (s,i)
  | none => (allocate s key,s.width)

theorem Good.scalar (ok : Good s) (key : Key) :
    let (t,i) := scalar s key
    Good t ∧ i < t.width ∧ s.width ≤ t.width ∧ t.input.graph = s.input.graph := by
  unfold Builder.scalar
  cases hit : s.known key
  · exact ⟨ok.allocate key,Nat.lt_succ_self _,Nat.le_succ _,rfl⟩
  · exact ⟨ok,ok.names hit,Nat.le_refl _,rfl⟩

-- Appending an ordinary guard or pre-bound definition never changes
-- an earlier producer's index or first incident occurrence.
def factor (s : State) (f : Factor) : State :=
  {s with input := {s.input with graph := s.input.graph ++ [f]}}

theorem Good.factor (ok : Good s) (inside : ∀ i ∈ f.ports, i < s.width) :
    Good (factor s f) := by
  refine ⟨ok.names,?_,?_⟩
  · intro a hit
    rcases List.mem_append.mp hit with prior | last
    · exact ok.ports a prior
    · obtain rfl := List.mem_singleton.mp last
      exact inside
  · intro i k src
    obtain ⟨first,e,hit,rest⟩ := ok.fresh src
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [Builder.factor,incident_snoc,List.head?_append,first,Option.or,
      List.getElem?_append_left lt]
    exact ⟨trivial,e,hit,rest⟩

-- A writer is installed at the current factor count. Its destination
-- was outside the width when all existing ports were registered.
def write (s : State) (e : Producer) : State :=
  let t := factor s (.define e true)
  let src := fun i => if i = e.z then Source.result s.input.graph.length else s.input.source i
  {t with input := {t.input with source := src}}

theorem Good.write (ok : Good s) {e : Producer} (inside : ∀ i ∈ (Factor.define e true).ports,
    i < s.width) (unused : ∀ f ∈ s.input.graph, e.z ∉ f.ports)
    (l : e.x ≠ e.z) (r : e.y ≠ e.z) : Good (write s e) := by
  have next := ok.factor inside
  refine ⟨next.names,next.ports,?_⟩
  intro i k src
  simp only [Builder.write,Builder.factor] at src ⊢
  split at src
  · next same =>
    subst i
    cases src
    have no : incident s.input.graph e.z = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j member
      obtain ⟨f,found,read⟩ := mem_incident.mp member
      exact unused f (List.mem_of_getElem? found) read
    refine ⟨?_,e,?_,rfl,l,r⟩
    · simp [incident_snoc,no,Factor.ports]
    · simp
  · exact next.fresh src

-- The normalizer and JIT append a fresh output node after both source
-- operands. Resolving a constant changes its key, never its node order.
-- A square may use its first operand twice.
inductive Operand (temp : Nat) where
  | var (node : Fin temp)
  | num (w : Word)

def Operand.key {temp : Nat} (scope : Nat) : Operand temp → Key
  | .var i => .slot scope i.val
  | .num w => .literal w

theorem Operand.earlier {temp : Nat} (scope : Nat) (a : Operand temp) :
    a.key scope ≠ .slot scope temp := by
  cases a with
  | var i => simp [key,Nat.ne_of_lt i.isLt]
  | num w => simp [key]

-- A new output wire is allocated BEFORE the right operand is resolved.
-- Its writer is installed only after both reads, at the next occurrence.
private def newResult (s : State) (signed : Bool) (op : Operation)
    (x : Nat) (dst rhs : Key) : State :=
  let (t,y) := scalar (allocate s dst) rhs
  bind (write t ⟨op,x,y,s.width⟩) (.expr signed op x y) s.width

private theorem Good.newResult {dst rhs : Key} {x : Nat} (ok : Good s)
    (left : x < s.width) (different : rhs ≠ dst) (signed : Bool) (op : Operation) :
    Good (newResult s signed op x dst rhs) := by
  have lookup : (Builder.allocate s dst).known rhs = s.known rhs := by simp [Builder.allocate,Builder.bind,different]
  have right : (Builder.scalar (Builder.allocate s dst) rhs).2 ≠ s.width := by
    rw [Builder.scalar,lookup]
    split
    · next i hit => exact Nat.ne_of_lt (ok.names hit)
    · exact Nat.ne_of_gt (Nat.lt_succ_self _)
  have info := (ok.allocate dst).scalar rhs
  unfold Builder.newResult
  cases hit : Builder.scalar (Builder.allocate s dst) rhs with
  | mk t y =>
    rw [hit] at info right
    obtain ⟨valid,bound,grows,graph⟩ := info
    change s.width+1 ≤ t.width at grows
    change t.input.graph = s.input.graph at graph
    change y ≠ s.width at right
    have port : ∀ j ∈ (Factor.define ⟨op,x,y,s.width⟩ true).ports, j < t.width := by
      simp [Factor.ports]
      omega
    have unused : ∀ f ∈ t.input.graph, s.width ∉ f.ports := by
      rw [graph]
      intro f mem used
      exact (Nat.lt_irrefl _) (ok.ports f mem _ used)
    have registered := valid.write port unused (Nat.ne_of_lt left) right
    exact registered.bind _ (show s.width < t.width from grows)

-- First read x. A bound destination adds an obligation even if the
-- same expression was seen before. On a cache hit only the name changes.
def define (s : State) (scope temp : Nat) (signed : Bool) (op : Operation)
    (a b : Operand temp) : State :=
  let (t,x) := scalar s (a.key scope)
  let dst := Key.slot scope temp
  let rhs := b.key scope
  match t.known dst with
  | some z =>
    let (u,y) := scalar t rhs
    factor u (.define ⟨op,x,y,z⟩ false)
  | none =>
    match (t.known rhs).bind (fun y => t.known (.expr signed op x y)) with
    | some old => bind t dst old
    | none => newResult t signed op x dst rhs

theorem Good.define (ok : Good s) (scope temp : Nat) (signed : Bool) (op : Operation)
    (a b : Operand temp) : Good (define s scope temp signed op a b) := by
  have info := ok.scalar (a.key scope)
  unfold Builder.define
  cases hit : Builder.scalar s (a.key scope) with
  | mk t x =>
    rw [hit] at info
    obtain ⟨valid,left,_⟩ := info
    dsimp only
    split
    · next z known =>
      have old := valid.names known
      have info := valid.scalar (b.key scope)
      cases got : Builder.scalar t (b.key scope) with
      | mk u y =>
        rw [got] at info
        obtain ⟨good,right,grows,_⟩ := info
        apply good.factor
        simp [Factor.ports]
        omega
    · split
      · next prior found =>
        obtain ⟨_,_,seen⟩ := Option.bind_eq_some_iff.mp found
        exact valid.bind _ (valid.names seen)
      · exact valid.newResult left (b.earlier scope) signed op

-- These are the successful graph edits. Goals arrive in expanded call
-- order. Each visit to a clause has its own scope. The first free head
-- occurrence aliases an argument, while a repetition posts an equality.
inductive Edit where
  | localWire (scope node : Nat)
  | literal (w : Word)
  | head (scope node actual : Nat)
  | guard (f : Factor)
  | define (scope temp : Nat) (signed : Bool) (op : Operation) (a b : Operand temp)

def applyEdit (s : State) : Edit → Option State
  | .localWire scope node => some (scalar s (.slot scope node)).1
  | .literal w => some (scalar s (.literal w)).1
  | .head scope node actual =>
    if actual < s.width then
      let key := Key.slot scope node
      match s.known key with
      | none => some (bind s key actual)
      | some old => some (factor s (.equal actual old))
    else none
  | .guard (.define _ _) => none
  | .guard f => if ∀ i ∈ f.ports, i < s.width then some (factor s f) else none
  | .define scope temp signed op a b => some (define s scope temp signed op a b)

theorem edit_ok {t : State} {e : Edit} (ok : Good s) (hit : applyEdit s e = some t) :
    Good t := by
  cases e with
  | localWire scope node =>
    cases hit
    exact (ok.scalar (.slot scope node)).1
  | literal w =>
    cases hit
    exact (ok.scalar (.literal w)).1
  | define scope temp signed op a b =>
    cases hit
    exact ok.define scope temp signed op a b
  | head scope node actual =>
    simp only [applyEdit] at hit
    split at hit
    · next bound =>
      split at hit
      · cases hit; exact ok.bind _ bound
      · next old seen =>
        cases hit
        exact ok.factor (by simp [Factor.ports,bound,ok.names seen])
    · contradiction
  | guard f =>
    cases f <;> simp only [applyEdit] at hit <;> try contradiction
    all_goals
      split at hit
      · next inside => cases hit; exact ok.factor inside
      · contradiction

def lower (pool : Store) (reserve : Reserve) (edits : List Edit) : Option State :=
  edits.foldlM applyEdit (empty pool reserve)

variable {pool : Store} {reserve : Reserve} {edits : List Edit}

private theorem steps {t : State} (ok : Good s) (hit : edits.foldlM applyEdit s = some t) :
    Good t := by
  induction edits generalizing s with
  | nil => cases hit; exact ok
  | cons e es ih =>
    rw [List.foldlM_cons] at hit
    cases one : applyEdit s e with
    | none => rw [one] at hit; contradiction
    | some u =>
      rw [one] at hit
      exact ih (edit_ok ok one) hit

theorem first_use (hit : lower pool reserve edits = some s) : FirstUse s.input :=
  (steps (begin_ok pool reserve) hit).fresh

theorem ordered (hit : lower pool reserve edits = some s) : Ordered s.input :=
  ordered_of_first_use (first_use hit)

def readers (s : State) := posted (buildIndex Factor.ports s.input.graph)

theorem posted_first (hit : lower pool reserve edits = some s) {k}
    (src : s.input.source i = .result k) : (readers s i).head? = some k := by
  rw [readers,posted_eq]
  exact (first_use hit src).1

theorem certified (hit : lower pool reserve edits = some s) {b : Quotient.InputBounds}
    (cov : Quotient.Covers s.input b) (dfs : Nat → Nat) (trial : Candidate) :
    Certified s.input (16*trial.chargedVertices)
      (probe s.input (Quotient.walk s.input b (readers s)) (Quotient.initial dfs)
        (Projection.disjoint Quotient.bounds) trial) :=
  Quotient.certified (ordered hit) cov (readers s) dfs trial

-- The original graph is immutable across batches. Changing case pins
-- changes which original witnesses meet them. Every such witness keeps
-- the fallback, independently of the chosen occurrence pair and DFS data.
theorem preserves {α : Type} (emptyResult fallback : α)
    (hit : lower pool reserve edits = some s) {b : Quotient.InputBounds}
    (cov : Quotient.Covers s.input b) (dfs : Nat → Nat) {h v}
    (witness : Valid h s.input v) (trial : Option Candidate) :
    veto emptyResult fallback s.input (Quotient.walk s.input b (readers s))
      (Quotient.initial dfs) (Projection.disjoint Quotient.bounds) trial = fallback :=
  Quotient.preserves emptyResult fallback (ordered hit) cov (readers s) dfs witness trial

-- The same two calls to next and pre-bound square as the lowering
-- test in src/scalar.rs. The unseen literal follows the result wire.
#guard Id.run do
  let one : Word := [1,0,0,0]
  let edits : List Edit := [
    .localWire 0 0, .localWire 0 1, .localWire 0 2,
    .head 1 0 0, .head 1 1 1, .head 1 2 2,
    .head 2 0 0, .head 2 1 1, .define 2 3 false .add (.var 0) (.num one),
    .guard (.equal 3 1),
    .head 3 0 0, .head 3 1 2, .define 3 3 false .add (.var 0) (.num one),
    .guard (.equal 3 2),
    .head 4 0 0, .head 4 1 0, .define 4 1 false .mul (.var 0) (.var 0)]
  let some t := lower .empty (fun n => some (n+1)) edits | return false
  let .result 0 := t.input.source 3 | return false
  let .choice := t.input.source 0 | return false
  return t.width == 5 && readers t 3 == [0,1,2] &&
    t.known (.slot 3 3) == some 3 && t.input.graph == [
      .define ⟨.add,0,4,3⟩ true,.equal 3 1,.equal 3 2,.define ⟨.mul,0,0,0⟩ false]

#print axioms first_use
#print axioms posted_first
#print axioms certified
#print axioms preserves

end No.Separator.Forms.Builder
