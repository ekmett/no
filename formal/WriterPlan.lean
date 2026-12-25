import WriterBounds
import QuadraticOrigin

/- A proposed sequence picks one definition for each new affine class.
   The remaining definitions are still obligations. The same physical
   input addresses can reach different intermediate formulas. -/
namespace No.WriterPlan
open AffineView (Forest View Assignment)
open Separator (Operation)
open SpanRows (Poly)
open SpanCheck (eval)
open DirectedBounds (signed)

structure Cell where
  owner : Option Nat
  form : Poly

def degree (p : Poly) : Nat := if p.y ≠ 0 then 2 else if p.x ≠ 0 then 1 else 0

-- Storing a translated input or reflected output cannot change
-- the degree priority in the work queue.
theorem priority (f : QuadraticOrigin.Form) (v : View) :
    degree (f.view v).raw = degree f.coefficients := by
  rw [QuadraticOrigin.view_raw]
  have output (p : Poly) :
      degree (QuadraticOrigin.output v p) = degree p := by
    have x : (QuadraticOrigin.output v p).x = if v.reflected then -p.x else p.x := rfl
    have y : (QuadraticOrigin.output v p).y = if v.reflected then -p.y else p.y := rfl
    cases h : v.reflected <;> simp [degree,x,y,h]
  rw [output]
  by_cases square : f.coefficients.y = 0 <;>
    simp [degree,QuadraticOrigin.Form.raw,QuadraticOrigin.Form.centered,
      QuadraticOrigin.shift,QuadraticProfiles.derivative,square]

def compatible (a b : Cell) :=
  a.owner = none ∨ b.owner = none ∨ a.owner = b.owner

instance (a b : Cell) : Decidable (compatible a b) := by unfold compatible; infer_instance

-- Classify the result once. Computing a grade from the two operand
-- degrees alone would miss both signed cancellation and a zero factor.
def grade (x : Option Cell) := (x.map fun c => degree c.form).getD 3

theorem ready (x) : grade x < 3 ↔ x.isSome = true := by
  cases x with
  | none => decide
  | some c =>
    simp [grade,degree]
    split <;> first | decide | split <;> decide

def combine (op : Operation) (a b : Cell) : Option Cell := do
  guard (compatible a b)
  let f ← SpanRows.combine (signed op) a.form b.form
  return ⟨a.owner <|> b.owner,f⟩

private theorem product {p q : Poly} :
    (SpanRows.times p q).isSome = true ↔ degree p + degree q ≤ 2 := by
  by_cases pa : p.y = 0 <;> by_cases qa : q.y = 0 <;>
    by_cases pb : p.x = 0 <;> by_cases qb : q.x = 0 <;>
    simp [SpanRows.times,guard,degree,pa,qa,pb,qb,Int.mul_eq_zero]

theorem eligible (op a b) : grade (combine op a b) < 3 ↔
    compatible a b ∧ (op = .mul → degree a.form + degree b.form ≤ 2) := by
  rw [ready]
  by_cases own : compatible a b
  · have eq : (combine op a b).isSome = (SpanRows.combine (signed op) a.form b.form).isSome := by
      simp [combine,guard,own]
      cases SpanRows.combine (signed op) a.form b.form <;> rfl
    rw [eq]
    cases op <;> simp [SpanRows.combine,signed,product,own]
  · simp [combine,guard,own]

def Cell.valid (seed : Assignment) (z : Int) (p : Cell) :=
  ∀ x, (∀ i, p.owner = some i → seed i = x) → eval p.form x = z

def Cell.value (seed : Assignment) (p : Cell) :=
  eval p.form ((p.owner.map seed).getD 0)

theorem Cell.valid.read {seed z p} (ok : Cell.valid seed z p) : p.value seed = z :=
  ok _ (by intro i eq; simp [eq])

def Cell.view (p : Cell) (v : View) := {p with form := QuadraticOrigin.output v p.form}

theorem Cell.valid.moved {seed z p} (ok : Cell.valid seed z p) (v : View) :
    (p.view v).valid seed (v.eval z) := by
  intro x h
  exact (QuadraticOrigin.output_eval ..).trans (congrArg v.eval (ok x h))

theorem combine_ok {op a b c seed x y} (l : Cell.valid seed x a) (r : Cell.valid seed y b)
    (hit : combine op a b = some c) :
    c.valid seed ((signed op).eval x y) := by
  obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp hit
  have same : compatible a b := by simpa [guard] using h
  obtain ⟨p,eq,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  intro t member
  have left (i) (m : a.owner = some i) : seed i = t :=
    member i (by simp [m])
  have right (i) (m : b.owner = some i) : seed i = t := by
    apply member i
    rcases same with absent | absent | equal
    · simp [absent,m]
    · simp [absent] at m
    · simp [equal,m]
  exact (SpanRows.eval_combine eq t).trans (by rw [l t left,r t right])

structure Program where
  source : ZeroProbe.Snapshot
  forest : Forest

structure Satisfies (p : Program) (v : Assignment) : Prop where
  source : ZeroProbe.Satisfies p.source v
  coordinates : p.forest.lift v = v
  cycles : p.forest.cycles v

abbrev Table := Std.HashMap Nat Cell

def Program.read (p : Program) (t : Table) (i : Nat) : Option Cell :=
  match p.source.literals[i]? with
  | some z => some ⟨none,SpanRows.constant z⟩
  | none => t[p.forest.root i]?.map (·.view (p.forest.view i))

inductive Job where
  | pivot (i : Nat)
  | write (position : Nat)
  deriving DecidableEq

def Program.offer (p : Program) (t : Table) : Job → Option (Nat × Cell)
  | .pivot i => some (i,⟨some i,⟨1,0,0⟩⟩)
  | .write j => do
    let e ← WriterBounds.writer p.source j
    let l ← p.read t e.x
    let r ← p.read t e.y
    return (e.z,← combine e.op l r)

def Program.step (p : Program) (t : Table) (job : Job) : Option Table := do
  let (k,c) ← p.offer t job
  let r := p.forest.root k
  guard (p.source.literals[k]?.isNone && t[r]?.isNone)
  return t.insert r (c.view (p.forest.view k).inverse)

def build (p : Program) := List.foldlM p.step (∅ : Table)

def Known (t : Table) (seed v : Assignment) :=
  ∀ (i : Nat) (c : Cell), t[i]? = some c → c.valid seed (v i)

variable {p : Program} {t u : Table} {seed v : Assignment} {i : Nat} {c : Cell}

theorem read_ok (ok : Satisfies p v) (prior : Known t seed v)
    (hit : p.read t i = some c) : c.valid seed (v i) := by
  unfold Program.read at hit
  split at hit
  · next z lit =>
    cases hit
    intro x _
    exact (SpanRows.eval_constant z x).trans (ok.source.pins _ _ lit).symm
  · obtain ⟨cell,get,rfl⟩ := Option.map_eq_some_iff.mp hit
    have meet := congrFun ok.coordinates i
    exact meet ▸ (prior _ _ get).moved (p.forest.view i)

private theorem offer_ok {job} (ok : Satisfies p v) (prior : Known t seed v)
    (slot : ∀ j, job = .pivot j → seed j = v j)
    (hit : p.offer t job = some (i,c)) : c.valid seed (v i) := by
  cases job with
  | pivot j =>
    cases hit
    intro x same
    have matchValue := (same i rfl).symm.trans (slot _ rfl)
    simp [eval,QuadraticBounds.term,matchValue]
  | write j =>
    obtain ⟨e,lookup,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨a,left,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b,right,final⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨d,made,done⟩ := Option.bind_eq_some_iff.mp final
    cases done
    unfold WriterBounds.writer at lookup
    obtain ⟨_,pos,pat⟩ := Option.bind_eq_some_iff.mp lookup
    split at pat <;> try contradiction
    cases pat
    have eq : DirectedBounds.holds v e := ok.source.rules _ (Array.mem_of_getElem? pos)
    rw [←eq]
    exact combine_ok (read_ok ok prior left) (read_ok ok prior right) made

private theorem step_ok {job} (ok : Satisfies p v) (prior : Known t seed v)
    (slot : ∀ j, job = .pivot j → seed j = v j)
    (hit : p.step t job = some u) : Known u seed v := by
  obtain ⟨⟨k,d⟩,made,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  intro j f found
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · next same =>
    cases found
    rw [← beq_iff_eq.mp same]
    have value := offer_ok ok prior slot made
    have normalized := value.moved (p.forest.view k).inverse
    have edge : (p.forest.view k).eval (v (p.forest.root k)) = v k :=
      congrFun ok.coordinates k
    rwa [←edge,View.cancel] at normalized
  · exact prior _ _ found

variable {js ks : List Job}

private theorem steps_ok (ok : Satisfies p v) (prior : Known t seed v)
    (fixed : ∀ j, Job.pivot j ∈ js → seed j = v j)
    (hit : js.foldlM p.step t = some u) : Known u seed v := by
  induction js generalizing t with
  | nil => cases hit; exact prior
  | cons job jobs ih =>
    rw [List.foldlM_cons] at hit
    obtain ⟨next,chosen,rest⟩ := Option.bind_eq_some_iff.mp hit
    have more := step_ok ok prior (fun j pos => fixed j (List.mem_cons.mpr (.inl pos.symm))) chosen
    exact ih more (fun j mem => fixed j (List.mem_cons_of_mem _ mem)) rest

-- Only the selected original pivots and any untouched coordinates
-- are external inputs. Affine aliases never allocate extra digits.
def Given (p : Program) (js : List Job) (t : Table) (i : Nat) :=
  Job.pivot i ∈ js ∨ p.read t i = none

def At (p : Program) (js : List Job) (t : Table) (seed v : Assignment) :=
  Satisfies p v ∧ ∀ i, Given p js t i → seed i = v i

def replay (p : Program) (t : Table) (seed : Assignment) : Assignment :=
  fun i => ((p.read t i).map fun cell => cell.value seed).getD (seed i)

-- The original equations include definitions that supplied no new
-- field. They remain necessary even after the whole plan compiles.
def Checked (p : Program) (js : List Job) (t : Table) (seed : Assignment) :=
  At p js t seed (replay p t seed)

theorem recovered (built : build p js = some t) (ok : At p js t seed v) :
    replay p t seed = v := by
  have prior : Known ∅ seed v := by simp [Known]
  have done := steps_ok ok.1 prior (fun j hit => ok.2 j (Or.inl hit)) built
  funext i
  cases found : p.read t i with
  | none => simpa [replay,found] using ok.2 _ (Or.inr found)
  | some cell => simpa [replay,found] using (read_ok ok.1 done found).read

theorem checked_iff (built : build p js = some t) (x : Assignment) :
    Checked p js t x ↔ ∃ v, At p js t x v := by
  constructor
  · exact fun ok => ⟨_,ok⟩
  · rintro ⟨v,ok⟩
    unfold Checked
    rwa [recovered built ok]

-- A failed original check excludes this seed for every complete plan
-- with the same boundary. A structural refusal has no such conclusion.
theorem alternate (first : build p js = some t) (other : build p ks = some u)
    (same : ∀ i, Given p js t i ↔ Given p ks u i) (x : Assignment) :
    (Checked p js t x ↔ Checked p ks u x) ∧
    (Checked p js t x → replay p t x = replay p u x) := by
  have identical (v) : At p js t x v ↔ At p ks u x v := by simp only [At,same]
  refine ⟨by simp only [checked_iff first,checked_iff other,identical],?_⟩
  intro ok
  exact (recovered other ((identical _).mp ok)).symm

private def evaluates (a : Assignment) : ZeroProbe.Rule → Bool
  | .integer _ => true
  | .factor (.define e _) => (signed e.op).eval (a e.x) (a e.y) == a e.z
  | .factor test => ZeroProbe.guardHolds a test

private theorem evaluates_iff (a : Assignment) (r : ZeroProbe.Rule) :
    evaluates a r = true ↔ r.holds a := by
  cases r with
  | integer => simp [evaluates,ZeroProbe.Rule.holds]
  | factor f => cases f <;> simp [evaluates,ZeroProbe.Rule.holds,DirectedBounds.holds]

def recheck (p : Program) (t : Table) (x : Assignment) :=
  p.source.rules.all (evaluates (replay p t x))

-- This is a necessary check on all original occurrences. A failed
-- compilation alone does not satisfy the premise.
theorem rejected (built : build p js = some t) (bad : recheck p t seed = false) :
    ¬∃ v, At p js t seed v := by
  rintro ⟨x,done⟩
  have tested : recheck p t seed = true := by
    rw [recheck,recovered built done]
    exact Array.all_eq_true_iff_forall_mem.mpr fun f mem =>
      (evaluates_iff x f).mpr (done.1.source.rules f mem)
  simp [bad] at tested

-- Candidate roots may use distinct representatives. Every requested
-- original slot is read back at its own signed view before display.
def row (p : Program) (t : Table) (slots : List Nat) (x : Assignment) :=
  slots.map (replay p t x)

theorem row_ok (built : build p js = some t) (ok : At p js t seed v) (slots) :
    row p t slots seed = slots.map v := by simp [row,recovered built ok]

-- The search digit is the physical pivot's signed rank. Changing a
-- representative, or changing the internal writer, never turns it into
-- a digit for the derived result.
def atRank (p : Program) (t : Table) (slots : List Nat) (x : Assignment)
    (pivot : Nat) (rs : List RankedRuns.Span) (n : Nat) := do
  let z ← RankedRuns.select rs n
  return row p t slots (fun k => if k = pivot then z else x k)

theorem atRank_ok {rs n} (built : build p js = some t) (ok : At p js t seed v)
    (normal : RankedRuns.Normal rs) (issued : RankedRuns.rank rs (seed i) = some n)
    (slots : List Nat) : atRank p t slots seed i rs n = some (slots.map v) := by
  have same : (fun k => if k = i then seed i else seed k) = seed := by
    funext k
    split <;> simp_all
  unfold atRank
  rw [(normal.rank_iff _ _).mp issued]
  change some (row p t slots (fun k => if k = i then seed i else seed k)) = _
  rw [same,row_ok built ok]

#print axioms atRank_ok
-- y=x² and y=2*x give the same accepted x. Only the linear offer
-- can also represent z=y² and the shared bound y*(x+2) in degree two.
#guard Id.run do
  let pins := ((∅ : ZeroProbe.Heap).insert 5 2).insert 6 64
  let graph : ZeroProbe.Snapshot := ⟨7,7,1024,pins,
    #[.factor (.define ⟨.add,0,0,1⟩ true),.factor (.define ⟨.add,0,5,3⟩ true),
      .factor (.define ⟨.mul,1,3,4⟩ true),.factor (.define ⟨.mul,0,0,1⟩ true),
      .factor (.define ⟨.mul,1,1,2⟩ true),.factor (.atMost 0 1),.factor (.less 4 6)]⟩
  let f : Forest := ⟨fun i => if i = 3 then 0 else i,
    fun i => ⟨false,if i = 3 then 2 else 0⟩,fun _ => True⟩
  let p : Program := ⟨graph,f⟩
  let some linear := build p [.pivot 0,.write 0,.write 4,.write 2] | return false
  let start := fun x i => if i = 0 then x else 0
  let candidates := [-6,-5,-4,-3,-2,-1,0,1,2,3,4]
  return (build p [.pivot 0,.write 3,.write 4]).isNone &&
    (build p [.pivot 0,.write 3,.write 2]).isNone &&
    (candidates.filter (fun x => recheck p linear (start x))) == [0,2] &&
    row p linear [0,1,2] (start 2) == [2,4,16] &&
    !(recheck p linear (start 3))

-- The two legal schedules can disagree on a rejected input. A
-- reflected representative and both of its source occurrences agree
-- once the untouched equation is rechecked.
#guard Id.run do
  let graph : ZeroProbe.Snapshot := ⟨3,2,64,∅,
    #[.factor (.define ⟨.mul,0,0,1⟩ true),.factor (.define ⟨.add,0,0,1⟩ true)]⟩
  let f : Forest := ⟨fun i => if i = 1 then 2 else i,
    fun i => if i = 1 then ⟨true,7⟩ else ⟨false,0⟩,fun _ => True⟩
  let p : Program := ⟨graph,f⟩
  let some a := build p [.pivot 0,.write 0] | return false
  let some b := build p [.pivot 0,.write 1] | return false
  let atX := fun t x => row p t [0,1,2] (fun _ => x)
  return atX a 3 == [3,9,-2] && atX b 3 == [3,6,1] &&
    !(recheck p a (fun _ => 3)) && !(recheck p b (fun _ => 3)) &&
    atX a 2 == [2,4,3] && atX b 2 == [2,4,3] &&
    recheck p a (fun _ => 2) && recheck p b (fun _ => 2)

-- A polynomial that cancels to a constant still belongs to its
-- original axis. A zero multiplier has zero result degree.
#guard Id.run do
  let sq : Cell := ⟨some 5,⟨0,1,0⟩⟩
  let some flat := combine .sub sq sq | return false
  let foreign : Cell := ⟨some 7,⟨1,0,0⟩⟩
  return grade (combine .mul flat sq) == 0 && grade (combine .mul flat foreign) == 3 &&
    flat.owner == some 5

#print axioms rejected
#print axioms row_ok
#print axioms priority
#print axioms eligible
#print axioms recovered
#print axioms alternate
end No.WriterPlan
