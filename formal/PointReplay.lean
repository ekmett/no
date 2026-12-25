import ProducerBoundary
import ScaledObservation
import QuadraticExtension

/- A residual with competing producers can be checked at every legal
   value of a finite source. Keep the equations and attached literals
   at their original positions. All logical guards still run later. -/
namespace No.DirectedBounds.PointReplay
open Separator (Producer)
open AffineView (Assignment)
open Attachment (Prefix)

structure Plan where
  source : Source
  eqs : Array Producer
  writes : List (Nat × Nat)
  limit : Nat

def Plan.cost (q : Plan) := 1 + q.writes.length + q.eqs.size

-- A point completion only concerns arithmetic. In particular there
-- is no premise that a branch passes its remaining guard tests.
structure Compatible (q : Plan) (x : Int) (w : Assignment) : Prop where
  seed : w q.source.seed = x
  literal : ∀ i z, q.source.literals[i]? = some z → w i = z
  holds : ∀ e ∈ q.eqs, DirectedBounds.holds w e
  small : ∀ e ∈ q.eqs, ∀ i ∈ ports e, (w i).natAbs ≤ q.limit

variable {q : Plan} {v w : Assignment} {x : Int}
  {seen : Nat → Prop} {trace : List (Nat × Nat)}

-- Load every equation port from the same point table. A missing
-- operand declines the entire check, including unused rival outputs.
abbrev Row := Nat → Option Int

def supply (s : Source) (x : Int) (row : Row) : Row := fun i =>
  if i = s.seed then some x else s.literals[i]? <|> row i

def value (r : Row) : Assignment := fun i => (r i).getD 0

def verify (limit : Nat) (r : Row) (e : Producer) : Bool :=
  (ports e).all (fun i => (r i).any (fun z => z.natAbs ≤ limit)) &&
    (signed e.op).eval (value r e.x) (value r e.y) == value r e.z

theorem verify_ok {limit r e} (ok : verify limit r e = true) :
    holds (value r) e ∧ ∀ i ∈ ports e, (value r i).natAbs ≤ limit := by
  obtain ⟨size,same⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨beq_iff_eq.mp same,?_⟩
  intro i used
  obtain ⟨z,hit,small⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp size _ used)
  simpa [value,hit] using of_decide_eq_true small

def check (q : Plan) (x : Int) (r : Row) :=
  q.source.literals[q.source.seed]?.isNone &&
    q.eqs.all (verify q.limit (supply q.source x r))

theorem check_ok {r} (ok : check q x r = true) :
    Compatible q x (value (supply q.source x r)) := by
  obtain ⟨fresh,all⟩ := Bool.and_eq_true_iff.mp ok
  have atEq : ∀ e ∈ q.eqs, verify q.limit (supply q.source x r) e = true := by
    intro e he
    obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp he
    exact Array.all_eq_true.mp all i lt
  refine ⟨by simp [value,supply],?_,fun e h => (verify_ok (atEq e h)).1,fun e h => (verify_ok (atEq e h)).2⟩
  intro i z hit
  have ne : i ≠ q.source.seed := by
    intro same
    subst i
    simp [hit] at fresh
  simp [value,supply,ne,hit]

-- Any successful prefix agrees with an arithmetic completion at
-- its point, even if an unused producer fires first in reverse.
private theorem same (comp : Compatible q x w)
    (steps : Prefix q.eqs v seen trace) (used : Executed q.eqs trace v)
    (prior : ∀ i, seen i → v i = w i) :
    ∀ i ∈ trace.map Prod.snd, v i = w i ∧ (v i).natAbs ≤ q.limit := by
  induction steps with
  | nil => simp
  | @cons now j e k tail pos fresh fire rest ih =>
    have here := Array.mem_of_getElem? pos
    have fixed := fire.agree (used _ _ _ List.mem_cons_self pos) (comp.holds _ here) prior
    have read : k ∈ ports e := by cases fire <;> simp [ports]
    refine List.forall_mem_cons.mpr ⟨⟨fixed,by rw [fixed]; exact comp.small _ here _ read⟩,
      ih (fun i j e h => used i j e (List.mem_cons_of_mem _ h)) ?_⟩
    rintro i (rfl | known)
    · exact fixed
    · exact prior _ known

def supplied (s : Source) (i : Nat) := i = s.seed ∨ s.literals[i]?.isSome

def available (s : Source) (trace : List (Nat × Nat)) (i : Nat) :=
  supplied s i ∨ i ∈ trace.map Prod.snd

theorem Compatible.safe (comp : Compatible q (v q.source.seed) w)
    (legal : q.source.Legal v) (steps : Prefix q.eqs v (supplied q.source) trace)
    (used : Executed q.eqs trace v) :
    (∀ i ∈ trace.map Prod.snd, v i = w i ∧ (v i).natAbs ≤ q.limit) ∧
    (∀ e ∈ q.eqs, available q.source trace e.x → available q.source trace e.y →
      ((signed e.op).eval (v e.x) (v e.y)).natAbs ≤ q.limit) := by
  have initial : ∀ i, supplied q.source i → v i = w i := by
    rintro i (rfl | hit)
    · exact comp.seed.symm
    · obtain ⟨z,read⟩ := Option.isSome_iff_exists.mp hit
      exact (legal.literal i z read).trans (comp.literal i z read).symm
  have writes := same comp steps used initial
  have agree : ∀ i, available q.source trace i → v i = w i := fun i h =>
    h.elim (initial i) (fun hit => (writes i hit).1)
  refine ⟨writes,?_⟩
  intro e mem a b
  rw [agree _ a,agree _ b,comp.holds _ mem]
  exact comp.small _ mem _ (by simp [ports])

private def divide (result divisor : Int) : Option Int := do
  guard (divisor ≠ 0)
  ScaledObservation.exactQuotient result divisor

-- Read a recorded direction on the original wires. Repeated addition
-- and reverse multiplication require exact division at this point.
private def next (read : Row) (e : Producer) : Option (Nat × Int) := do
  match read e.x, read e.y, read e.z with
  | some a, some b, _ => return (e.z, (signed e.op).eval a b)
  | some a, none, some z =>
    match e.op with
    | .add => return (e.y, z - a)
    | .sub => return (e.y, a - z)
    | .mul => return (e.y, ← divide z a)
  | none, some b, some z =>
    match e.op with
    | .add => return (e.x, z - b)
    | .sub => return (e.x, b + z)
    | .mul => return (e.x, ← divide z b)
  | none, none, some z =>
    guard (e.op = .add ∧ e.x = e.y)
    return (e.x, ← divide z 2)
  | _, _, _ => none

def replay (q : Plan) (x : Int) : Option Row := do
  let mut table : Std.HashMap Nat Int := ∅
  for (i,target) in q.writes do
    let e ← q.eqs[i]?
    let read := supply q.source x fun j => table[j]?
    let (k,z) ← next read e
    guard (target = k ∧ (read k).isNone ∧ z.natAbs ≤ q.limit)
    table := table.insert k z
  return supply q.source x fun j => table[j]?

private def one (q : Plan) (i : Nat) :=
  (RankedRuns.select q.source.runs i).any fun x => (replay q x).any (check q x)

private def scan (q : Plan) : List Nat → Nat → Bool × Nat
  | [], work => (true, work)
  | i :: rest, work =>
    let left := work - q.cost
    if left = 0 then (false, 0)
    else if one q i then scan q rest left else (false, left)

-- Check the complete work estimate before selecting the first rank.
-- Every visited point pays even if its first write or final check fails.
def run (q : Plan) (cap work : Nat) :=
  let count := RankedRuns.size q.source.runs
  if count * q.cost ≤ cap then scan q (List.range count) work
  else (false, work)

variable {cap work left : Nat}

private theorem scanned {ids} (ok : scan q ids work = (true,left)) :
    work = ids.length * q.cost + left ∧ (ids ≠ [] → 0 < left) ∧
    ∀ i ∈ ids, one q i = true := by
  induction ids generalizing work with
  | nil => cases ok; simp
  | cons i ids ih =>
    simp only [scan] at ok
    split at ok <;> try (simp at ok; done)
    next paid =>
      split at ok <;> try (simp at ok; done)
      next checked =>
        obtain ⟨spent,pos,done⟩ := ih ok
        refine ⟨by rw [List.length_cons,Nat.add_mul,Nat.one_mul]; omega,?_,
          List.forall_mem_cons.mpr ⟨checked,done⟩⟩
        intro _
        by_cases empty : ids = []
        · simp [empty] at spent
          omega
        · exact pos empty

-- Even an inconclusive attempt cannot spend more than the preflight
-- estimate or manufacture credit for the next fallback.
theorem debit (q : Plan) (cap work : Nat) :
    let left := (run q cap work).2
    left ≤ work ∧ work - left ≤ cap := by
  have bounded (is : List Nat) (n : Nat) :
      (scan q is n).2 ≤ n ∧
      n - (scan q is n).2 ≤ is.length * q.cost := by
    induction is generalizing n with
    | nil => simp [scan]
    | cons i is ih =>
      have h := ih (n - q.cost)
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      simp only [scan]
      split
      · omega
      · split <;> omega
  simp only [run]
  split
  · next limit =>
    have h := bounded (List.range (RankedRuns.size q.source.runs)) work
    rw [List.length_range] at h
    exact ⟨h.1,Nat.le_trans h.2 limit⟩
  · simp

structure Checked (q : Plan) (cap work left : Nat) : Prop where
  within : RankedRuns.size q.source.runs * q.cost ≤ cap
  spent : work = RankedRuns.size q.source.runs * q.cost + left
  positive : RankedRuns.size q.source.runs ≠ 0 → 0 < left
  complete : ∀ x ∈ RankedRuns.values q.source.runs, ∃ w, Compatible q x w

theorem checked (ok : run q cap work = (true,left)) : Checked q cap work left := by
  simp only [run] at ok
  split at ok <;> try (simp at ok; done)
  next enough =>
    obtain ⟨paid,pos,all⟩ := scanned ok
    rw [List.length_range] at paid
    refine ⟨enough,paid,fun nonempty => pos (by simpa using nonempty),?_⟩
    intro x mem
    obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp mem
    have hit := all i (List.mem_range.mpr (by simpa [RankedRuns.length] using valid))
    rw [one,RankedRuns.select_eq,List.getElem?_eq_getElem valid,eq,Option.any_some] at hit
    obtain ⟨row,_,verified⟩ := (Option.any_eq_true ..).mp hit
    exact ⟨_,check_ok verified⟩

-- The checked completion is fixed before any alternative schedule
-- or speculative values are chosen. Only fired equations are assumed
-- true of a prefix. Each next forward test also fits, including a
-- recomputation of an output already supplied by another producer.
theorem Checked.safe (ok : Checked q cap work left) (mem : x ∈ RankedRuns.values q.source.runs) :
    ∃ w, Compatible q x w ∧ ∀ (v : Assignment) trace, q.source.Legal v →
      v q.source.seed = x → Prefix q.eqs v (supplied q.source) trace →
      Executed q.eqs trace v →
      (∀ i ∈ trace.map Prod.snd, v i = w i ∧ (v i).natAbs ≤ q.limit) ∧
      (∀ e ∈ q.eqs, available q.source trace e.x → available q.source trace e.y →
        ((signed e.op).eval (v e.x) (v e.y)).natAbs ≤ q.limit) := by
  obtain ⟨w,comp⟩ := ok.complete _ mem
  refine ⟨w,comp,?_⟩
  rintro v trace legal rfl steps used
  exact comp.safe legal steps used

-- The initial interval pass can have different orientations from
-- any actual prefix. Its bounds still contain all supplied writes
-- even if that prefix later fails a comparison.
theorem Compatible.hull {t : Table} {r : Result}
    (comp : Compatible q (v q.source.seed) w)
    (start : q.source.start q.limit = some t)
    (done : Valid q.eqs q.limit q.source.nonzero t r)
    (legal : q.source.Legal v) (steps : Prefix q.eqs v (supplied q.source) trace)
    (used : Executed q.eqs trace v) :
    ∀ i ∈ trace.map Prod.snd, known r.bounds i = true → Bounded r.bounds v i := by
  have other : q.source.Legal w :=
    ⟨legal.normal,by rw [comp.seed]; exact legal.member,comp.literal⟩
  have arithmetic : Executed q.eqs r.writes w :=
    fun _ _ _ _ pos => comp.holds _ (Array.mem_of_getElem? pos)
  have bounded := done.completion start other other rfl arithmetic arithmetic
  intro i present known
  obtain ⟨_,d,read,inside⟩ := bounded _ known
  refine ⟨d,read,?_⟩
  rw [((comp.safe legal steps used).1 _ present).1]
  exact inside

-- Distinct legal ranks satisfying a nonconstant linear or quadratic
-- residual need at most two point checks. Identical polynomials still
-- use the full finite rank table subject to the same allowance.
theorem quadratic {rs : List RankedRuns.Span} {a b c k : Int}
    (normal : RankedRuns.Normal rs) (active : a ≠ 0 ∨ b ≠ 0)
    (residual : ∀ x ∈ RankedRuns.values rs, QuadraticBounds.term a b x + c = k) :
    RankedRuns.size rs ≤ 2 := by
  have all : RankedRuns.values rs ⊆ QuadraticBounds.roots a b c k :=
    fun _ h => (QuadraticBounds.roots_iff active c k _).mpr (residual _ h)
  have small := QuadraticBounds.roots_length a b c k
  have order := normal.sorted
  rw [← RankedRuns.length]
  generalize RankedRuns.values rs = xs at *
  generalize QuadraticBounds.roots a b c k = roots at *
  match xs with
  | [] | [_] | [_,_] => simp
  | x::y::z::tail =>
    obtain ⟨xy,xz,yz⟩ : x < y ∧ x < z ∧ y < z := by
      simp only [List.pairwise_cons,List.forall_mem_cons] at order
      exact ⟨order.1.1,order.1.2.1,order.2.1.1⟩
    have hx : x ∈ roots := all (by simp)
    have hy : y ∈ roots := all (by simp)
    have hz : z ∈ roots := all (by simp)
    match roots with
    | [] | [_] | [_,_] => simp at hx hy hz <;> omega
    | _::_::_::_ => simp at small

-- Five ranks share two formulas for the same doubled wire. The
-- allowance is charged even for the final unsuccessful point.
#guard Id.run do
  let literals : Std.HashMap Nat Int := Std.HashMap.ofList [(1,2)]
  let source : Source := ⟨0,[⟨-2,2⟩],literals⟩
  let q : Plan := ⟨source,#[⟨.add,0,0,2⟩,⟨.mul,1,0,2⟩,⟨.mul,2,2,3⟩],[(0,2),(2,3)],16⟩
  let other := {q with writes := [(1,2),(2,3)]}
  return run q 30 31 == (true,1) && run other 30 31 == (true,1) &&
    run q 29 31 == (false,31) && run q 30 30 == (false,0) &&
    run {q with limit := 15} 30 31 == (false,25)

-- At x=0 the inverse of doubled addition is integral. At x=1 the
-- same input fails, so a successful first rank cannot certify both.
#guard Id.run do
  let source : Source := ⟨0,[⟨0,1⟩],∅⟩
  let q : Plan := ⟨source,#[⟨.add,1,1,0⟩,⟨.mul,1,1,0⟩],[(0,1)],16⟩
  let rival := {q with source := {source with runs := [⟨0,0⟩,⟨2,2⟩]}}
  return run q 8 11 == (false,3) && (replay q 1).isNone &&
    run rival 8 11 == (false,3) && (replay rival 2).isSome

#print axioms debit
#print axioms quadratic
#print axioms Compatible.hull
#print axioms checked
#print axioms Checked.safe

end No.DirectedBounds.PointReplay
