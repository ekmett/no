import ReaderIndex
import DirectedBounds
import Incidence

/- Test a possible zero divisor at its original wire. A contradiction
   must come from an actual equality or a fully known comparison.
   Remaining unknown wires have no assumed default value. -/
namespace No.ZeroProbe
open Separator (Producer)
open Separator.Incidence (Factor Readers posted buildIndex)
open AffineView (Assignment)
open DirectedBounds (holds signed)

abbrev Heap := Std.HashMap Nat Int

def Agrees (v : Assignment) (h : Heap) :=
  ∀ (i : Nat) (x : Int), h[i]? = some x → v i = x

variable {v : Assignment} {h : Heap} {i : Nat} {x : Int}

private theorem Agrees.write (ok : Agrees v h) (eq : v i = x) :
    Agrees v (h.insert i x) := by
  intro j z hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · next same => cases hit; exact (beq_iff_eq.mp same) ▸ eq
  · exact ok _ _ hit

-- Multiplication by zero determines the output even if the other
-- operand is unknown. There is no division step in this direction.
def derive (h : Heap) (e : Producer) : Option (Nat × Int) :=
  match h[e.x]?,h[e.y]? with
  | some a,some b => some (e.z,(signed e.op).eval a b)
  | some a,none =>
    if e.op = .mul then if a = 0 then some (e.z,0) else none
    else h[e.z]?.map (fun c => (e.y,if e.op = .add then c-a else a-c))
  | none,some b =>
    if e.op = .mul then if b = 0 then some (e.z,0) else none
    else h[e.z]?.map (fun c => (e.x,if e.op = .add then c-b else c+b))
  | none,none => none

theorem derive_ok {e} (ok : Agrees v h) (held : holds v e)
    (hit : derive h e = some (i,x)) : v i = x := by
  unfold holds at held
  unfold derive at hit
  split at hit <;> try contradiction
  · next a b l r => cases hit; rw [←held,ok _ _ l,ok _ _ r]
  · next a l _ =>
    rw [ok _ _ l] at held
    split at hit
    · split at hit <;> try contradiction
      next op zero =>
        cases hit
        simpa [op,zero,signed,SignedText.Op.eval] using held.symm
    next op =>
      obtain ⟨c,r,done⟩ := Option.map_eq_some_iff.mp hit
      cases done
      rw [ok _ _ r] at held
      cases mode : e.op <;> simp [mode,signed,SignedText.Op.eval] at held op ⊢ <;> omega
  · next b _ r =>
    rw [ok _ _ r] at held
    split at hit
    · split at hit <;> try contradiction
      next op zero =>
        cases hit
        simpa [op,zero,signed,SignedText.Op.eval] using held.symm
    next op =>
      obtain ⟨c,l,done⟩ := Option.map_eq_some_iff.mp hit
      cases done
      rw [ok _ _ l] at held
      cases mode : e.op <;> simp [mode,signed,SignedText.Op.eval] at held op ⊢ <;> omega

def guardHolds (v : Assignment) : Factor → Bool
  | .domain i => decide (0 ≤ v i)
  | .equal i j => v i == v j
  | .different i j => v i != v j
  | .less i j => decide (v i < v j)
  | .atMost i j => decide (v i ≤ v j)
  | .between l u i => decide (v l ≤ v i ∧ v i ≤ v u)
  | .define .. => true

private def read (h : Heap) : Assignment := fun i => h[i]?.getD 0

def violated (h : Heap) (f : Factor) :=
  f.ports.all (h.contains ·) && !guardHolds (read h) f

theorem check_ok {f : Factor} (ok : Agrees v h) (held : guardHolds v f = true) :
    violated h f = false := by
  unfold violated
  cases known : f.ports.all (h.contains ·) with
  | false => rfl
  | true =>
    have same : ∀ i ∈ f.ports, read h i = v i := by
      intro i here
      have has := List.all_eq_true.mp known i here
      have mem : i ∈ h := by simpa using has
      have present : h[i]? = some h[i] := Std.HashMap.getElem?_eq_some_iff.mpr ⟨mem,rfl⟩
      simp only [read,present,Option.getD_some,ok _ _ present]
    have lift : guardHolds (read h) f = guardHolds v f := by
      cases f <;> simp [Factor.ports,guardHolds] at same ⊢ <;> grind
    simp [lift,held]

-- Integer-domain checks are tautologies, but still occupy an
-- occurrence and consume a visit. A .domain factor is natural.
inductive Rule where
  | integer (i : Nat)
  | factor (f : Factor)

def Rule.ports : Rule → List Nat
  | .integer i => [i]
  | .factor f => f.ports

def Rule.holds (v : Assignment) : Rule → Prop
  | .integer _ => True
  | .factor (.define e _) => DirectedBounds.holds v e
  | .factor f => guardHolds v f = true

structure Snapshot where
  size : Nat
  delayed : Nat
  limit : Nat
  literals : Heap
  rules : Array Rule

structure Satisfies (s : Snapshot) (v : Assignment) : Prop where
  pins : Agrees v s.literals
  rules : ∀ r ∈ s.rules, Rule.holds v r

structure Index where
  source : Snapshot
  readers : Readers

def prepare (s : Snapshot) := Index.mk s (buildIndex Rule.ports s.rules.toList)

-- Queue the posted positions of each newly known original slot as
-- one block. The cursor traverses blocks in first-assignment order.
structure Trial where
  values : Heap
  pending : Array (Nat × Nat)

def jobs (p : Index) (k : Nat) := (posted p.readers k).map (k,·)

theorem jobs_eq (s : Snapshot) (k : Nat) :
    jobs (prepare s) k =
      (Separator.Incidence.subscribers Rule.ports s.rules.toList k).map (k,·) := by
  rw [jobs,prepare,Separator.Incidence.posted_eq]

def assign (p : Index) (t : Trial) (k : Nat) (z : Int) : Trial :=
  ⟨t.values.insert k z,t.pending ++ (jobs p k).toArray⟩

def begin (p : Index) (k : Nat) := assign p ⟨p.source.literals,#[]⟩ k 0

inductive Move where
  | halt (contradiction : Bool)
  | next (t : Trial)

def visit (p : Index) (t : Trial) (j : Nat) : Move :=
  match p.source.rules[j]? with
  | none => .halt false
  | some (.integer _) => .next t
  | some (.factor (.define e _)) =>
    match derive t.values e with
    | none => .next t
    | some (k,z) =>
      if z.natAbs > p.source.limit then .halt false else
      match t.values[k]? with
      | none => .next (assign p t k z)
      | some old => if old = z then .next t else .halt true
  | some (.factor f) => if violated t.values f then .halt true else .next t

def Move.preserves (v : Assignment) : Move → Prop
  | .halt b => b = false
  | .next t => Agrees v t.values

variable {p : Index} {t : Trial} {j work : Nat}

theorem visit_ok (ok : Satisfies p.source v) (prior : Agrees v t.values) :
    (visit p t j).preserves v := by
  unfold visit
  split
  · rfl
  · exact prior
  · next e b hit =>
    have held : holds v e := ok.rules _ (Array.mem_of_getElem? hit)
    split
    · exact prior
    next k z made =>
      have eq := derive_ok prior held made
      split
      · rfl
      split
      · exact prior.write eq
      next old seen =>
        rw [if_pos ((prior _ _ seen).symm.trans eq)]
        exact prior
  · next f other hit =>
    have held : guardHolds v f = true := by
      have fact := ok.rules _ (Array.mem_of_getElem? hit)
      cases f <;> try exact fact
      rfl
    simp only [check_ok prior held,Bool.false_eq_true,if_false]
    exact prior

-- A depleted allowance cannot signal a contradiction, including
-- at the exact transition where the last unit is spent.
def run (p : Index) : Nat → Trial → Nat → Bool × Nat
  | 0,_,_ => (false,0)
  | n+1,t,cursor =>
    match t.pending[cursor]? with
    | none => (false,n+1)
    | some (_,j) =>
      if n = 0 then (false,0) else
      match visit p t j with
      | .halt b => (b,n)
      | .next u => run p n u (cursor+1)

theorem run_ok (ok : Satisfies p.source v) (prior : Agrees v t.values) (cursor work) :
    (run p work t cursor).1 = false := by
  induction work generalizing t cursor with
  | zero => rfl
  | succ n ih =>
    rw [run]
    split
    · rfl
    next k j seen =>
      split
      · rfl
      have good := visit_ok (j:=j) ok prior
      split
      · next h => rw [h] at good; exact good
      next h => rw [h] at good; exact ih good _

def exclude (p : Index) (k work : Nat) : Bool × Nat :=
  run p (work-1) (begin p k) 0

theorem exclude_ok (ok : Satisfies p.source v)
    (refuted : (exclude p i work).1 = true) : v i ≠ 0 := by
  intro zero
  have test := run_ok (t:=begin p i) ok (ok.pins.write zero) 0 (work-1)
  exact Bool.false_ne_true (test.symm.trans refuted)

-- The work queue is the concatenation of whole reader lists, in
-- the order in which the corresponding wires first became known.
private def Posted (p : Index) (t : Trial) :=
  ∃ keys : List Nat, keys.Nodup ∧ (∀ i ∈ keys, ∃ z, t.values[i]? = some z) ∧
    t.pending.toList = keys.flatMap (jobs p)

private theorem begun (p i) : Posted p (begin p i) := by
  refine ⟨[i],by simp,?_,?_⟩ <;> simp [begin,assign]

private theorem Posted.fresh (ok : Posted p t) (missing : t.values[i]? = none) (z) :
    Posted p (assign p t i z) := by
  obtain ⟨xs,nd,known,queue⟩ := ok
  have absent : i ∉ xs := by
    intro mem
    obtain ⟨_,hit⟩ := known i mem
    simp [missing] at hit
  refine ⟨xs ++ [i],by simp [List.nodup_append,nd]; grind,?_,?_⟩
  · intro k mem
    by_cases same : i = k
    · subst k
      exact ⟨z,by simp [assign]⟩
    · obtain ⟨a,hit⟩ := known k (by simpa [Ne.symm same] using mem)
      exact ⟨a,by simp [assign,Std.HashMap.getElem?_insert,same,hit]⟩
  · simp [assign,queue]

private theorem Posted.next {u} (prior : Posted p t)
    (step : visit p t j = .next u) : Posted p u := by
  unfold visit at step
  split at step
  · contradiction
  · cases step; exact prior
  · split at step
    · cases step; exact prior
    next k z found =>
      split at step
      · contradiction
      split at step
      · next missing => cases step; exact prior.fresh missing z
      · split at step <;> cases step
        exact prior
  · split at step <;> cases step
    exact prior

def occurrences (s : Snapshot) :=
  (s.rules.toList.map fun r => r.ports.length).sum

private theorem Posted.bound {s : Snapshot} (ok : Posted (prepare s) t) :
    t.pending.size ≤ occurrences s := by
  obtain ⟨xs,nd,_,queue⟩ := ok
  rw [←Array.length_toList,queue,List.length_flatMap]
  simpa only [jobs,prepare,List.length_map] using
    Separator.Incidence.posted_work Rule.ports s.rules.toList nd

private theorem run_bound {s : Snapshot} (work cursor) (start : Posted (prepare s) t) :
    let left := (run (prepare s) work t cursor).2
    left ≤ work ∧ work ≤ left + (occurrences s - cursor) := by
  induction work generalizing t cursor with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    split
    · simp
    next slot job seen =>
      have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp seen).choose start.bound
      split
      · simp only; omega
      split
      · simp only; omega
      next u step =>
        have rest := ih (cursor+1) (start.next step)
        simp only at rest ⊢
        omega

-- Charge the zero assumption and at most one visit per distinct
-- (wire, rule) incidence. Every charge after setup is local.
theorem budget (s : Snapshot) (i work : Nat) :
    let left := (exclude (prepare s) i work).2
    left ≤ work ∧ work ≤ left + 1 + occurrences s := by
  have proof := run_bound (s:=s) (work-1) 0 (begun _ i)
  simp only [exclude] at *
  omega

-- The index and cache belong to one set of original rules and pins.
-- A fresh hypothesis starts from those pins, never a previous trail.
def start (s : Snapshot) (work : Nat) : Option (Index × Nat) := do
  let cost := s.size + s.delayed
  guard (cost < work)
  return (prepare s,work-cost)

structure Cache (p : Index) where
  answers : Std.HashMap Nat Bool := ∅

def ask (p : Index) (cache : Cache p) (i work : Nat) : Bool × Nat × Cache p :=
  match cache.answers[i]? with
  | some b => (b,work,cache)
  | none =>
    if work ≤ 1 then (false,0,cache) else
    let (b,left) := exclude p i work
    (b,left,⟨cache.answers.insert i b⟩)

def Cache.Sound (cache : Cache p) :=
  ∀ v, Satisfies p.source v → ∀ i, cache.answers[i]? = some true → v i ≠ 0

theorem empty (p : Index) : Cache.Sound (p:=p) {} := by simp [Cache.Sound]

theorem cached {cache : Cache p} {b} (hit : cache.answers[i]? = some b) :
    ask p cache i work = (b,work,cache) := by simp [ask,hit]

theorem ask_ok {cache next : Cache p} {b left} (good : cache.Sound)
    (step : ask p cache i work = (b,left,next)) :
    next.Sound ∧ (b = true → ∀ v, Satisfies p.source v → v i ≠ 0) := by
  unfold ask at step
  split at step
  · next hit =>
    cases step
    exact ⟨good,fun yes v ok => good v ok i (by simp [hit,yes])⟩
  · split at step
    · cases step; exact ⟨good,by simp⟩
    · cases step
      have safe : (exclude p i work).1 = true → ∀ v, Satisfies p.source v → v i ≠ 0 :=
        fun hit _ ok => exclude_ok ok hit
      refine ⟨?_,safe⟩
      intro v ok j seen
      rw [Std.HashMap.getElem?_insert] at seen
      split at seen
      · next same => exact beq_iff_eq.mp same ▸ safe (Option.some.inj seen) v ok
      · exact good v ok j seen

def Cache.enabled (cache : Cache p) (prior : Nat → Bool) (i : Nat) :=
  prior i || cache.answers[i]?.getD false

theorem Cache.nonzero {cache : Cache p} {prior : Nat → Bool} (good : cache.Sound)
    (ok : Satisfies p.source v) (base : ∀ i, prior i = true → v i ≠ 0) :
    ∀ i, cache.enabled prior i = true → v i ≠ 0 := by
  intro j hit
  rcases Bool.or_eq_true_iff.mp hit with known|probed
  · exact base j known
  · apply good v ok j
    cases h : cache.answers[j]? <;> simp_all

-- A previously stalled product may now determine its other operand.
-- Agreement on the inputs still has to come from the same snapshot.
theorem determined {cache : Cache p} {prior : Nat → Bool} {t : DirectedBounds.Table}
    {e k d w tag} (good : cache.Sound) (left : Satisfies p.source v)
    (right : Satisfies p.source w) (base : ∀ i, prior i = true → v i ≠ 0)
    (row : Rule.factor (.define e tag) ∈ p.source.rules)
    (known : ∀ j ∈ DirectedBounds.ports e, ∀ b, t[j]? = some b →
      v j = w j ∧ AffineView.Domain.allows b (v j))
    (step : DirectedBounds.infer t (cache.enabled prior) e = some (k,d)) :
    v k = w k ∧ d.allows (v k) :=
  DirectedBounds.infer_ok known (left.rules _ row) (right.rules _ row)
    (Cache.nonzero good left base) step

-- x*y = t−3 with t ≠ 3 rules out x = 0. The subtraction is
-- registered before the product. Its newly known result wakes it.
#guard Id.run do
  let s : Snapshot := ⟨5,3,3,(∅ : Heap).insert 4 3,
    #[.factor (.define ⟨.sub,3,4,2⟩ true),.factor (.define ⟨.mul,0,1,2⟩ true),
      .factor (.different 3 4)]⟩
  let some (p,work) := start s 15 | return false
  let (yes,left,seen) := ask p {} 0 work
  let (again,kept,_) := ask p seen 0 left
  let unknown := {s with rules := s.rules.set! 2 (.factor (.different 1 4))}
  return yes && again && left == 1 && kept == left &&
    !(exclude p 0 (work-1)).1 && !(exclude (prepare unknown) 0 work).1

-- A repeated operand posts one rule. An oversized result is
-- inconclusive even when its comparison would have failed.
#guard Id.run do
  let s : Snapshot := ⟨4,3,4,(∅ : Heap).insert 1 2,
    #[.factor (.define ⟨.add,0,1,2⟩ true),.factor (.define ⟨.mul,2,2,3⟩ true),
      .factor (.less 3 1)]⟩
  let p := prepare s
  return jobs p 2 == [(2,0),(2,1)] && (exclude p 0 10).1 &&
    !(exclude (prepare {s with limit := 3}) 0 10).1

-- A fixed product disagrees with the hypothetical zero immediately.
-- The same zero output with a free sibling supplies no contradiction.
#guard Id.run do
  let s : Snapshot := ⟨3,1,1,(∅ : Heap).insert 2 1,
    #[.factor (.define ⟨.mul,0,1,2⟩ true)]⟩
  return (exclude (prepare s) 1 3).1 &&
    !(exclude (prepare {s with literals := s.literals.insert 2 0}) 1 3).1

#print axioms ask_ok
#print axioms determined
#print axioms budget
#print axioms derive_ok
#print axioms visit_ok
#print axioms exclude_ok
end No.ZeroProbe
