import RunIntersection
import ProbeValues
import ReaderIndex
import DirectedBounds
import Incidence

/- Test a possible zero divisor at its original wire. A contradiction
   must come from an actual equality or a fully known comparison.
   Remaining unknown wires have no assumed default value. -/
namespace No.ZeroProbe
open AffineView (Assignment)
open Separator.Incidence (Factor Readers posted buildIndex)
open DirectedBounds (holds)
open Plane (constant)

variable {v : Assignment} {r : Parameters} {i : Nat} {h : Store}

def guardHolds (v : Assignment) : Factor → Bool
  | .domain i => decide (0 ≤ v i)
  | .equal i j => v i == v j
  | .different i j => v i != v j
  | .less i j => decide (v i < v j)
  | .atMost i j => decide (v i ≤ v j)
  | .between l u i => decide (v l ≤ v i ∧ v i ≤ v u)
  | .define .. => true

-- Comparisons are translation invariant. Read only the constant
-- terms when every operand has the same nonconstant part. A natural
-- domain test compares against zero and requires a genuine constant.
private def read (h : Store) : Assignment :=
  fun i => ((h.get i).map Plane.base).getD 0

private def comparable (h : Store) (f : Factor) :=
  (f.ports.head?.bind h.get).any fun a =>
    f.ports.all fun i => (h.get i).any a.parallel

def violated (h : Store) (f : Factor) :=
  match f with
  | .domain i => (h.read i).any fun z => decide (z < 0)
  | _ => comparable h f && !guardHolds (read h) f

private theorem translates {f : Factor} (ok : Represents v r h)
    (all : comparable h f = true) :
    ∃ shift, ∀ i ∈ f.ports, v i = read h i + shift := by
  obtain ⟨a,_,same⟩ := (Option.any_eq_true ..).mp all
  refine ⟨a.eval r.1 r.2 - a.base,?_⟩
  intro i here
  obtain ⟨b,seen,equal⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp same i here)
  have eq := Plane.parallel_ok equal r.1 r.2
  simp only [read,seen,Option.map_some,Option.getD_some,←ok _ _ seen]
  omega

theorem check_ok {f : Factor} (ok : Represents v r h) (held : guardHolds v f = true) :
    violated h f = false := by
  unfold violated
  split
  · next i =>
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨z,known,neg⟩ := (Option.any_eq_true ..).mp hit
    simp [guardHolds,ok.read known] at held
    exact (Int.not_lt.mpr held) (of_decide_eq_true neg)
  · next _ other =>
    cases agree : comparable h f with
    | false => rfl
    | true =>
      obtain ⟨c,eq⟩ := translates ok agree
      cases f <;> simp [guardHolds,Factor.ports] at held other eq ⊢ <;> grind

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
  values : Store
  pending : Array (Nat × Nat)

def jobs (p : Index) (k : Nat) := (posted p.readers k).map (k,·)

theorem jobs_eq (s : Snapshot) (k : Nat) :
    jobs (prepare s) k =
      (Separator.Incidence.subscribers Rule.ports s.rules.toList k).map (k,·) := by
  rw [jobs,prepare,Separator.Incidence.posted_eq]

def assign (p : Index) (t : Trial) (k : Nat) (z : Plane) : Trial :=
  ⟨t.values.put k z,t.pending ++ (jobs p k).toArray⟩

private def blank (p : Index) : Trial := ⟨{pins := p.source.literals},#[]⟩

private def fixed (p : Index) (k : Nat) (x : Int) := assign p (blank p) k (constant x)

def begin (p : Index) (k : Nat) := fixed p k 0

private def along (f : Progression) : Plane :=
  ⟨SpanRows.constant 0,⟨f.step,0,f.offset⟩⟩

private def identity := along RankedRuns.identity
private def variableY : Plane := ⟨SpanRows.constant 1,SpanRows.constant 0⟩

private theorem along_eval (f t y) : (along f).eval t y = f.eval t := by
  simp [along,Plane.eval,SpanRows.constant,SpanCheck.eval,QuadraticBounds.term,
    Progression.eval,Int.add_comm]

def paired (p : Index) (pivot : Nat) (value : Int) (input : Nat) :=
  assign p (fixed p pivot value) input identity

-- The two pivots range over the same integer parameter while the
-- unobserved input remains a separate indeterminate.
def lines (p : Index) (left right input : Nat) (l r : Progression) :=
  let first := assign p (blank p) left (along l)
  assign p (assign p first right (along r)) input variableY

def related (p : Index) (left right input : Nat) (f : AffineView.View) :=
  lines p left right input (RankedRuns.affine f) RankedRuns.identity

inductive Move where
  | halt (contradiction : Bool)
  | next (t : Trial)

def visit (p : Index) (t : Trial) (j : Nat) : Move :=
  match p.source.rules[j]? with
  | none => .halt false
  | some (.integer _) => .next t
  | some (.factor (.define e _)) =>
    match derive t.values e p.source.limit with
    | .wait => .next t
    | .stop => .halt false
    | .conflict => .halt true
    | .value k z =>
      if !(Plane.fits p.source.limit z) then .halt false else
      match t.values.get k with
      | none => .next (assign p t k z)
      | some old => if Plane.clash old z then .halt true else .next t
  | some (.factor f) => if violated t.values f then .halt true else .next t

def Move.preserves (v : Assignment) (r : Parameters) : Move → Prop
  | .halt b => b = false
  | .next t => Represents v r t.values

variable {p : Index} {t : Trial} {j work : Nat}

theorem visit_ok (ok : Satisfies p.source v) (prior : Represents v r t.values) :
    (visit p t j).preserves v r := by
  unfold visit
  split
  · rfl
  · exact prior
  · next e b hit =>
    have held : holds v e := ok.rules _ (Array.mem_of_getElem? hit)
    split
    · exact prior
    · rfl
    · next bad =>
      have sound := derive_ok (limit:=p.source.limit) prior held
      rw [bad] at sound
      exact (show False from sound).elim
    next k z made =>
      have eq := derive_ok (limit:=p.source.limit) prior held
      rw [made] at eq
      change z.eval r.1 r.2 = v k at eq
      split
      · rfl
      split
      · exact prior.write eq
      next old seen =>
        simp only [Plane.same ((prior _ _ seen).trans eq.symm),Bool.false_eq_true,if_false]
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

theorem run_ok (ok : Satisfies p.source v) (prior : Represents v r t.values) (cursor work) :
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

-- A paid conflict needs positive leftover credit, independently
-- of whether the original snapshot has witnesses.
theorem run_exhausted (p : Index) (work : Nat) (t : Trial) (cursor : Nat)
    (spent : (run p work t cursor).2 = 0) : (run p work t cursor).1 = false := by
  induction work generalizing t cursor with
  | zero => rfl
  | succ n ih =>
    rw [run] at spent ⊢
    cases slot : t.pending[cursor]? with
    | none => simp [slot] at spent
    | some pair =>
      obtain ⟨k,j⟩ := pair
      by_cases exhausted : n = 0
      · simp [exhausted]
      · simp only [slot,if_neg exhausted] at spent ⊢
        cases action : visit p t j with
        | halt b => simp [action,exhausted] at spent
        | next u =>
          rw [action] at spent
          exact ih _ _ spent

-- A failed hypothesis refutes the chosen value only. The queue
-- begins from the original literals each time.
def refutes (p : Index) (k : Nat) (x : Int) (work : Nat) : Bool × Nat :=
  run p (work-1) (fixed p k x) 0

theorem refutes_ok (ok : Satisfies p.source v) {x}
    (refuted : (refutes p i x work).1 = true) : v i ≠ x := by
  intro eq
  have seed := (initial ok.pins (0,0)).write (i:=i) ((Plane.eval_constant x _ _).trans eq.symm)
  have test := run_ok (t:=fixed p i x) ok seed 0 (work-1)
  exact Bool.false_ne_true (test.symm.trans refuted)

def exclude (p : Index) (k work : Nat) := refutes p k 0 work

theorem exclude_ok (ok : Satisfies p.source v)
    (refuted : (exclude p i work).1 = true) : v i ≠ 0 :=
  refutes_ok ok refuted

-- Fix one possible pivot value while keeping the original unassigned
-- input as a variable. Distinct coefficients alone cannot refute it.
def singular (p : Index) (pivot : Nat) (value : Int) (input work : Nat) : Bool × Nat :=
  if pivot = input then (false,work)
  else run p (work-2) (paired p pivot value input) 0

theorem singular_ok {pivot value input} (ok : Satisfies p.source v)
    (refuted : (singular p pivot value input work).1 = true) : v pivot ≠ value := by
  intro eq
  unfold singular at refuted
  split at refuted <;> try contradiction
  have atPivot := (initial ok.pins (v input,0)).write (i:=pivot)
    ((Plane.eval_constant value _ _).trans eq.symm)
  have ident : identity.eval (v input) 0 = v input := by simp [identity,along_eval]
  have test := run_ok (t:=paired p pivot value input) ok (atPivot.write (i:=input) ident) 0 (work-2)
  exact Bool.false_ne_true (test.symm.trans refuted)

def excludeLines (p : Index) (i j input : Nat) (l r : Progression) (work : Nat) : Bool × Nat :=
  if i = j ∨ i = input ∨ j = input then (false,work)
  else run p (work-3) (lines p i j input l r) 0

theorem excludeLines_ok {input l h} (ok : Satisfies p.source v)
    (excluded : (excludeLines p i j input l h work).1 = true)
    (t : Int) (eq : v i = l.eval t) : v j ≠ h.eval t := by
  intro other
  unfold excludeLines at excluded
  split at excluded <;> try contradiction
  have first := (initial ok.pins (t,v input)).write (i:=i) ((along_eval l _ _).trans eq.symm)
  have second := first.write (i:=j) ((along_eval h _ _).trans other.symm)
  have tail := second.write (i:=input) (f:=variableY)
    (by simp [variableY,Plane.eval,SpanRows.eval_constant])
  have test := run_ok (t:=lines p i j input l h) ok tail 0 (work-3)
  exact Bool.false_ne_true (test.symm.trans excluded)

def diagonal (p : Index) (i j input : Nat) (f : AffineView.View) (work : Nat) :=
  excludeLines p i j input (RankedRuns.affine f) RankedRuns.identity work

theorem diagonal_ok {input f} (ok : Satisfies p.source v)
    (excluded : (diagonal p i j input f work).1 = true) : v i ≠ f.eval (v j) := by
  intro eq
  unfold diagonal at excluded
  exact excludeLines_ok ok excluded (v j) (by simpa using eq) (by simp)

-- The work queue is the concatenation of whole reader lists, in
-- the order in which the corresponding wires first became known.
private def Posted (p : Index) (t : Trial) :=
  ∃ keys : List Nat, keys.Nodup ∧ (∀ i ∈ keys, ∃ z, t.values.localValues[i]? = some z) ∧
    t.pending.toList = keys.flatMap (jobs p)

private theorem begun (p i x) : Posted p (fixed p i x) := by
  refine ⟨[i],by simp,?_,?_⟩ <;> simp [fixed,assign,Store.put,blank]

private theorem Posted.fresh (ok : Posted p t) (missing : t.values.localValues[i]? = none) (z) :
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
      exact ⟨z,by simp [assign,Store.put]⟩
    · obtain ⟨a,hit⟩ := known k (by simpa [Ne.symm same] using mem)
      exact ⟨a,by simp [assign,Store.put,Std.HashMap.getElem?_insert,same,hit]⟩
  · simp [assign,queue]

private theorem Posted.next {u} (prior : Posted p t)
    (step : visit p t j = .next u) : Posted p u := by
  unfold visit at step
  split at step
  · contradiction
  · cases step; exact prior
  · split at step
    · cases step; exact prior
    · contradiction
    · contradiction
    next k z found =>
      split at step
      · contradiction
      split at step
      · next missing =>
        cases step
        apply prior.fresh
        unfold Store.get at missing
        split at missing <;> first | contradiction | exact missing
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

-- Charge the fixed value and at most one visit per distinct
-- (wire, rule) incidence. Every charge after setup is local.
theorem refutes_budget (s : Snapshot) (i : Nat) (x : Int) (work : Nat) :
    let left := (refutes (prepare s) i x work).2
    left ≤ work ∧ work ≤ left + 1 + occurrences s := by
  have proof := run_bound (s:=s) (work-1) 0 (begun _ i x)
  simp only [refutes] at *
  omega

theorem budget (s : Snapshot) (i work : Nat) :
    let left := (exclude (prepare s) i work).2
    left ≤ work ∧ work ≤ left + 1 + occurrences s :=
  refutes_budget s i 0 work

theorem singular_budget (s : Snapshot) (pivot : Nat) (value : Int) (input work : Nat) :
    let left := (singular (prepare s) pivot value input work).2
    left ≤ work ∧ work ≤ left + 2 + occurrences s := by
  unfold singular
  split
  · simp; omega
  next different =>
    have first := begun (prepare s) pivot value
    have second : Posted (prepare s) (paired (prepare s) pivot value input) :=
      first.fresh (by simp [fixed,blank,assign,Store.put,different]) _
    have proof := run_bound (work-2) 0 second
    simp only at *
    omega

theorem lines_budget (s : Snapshot) (i j input : Nat) (l h : Progression) (work) :
    let left := (excludeLines (prepare s) i j input l h work).2
    left ≤ work ∧ work ≤ left + 3 + occurrences s := by
  unfold excludeLines
  split
  · simp; omega
  next different =>
    have ij : i ≠ j := by omega
    have ix : i ≠ input := by omega
    have jx : j ≠ input := by omega
    have first : Posted (prepare s) (assign (prepare s) (blank (prepare s)) i (along l)) :=
      ⟨[i],by simp,by simp [assign,Store.put],by simp [blank,assign]⟩
    have second := first.fresh (i:=j) (by simp [blank,assign,Store.put,ij]) (along h)
    have third : Posted (prepare s) (lines (prepare s) i j input l h) :=
      second.fresh (by simp [blank,assign,Store.put,ix,jx]) variableY
    have proof := run_bound (work-3) 0 third
    simp only at *
    omega

theorem diagonal_budget (s : Snapshot) (i j input : Nat) (f : AffineView.View) (work) :
    let left := (diagonal (prepare s) i j input f work).2
    left ≤ work ∧ work ≤ left + 3 + occurrences s := by
  exact lines_budget ..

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

-- A nonintegral inverse needs one paid visit. The negative exact
-- quotient wakes the natural guard on the previously unknown input.
-- With one symbolic port either orientation stays unresolved.
#guard Id.run do
  let trial (d n : Int) (limit work : Nat) :=
    let s : Snapshot := ⟨3,2,limit,(∅ : Heap).insert 2 n,
      #[.factor (.define ⟨.mul,1,0,2⟩ true),.factor (.domain 1)]⟩
    refutes (prepare s) 0 d work
  let s : Snapshot := ⟨3,1,8,∅,#[.factor (.define ⟨.mul,0,1,2⟩ true)]⟩
  let p := prepare s
  return trial (-2) 5 8 3 == (true,1) && trial (-2) 5 8 2 == (false,0) &&
    trial (-2) 5 4 3 == (false,1) && !(trial 0 0 8 8).1 &&
    (trial (-2) 6 8 5).1 && !(trial (-2) (-6) 8 5).1 &&
    !(singular p 0 2 2 8).1 && !(singular p 2 5 0 8).1

#print axioms excludeLines_ok
#print axioms lines_budget
#print axioms diagonal_budget
#print axioms diagonal_ok
#print axioms singular_budget
#print axioms singular_ok
#print axioms ask_ok
#print axioms determined
#print axioms budget
#print axioms derive_ok
#print axioms visit_ok
#print axioms run_exhausted
#print axioms refutes_ok
#print axioms refutes_budget
#print axioms exclude_ok
end No.ZeroProbe
