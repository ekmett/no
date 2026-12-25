import PolynomialRow
import SourceComponents
import Grouped

/- Derive every original field from a single unpinned input. Solve
   equalities through additions and subtractions in either direction.
   Multiplication can supply a value, never an assumed inverse. -/
namespace No.PolynomialFields
open SignedText SpanRows
open SpanCheck (eval)

abbrev Table := Std.HashMap Nat Poly

def within (p : Poly) :=
  let bound := 10^(2*integerDigits)
  decide (p.x.natAbs < bound ∧ p.y.natAbs < bound ∧ p.bias.natAbs < bound)

private def field (h : Table) (a : Arg) : Option Poly :=
  match a.value with
  | some z => some (constant z)
  | none => h[a.origin]?

private def lookup (q : Query) (h : Table) (i : Nat) := q.args[i]?.bind (field h)

private def solve (q : Query) (h : Table) : Expr → Poly → Option (Nat × Poly)
  | .lit _,_ | .bin .mul ..,_ => none
  | .arg i,t => do
    let a ← q.args[i]?
    guard (a.value.isNone ∧ h[a.origin]?.isNone)
    return (a.origin,t)
  | .bin op x y,t => do
    match lowerWith (lookup q h) x with
    | some l => solve q h y (if op = .add then minus t l else minus l t)
    | none =>
      let r ← lowerWith (lookup q h) y
      solve q h x (if op = .add then minus t r else plus t r)

private def derive (q : Query) (h : Table) (a : Atom) := do
  guard (!a.less && a.negated)
  match lowerWith (lookup q h) a.left with
  | some x => solve q h a.right x
  | none => solve q h a.left (← lowerWith (lookup q h) a.right)

-- Count every unknown occurrence. Two reads of the same origin
-- are both released by the same insertion into the table.
def waiting (q : Query) (h : Table) (a : Atom) :=
  if !a.less && a.negated then
    (AnswerSupport.Components.ports q a).filter fun i => h[i]?.isNone
  else []

private abbrev Readers := Std.HashMap Nat (List (Nat × Nat))

-- A posting denotes one occurrence of one source origin in a
-- particular comparison. The reverse table records aliases even
-- when several occurrences belong to the same comparison.
private def postings (ports : List (List Nat)) (start : Nat) :=
  (ports.zipIdx start).flatMap fun (xs,j) => xs.map (·,j)

private def register (ports : List (List Nat)) : Readers :=
  (postings ports 0).groupByKey Prod.fst

private def order (a b : Nat × Nat) :=
  if a.1 = b.1 then compare a.2 b.2 else compare a.1 b.1

structure Agenda where
  count : Array Nat
  ready : Std.TreeSet (Nat × Nat) order

-- Preserve ordinary source passes even when two equations could
-- write different formulas for the same slot. An already passed
-- position is eligible at the beginning of the next pass.
private def initial (ports : List (List Nat)) : Agenda :=
  let count := (ports.map List.length).toArray
  ⟨count,(List.range count.size).foldl
    (fun s j => if count[j]? = some 1 then s.insert (0,j) else s) ∅⟩

private def release (cursor : Nat × Nat) (s : Agenda) (edge : Nat × Nat) :=
  let j := edge.2
  let n := s.count[j]?.getD 0
  let turn := if cursor.2 < j then cursor.1 else cursor.1+1
  let ready := if n = 2 then s.ready.insert (turn,j) else s.ready
  Agenda.mk (s.count.setIfInBounds j (n-1)) ready

def solveAt (q : Query) (h : Table) (j : Nat) : Option (Nat × Poly) := do
  let a ← q.atoms[j]?
  let (i,p) ← derive q h a
  guard (within p)
  return (i,p)

private theorem earlier {i j start : Nat} (lt : j < start) (ports : List (List Nat)) :
    (postings ports start).count (i,j) = 0 := by
  rw [List.count_eq_zero]
  intro mem
  obtain ⟨⟨_,m⟩,hit,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,eq⟩ := List.mem_map.mp inside
  have same : m = j := congrArg Prod.snd eq
  have := (List.mem_zipIdx hit).1
  omega

private theorem occurrences (ports : List (List Nat)) (i j start : Nat) :
    (postings ports start).count (i,start+j) = (ports[j]?.getD []).count i := by
  induction ports generalizing j start with
  | nil => simp [postings]
  | cons xs ps ih =>
    rw [postings,List.zipIdx_cons,List.flatMap_cons,List.count_append]
    cases j with
    | zero =>
      have skip := earlier (i:=i) (Nat.lt_succ_self start) ps
      unfold postings at skip
      rw [Nat.add_zero,skip,Nat.add_zero]
      simp [List.count_eq_countP,List.countP_map,Function.comp_def]
      exact List.countP_congr fun _ _ => by simp
    | succ j =>
      have missing : (xs.map (·,start)).count (i,start+(j+1)) = 0 := by
        rw [List.count_eq_zero]
        simp
      rw [missing,Nat.zero_add,show start+(j+1) = start+1+j by omega]
      exact ih j (start+1)

def subscribers (q : Query) (h : Table) (i : Nat) :=
  ((register (q.atoms.toList.map (waiting q h)))[i]?).getD []

theorem subscriber_count (q : Query) (h : Table) (i j : Nat) (a : Atom)
    (slot : q.atoms[j]? = some a) :
    (subscribers q h i).count (i,j) = (waiting q h a).count i := by
  unfold subscribers register
  rw [Grouped.lookup,List.count_filter (by simp)]
  simpa [postings,slot] using occurrences (q.atoms.toList.map (waiting q h)) i j 0

def Agenda.wake (s : Agenda) (cursor : Nat × Nat) (edges : List (Nat × Nat)) :=
  edges.foldl (release cursor) s

private theorem countdown (edges : List (Nat × Nat)) (cursor j) (s : Agenda) :
    ((s.wake cursor edges).count[j]?).getD 0 =
      (s.count[j]?).getD 0 - edges.countP (fun pair => pair.2 == j) := by
  unfold Agenda.wake
  induction edges generalizing s with
  | nil => simp
  | cons edge rest ih =>
    rw [List.foldl_cons,ih,List.countP_cons]
    by_cases same : edge.2 = j
    · by_cases live : j < s.count.size
      · simp [release,same,live]; omega
      · simp [release,same,live]
    · simp [release,same]

private theorem assigned (q h a i p) :
    waiting q (h.insert i p) a = (waiting q h a).filter fun j => j != i := by
  unfold waiting
  split
  · rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    rw [Std.HashMap.getElem?_insert]
    by_cases same : i = j
    · simp [same]
    · simp [same,Ne.symm same]
  · rfl

-- A late insertion releases every occurrence of the newly assigned
-- origin, even when other origins have been filled since indexing.
theorem wake_count {q : Query} {start h : Table} {i j : Nat} {a : Atom}
    (slot : q.atoms[j]? = some a) (missing : start[i]? = none) (fresh : h[i]? = none)
    (s : Agenda) (prior : (s.count[j]?).getD 0 = (waiting q h a).length)
    (cursor : Nat × Nat) (p : Poly) :
    ((s.wake cursor (subscribers q start i)).count[j]?).getD 0 =
      (waiting q (h.insert i p) a).length := by
  have origin : (subscribers q start i).countP (fun pair => pair.2 == j) =
      (waiting q start a).count i := by
    rw [← subscriber_count q start i j a slot,List.count_eq_countP]
    apply List.countP_congr
    intro pair mem
    rw [subscribers,register,Grouped.lookup] at mem
    have tag := beq_iff_eq.mp (List.mem_filter.mp mem).2
    simp [Prod.ext_iff,tag]
  have count : (waiting q start a).count i = (waiting q h a).count i := by
    unfold waiting
    split
    · rw [List.count_filter (by simp [missing]),List.count_filter (by simp [fresh])]
    · rfl
  rw [countdown,origin,count,prior,assigned,List.count_eq_countP]
  have parts := List.length_eq_countP_add_countP (· == i) (l:=waiting q h a)
  rw [parts,Nat.add_sub_cancel_left,List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro k _
  rw [Bool.eq_iff_iff]
  simp

private def missing (q : Query) (h : Table) (expr : Expr) :=
  ((AnswerSupport.Components.reads expr).filterMap (AnswerSupport.Components.origin q)).filter
    (fun i => h[i]?.isNone)

private theorem missing_bin (q h op x y) :
    missing q h (.bin op x y) = missing q h x ++ missing q h y := by
  simp [missing,AnswerSupport.Components.reads]

private theorem missing_arg {q : Query} {a : Arg} {i : Nat}
    (slot : q.args[i]? = some a) (h : Table) :
    missing q h (.arg i) =
      if a.value.isSome || h[a.origin]?.isSome then [] else [a.origin] := by
  have origin : AnswerSupport.Components.origin q i =
      if a.value.isSome then none else some a.origin := by
    rw [AnswerSupport.Components.origin,slot]; rfl
  cases value : a.value <;> cases found : h[a.origin]? <;>
    simp [missing,AnswerSupport.Components.reads,origin,value,found]

private theorem resolved {q h expr p} (hit : lowerWith (lookup q h) expr = some p) :
    missing q h expr = [] := by
  induction expr generalizing p with
  | lit => rfl
  | arg i =>
    simp [lowerWith,lowerBy] at hit
    obtain ⟨a,slot,read⟩ := Option.bind_eq_some_iff.mp hit
    rw [missing_arg slot]
    cases value : a.value <;> simp [field,value] at read ⊢
    exact Std.HashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨p,read⟩)
  | bin op x y left right =>
    rw [lowerWith,lowerBy] at hit
    obtain ⟨_,l,after⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,r,_⟩ := Option.bind_eq_some_iff.mp after
    rw [missing_bin,left l,right r,List.nil_append]

private theorem one_target {q h expr t i p} (hit : solve q h expr t = some (i,p)) :
    missing q h expr = [i] := by
  induction expr generalizing t with
  | lit => contradiction
  | arg j =>
    simp [solve,Option.bind_eq_some_iff,guard] at hit
    obtain ⟨a,slot,⟨free,new⟩,rfl,rfl⟩ := hit
    simp [missing_arg slot,free,new]
  | bin op x y left right =>
    rw [missing_bin]
    cases op with
    | mul => contradiction
    | add | sub =>
      rw [solve] at hit <;> try decide
      split at hit
      · next v found => rw [resolved found,right hit,List.nil_append]
      · obtain ⟨_,known,more⟩ := Option.bind_eq_some_iff.mp hit
        rw [left more,resolved known,List.append_nil]

theorem ready_origin {q h j i p} (written : solveAt q h j = some (i,p)) :
    ∃ a, q.atoms[j]? = some a ∧ waiting q h a = [i] := by
  simp [solveAt,Option.bind_eq_some_iff] at written
  obtain ⟨a,slot,_,_,derived,_,rfl,rfl⟩ := written
  refine ⟨a,slot,?_⟩
  obtain ⟨_,checked,step⟩ := Option.bind_eq_some_iff.mp derived
  have yes : (!a.less && a.negated) = true := by simpa [guard] using checked
  rw [waiting,if_pos yes,AnswerSupport.Components.ports_eq,List.filterMap_append,List.filter_append]
  change missing q h a.left ++ missing q h a.right = _
  split at step
  · next v hit => rw [resolved hit,one_target step,List.nil_append]
  · obtain ⟨_,hit,rest⟩ := Option.bind_eq_some_iff.mp step
    rw [one_target rest,resolved hit,List.append_nil]

-- Each counter can cross one only once. A second provider may
-- already have filled the slot by the time its job reaches the front.
private def propagate (q : Query) (back : Readers) : Nat → Table → Agenda → Table
  | 0,h,_ => h
  | n+1,h,s =>
    match s.ready.min? with
    | none => h
    | some cursor =>
      let next := {s with ready := s.ready.erase cursor}
      if s.count[cursor.2]? = some 1 then
        match solveAt q h cursor.2 with
        | none => propagate q back n h next
        | some (i,p) => propagate q back n (h.insert i p)
            (next.wake cursor (back[i]?.getD []))
      else propagate q back n h next

private def close (q : Query) (start : Table) :=
  let ports := q.atoms.toList.map (waiting q start)
  propagate q (register ports) q.atoms.size start (initial ports)

private def seed (i : Nat) : Table := (∅ : Table).insert i ⟨1,0,0⟩

-- Lower just one expression against its original pivot and pinned
-- parameters. Other free origins still have no value.
def lowerAt (q : Query) (i : Nat) (e : Expr) : Option Poly :=
  lowerWith (lookup q (seed i)) e

-- A stalled producer cycle may be opened at any original
-- origin. Its remaining incoming equations are still obligations.
def buildAt (q : Query) (i : Nat) : Option Row := do
  let fields ← q.args.toList.mapM (field (close q (seed i)))
  return fields.toArray

def build (q : Query) : Option Row := do
  let a ← q.args.toList.find? (·.value.isNone)
  buildAt q a.origin

variable {q : Query} {vs : Array Int} {x : Int} {h : Table}

private def Valid (vs : Array Int) (x : Int) (h : Table) :=
  ∀ (i : Nat) p, h[i]? = some p → eval p x = vs[i]?.getD 0

private theorem seed_ok (vs : Array Int) (i : Nat) : Valid vs (vs[i]?.getD 0) (seed i) := by
  intro j p found
  simp [seed,Std.HashMap.getElem?_insert] at found
  obtain ⟨rfl,rfl⟩ := found
  simp [eval,QuadraticBounds.term]

private theorem binding (size : q.args.size = vs.size) (args : Bindings q.args vs) {i : Nat} {a : Arg}
    (read : q.args[i]? = some a) :
    vs[a.origin]?.getD 0 = vs[i]?.getD 0 ∧
      ∀ z, a.value = some z → z = vs[i]?.getD 0 := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp read
  have ok : i < vs.size := size ▸ bound
  have member : (q.args[i],vs[i]) ∈ q.args.zip vs :=
    Array.mem_of_getElem (i:=i) (h:=by simp;omega) Array.getElem_zip
  obtain ⟨_,origin,pin⟩ := args _ member
  dsimp only at origin pin
  rw [origin,Array.getElem?_eq_getElem ok]
  exact ⟨rfl,fun _ fixed => Option.some.inj (fixed.symm.trans
    (pin.resolve_left (by rw [fixed]; simp)))⟩

private theorem read_bound (size : q.args.size = vs.size) (args : Bindings q.args vs)
    (known : Valid vs x h)
    (i p) (hit : lookup q h i = some p) : eval p x = vs[i]?.getD 0 := by
  obtain ⟨a,mem,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨same,pin⟩ := binding size args mem
  rw [field] at found
  split at found
  · next z value => cases found; exact (eval_constant ..).trans (pin z value)
  · exact (known _ _ found).trans same

private theorem read_ok (stmt : Statement q vs) (known : Valid vs x h)
    (i p) (hit : lookup q h i = some p) : eval p x = vs[i]?.getD 0 :=
  read_bound stmt.1 stmt.2.1 known _ _ hit

-- With no free pivot the same reader admits only closed arithmetic
-- and pinned arguments. Signed literals may occur under operations.
def closedValue (q : Query) (e : Expr) :=
  (lowerWith (lookup q ∅) e).map (eval · 0)

theorem closedValue_ok {e z} (stmt : Statement q vs) (hit : closedValue q e = some z) :
    e.eval vs = z := by
  obtain ⟨p,built,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (lowerWith_ok (read_ok stmt (by simp [Valid])) built).symm

theorem lowerAt_bound {i e p} (size : q.args.size = vs.size) (args : Bindings q.args vs)
    (hit : lowerAt q i e = some p) : eval p (vs[i]?.getD 0) = e.eval vs :=
  lowerWith_ok (read_bound size args (seed_ok vs i)) hit

theorem lowerAt_ok {i e p} (stmt : Statement q vs) (hit : lowerAt q i e = some p) :
    eval p (vs[i]?.getD 0) = e.eval vs :=
  lowerAt_bound stmt.1 stmt.2.1 hit

private theorem solve_ok (stmt : Statement q vs) (known : Valid vs x h) {e t i p}
    (target : eval t x = Expr.eval vs e)
    (hit : solve q h e t = some (i,p)) : eval p x = vs[i]?.getD 0 := by
  induction e generalizing t with
  | lit => contradiction
  | arg j =>
    simp [solve,Option.bind_eq_some_iff] at hit
    obtain ⟨a,mem,_,rfl,rfl⟩ := hit
    exact target.trans (binding stmt.1 stmt.2.1 mem).1.symm
  | bin op a b left right =>
    rw [Expr.eval] at target
    cases op with
    | mul => contradiction
    | add | sub =>
      rw [solve] at hit <;> try decide
      split at hit
      · next u read =>
        have eq := lowerWith_ok (read_ok stmt known) read
        apply right _ hit
        simp [eval_minus,Op.eval] at target ⊢
        omega
      · obtain ⟨u,read,rest⟩ := Option.bind_eq_some_iff.mp hit
        have eq := lowerWith_ok (read_ok stmt known) read
        apply left _ rest
        simp [eval_plus,eval_minus,Op.eval] at target ⊢
        omega

private theorem inserted (stmt : Statement q vs) (known : Valid vs x h)
    {j i p} (written : solveAt q h j = some (i,p)) : Valid vs x (h.insert i p) := by
  simp only [solveAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at written
  obtain ⟨a,hit,⟨i,p⟩,found,_,_,eq⟩ := written
  cases eq
  have holds := stmt.2.2 a (Array.mem_of_getElem? hit)
  have value : eval p x = vs[i]?.getD 0 := by
    obtain ⟨_,check,step⟩ := Option.bind_eq_some_iff.mp found
    have state : a.less = false ∧ a.negated = true := by simpa [guard] using check
    have agree : a.left.eval vs = a.right.eval vs := by
      simpa [Atom.holds,state.1,state.2] using holds
    split at step
    · next u read =>
      exact solve_ok stmt known ((lowerWith_ok (read_ok stmt known) read).trans agree) step
    · obtain ⟨u,read,last⟩ := Option.bind_eq_some_iff.mp step
      exact solve_ok stmt known ((lowerWith_ok (read_ok stmt known) read).trans agree.symm) last
  intro k v get
  rw [Std.HashMap.getElem?_insert] at get
  split at get
  · next same => cases get; simpa using (beq_iff_eq.mp same ▸ value : eval p x = vs[k]?.getD 0)
  · exact known _ _ get

private theorem preserved (stmt : Statement q vs) (back n s) (known : Valid vs x h) :
    Valid vs x (propagate q back n h s) := by
  induction n generalizing h s with
  | zero => exact known
  | succ n ih =>
    rw [propagate]
    split
    · exact known
    split
    · split
      · exact ih _ known
      · next hit => exact ih _ (inserted stmt known hit)
    · exact ih _ known

private theorem mapped {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (hit : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ i : Nat, xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys with
  | nil => cases hit; simp
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hit
    obtain ⟨y,read,b,more,rfl⟩ := hit
    obtain ⟨len,holds⟩ := ih more
    refine ⟨by simp [len],fun i => ?_⟩
    cases i <;> simp [read,holds]

theorem coversAt {i r} (built : buildAt q i = some r) (stmt : Statement q vs) :
    values r (vs[i]?.getD 0) = vs := by
  simp only [buildAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at built
  obtain ⟨fs,complete,rfl⟩ := built
  have done : Valid vs (vs[i]?.getD 0) (close q (seed i)) := preserved stmt _ _ _ (seed_ok vs i)
  have reads := read_ok stmt done
  obtain ⟨len,hit⟩ := mapped complete
  apply Array.ext (by simp [values,len,stmt.1])
  intro i hi hv
  have bound : i < fs.length := by simpa [values] using hi
  have eq := hit i
  rw [Array.getElem?_toList,List.getElem?_eq_getElem bound] at eq
  simpa [values,bound,hv] using reads _ _ eq

theorem covers {r} (built : build q = some r) (stmt : Statement q vs) :
    ∃ t, values r t = vs := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp built
  exact ⟨_,coversAt hit stmt⟩

#print axioms lowerAt_ok
#print axioms coversAt
#print axioms subscriber_count
#print axioms wake_count
#print axioms ready_origin
#print axioms covers
end No.PolynomialFields
