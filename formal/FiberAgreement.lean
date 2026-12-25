import FiberRecovery
import ProducerBoundary

/- Reconstruct the marked slots before a shared-input test from the
   original finite axes and original producer visits. A mark asserts
   agreement of two solutions. It never asserts either solution exists. -/
namespace No.Fiber
open AffineView (Assignment View)
open RankedRuns (Span)
open Separator (Producer)
open DirectedBounds.Attachment (Move)

-- The initial marks come only from the original pivot ranges.
-- The caller's proposed marked bitmap is discarded on entry.
def Data.withMarks (s : Data) (extra : Std.HashSet Nat) : Data :=
  {s with marked := fun i => (s.runs i).isSome || extra.contains i}

structure Frontier (p : ZeroProbe.Index) where
  extra : Std.HashSet Nat := ∅
  cache : ZeroProbe.Cache p := {}
  left : Nat

private def request (s : Data) (e : Producer) : Option (Nat × Option Nat) :=
  match s.fixed e.x,s.fixed e.y,s.fixed e.z with
  | true,true,false => some (e.z,none)
  | true,false,true => some (e.y,if e.op = .mul then some e.x else none)
  | false,true,true => some (e.x,if e.op = .mul then some e.y else none)
  | false,false,true => if e.x = e.y ∧ e.op = .add then some (e.x,none) else none
  | _,_,_ => none

-- A known multiplier can still vanish. Try its literal or the
-- preimage of zero in the original pivot runs, then use the shared
-- zero probe with the cache for this exact snapshot.
private def away (s : Data) (i : Nat) : Bool :=
  (s.chart i).any fun c => (s.runs c.pivot).any fun rs =>
    (RankedRuns.rank rs (c.seed.eval (c.view.inverse.eval 0))).isNone

private def ask (s : Data) (cache : ZeroProbe.Cache s.index) (work : Nat) :
    Option Nat → Bool × Nat × ZeroProbe.Cache s.index
  | none => (true,work,cache)
  | some i =>
    match s.index.source.literals[i]? with
    | some k => (k != 0,work,cache)
    | none => if away s i then (true,work,cache) else ZeroProbe.ask s.index cache i work

def advance (s : Data) (p : Frontier s.index) (j : Nat) : Option (Frontier s.index) := do
  guard (1 < p.left)
  let e ← WriterBounds.writer s.index.source j
  let some (k,need) := request (s.withMarks p.extra) e | return {p with left := p.left-1}
  let (allow,left,cache) := ask s p.cache (p.left-1) need
  guard (0 < left)
  return ⟨if allow then p.extra.insert k else p.extra,cache,left⟩

variable {s : Data} {v w : Assignment} {p t : Frontier s.index}
  {i j k work : Nat} {e : Producer} {need : Option Nat}

private theorem request_ok (hit : request s e = some (k,need))
    (nz : ∀ i ∈ need, v i ≠ 0) : Move v (fun i => s.fixed i = true) e k := by
  unfold request at hit
  split at hit <;> try contradiction
  · cases hit; exact .forward ‹_› ‹_›
  · cases hit
    exact .right ‹_› ‹_› fun mul => nz _ (by simp [mul])
  · cases hit
    exact .left ‹_› ‹_› fun mul => nz _ (by simp [mul])
  · split at hit <;> try contradiction
    next same => cases hit; exact .twice same.2 same.1 ‹_›

private theorem away_ok (ok : Pair (s.withMarks p.extra) v w) (hit : away s i) :
    v i ≠ 0 := by
  obtain ⟨c,view,yes⟩ := (Option.any_eq_true ..).mp hit
  obtain ⟨rs,range,absent⟩ := (Option.any_eq_true ..).mp yes
  obtain ⟨normal,inside⟩ := ok.covered _ _ range
  obtain ⟨x,first,last⟩ := ok.projected _ _ view
  rw [last]
  exact (LateChoice.rank_zero_iff normal c.seed c.view).mp
    (Option.isNone_iff_eq_none.mp absent) x (first ▸ inside)

private theorem fixed_ok {d : Data} (ok : Pair d v w) :
    ∀ i, d.fixed i = true → v i = w i := by
  intro a hit
  rcases Bool.or_eq_true_iff.mp hit with mark|pin
  · exact ok.agree _ mark
  obtain ⟨z,slot⟩ := Option.isSome_iff_exists.mp pin
  exact (ok.first.pins _ _ slot).trans (ok.second.pins _ _ slot).symm

private theorem ask_ok (indexed : s.index = ZeroProbe.prepare s.index.source)
    (ok : Pair (s.withMarks p.extra) v w) (sound : p.cache.Sound)
    {allowed left next} (hit : ask s p.cache work need = (allowed,left,next)) :
    next.Sound ∧ left ≤ work ∧ (allowed = true → ∀ i ∈ need, v i ≠ 0) := by
  cases need with
  | none => cases hit;exact ⟨sound,Nat.le_refl _,by simp⟩
  | some a =>
    rw [ask] at hit
    split at hit
    · next val pin =>
      cases hit
      exact ⟨sound,Nat.le_refl _,by simp [ok.first.pins _ _ pin]⟩
    split at hit
    · next safe => cases hit;exact ⟨sound,Nat.le_refl _,by simp [away_ok ok safe]⟩
    obtain ⟨valid,nonzero⟩ := ZeroProbe.ask_ok sound hit
    refine ⟨valid,?_,?_⟩
    · have bound : (ZeroProbe.exclude s.index a work).2 ≤ work := by
        rw [indexed];exact (ZeroProbe.budget ..).1
      unfold ZeroProbe.ask at hit
      split at hit
      · cases hit;exact Nat.le_refl _
      split at hit <;> cases hit <;> first | exact bound | exact Nat.zero_le _
    · intro yes i member
      have eq : a = i := Option.some.inj member
      exact eq ▸ nonzero yes v ok.first

structure Valid (s : Data) (v w : Assignment) (p : Frontier s.index) : Prop where
  agreement : Pair (s.withMarks p.extra) v w
  sound : p.cache.Sound

theorem advance_ok (indexed : s.index = ZeroProbe.prepare s.index.source)
    (ok : Valid s v w p) (read : advance s p j = some t) :
    Valid s v w t ∧ t.left + 1 ≤ p.left := by
  unfold advance at read
  obtain ⟨_,enough,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨row,pos,done⟩ := Option.bind_eq_some_iff.mp rest
  have room : 1 < p.left := by simpa [guard] using enough
  split at done
  · next k need target =>
    cases test : ask s p.cache (p.left - 1) need with
    | mk allowed pair =>
      obtain ⟨left,next⟩ := pair
      rw [test] at done
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      have current := ok.agreement
      obtain ⟨sound,bound,nonzero⟩ := ask_ok indexed current ok.sound test
      refine ⟨⟨?_,sound⟩,by dsimp;omega⟩
      refine ⟨current.first,current.second,?_,current.projected,current.produced,current.covered⟩
      cases allowed with
      | false => exact current.agree
      | true =>
        have fire := request_ok target (nonzero rfl)
        have same := fire.agree (WriterBounds.holds_of_writer current.first pos)
          (WriterBounds.holds_of_writer current.second pos) (fixed_ok current)
        intro i mem
        by_cases eq : k = i
        · exact eq ▸ same
        · exact current.agree _ (by simpa [Data.withMarks,eq] using mem)
  · cases done
    exact ⟨⟨ok.agreement,ok.sound⟩,by dsimp;omega⟩

def mark (s : Data) (work : Nat) (pops : List Nat) : Option (Frontier s.index) :=
  pops.foldlM (advance s) {left := work}

theorem mark_ok (indexed : s.index = ZeroProbe.prepare s.index.source)
    (base : Pair (s.withMarks ∅) v w) {pops} (ok : mark s work pops = some t) :
    Valid s v w t ∧ t.left + pops.length ≤ work := by
  suffices ∀ p : Frontier s.index, Valid s v w p →
      pops.foldlM (advance s) p = some t → Valid s v w t ∧ t.left + pops.length ≤ p.left from
    this {left := work} ⟨base,ZeroProbe.empty _⟩ ok
  clear ok
  induction pops with
  | nil =>
    intro p good done
    cases done
    exact ⟨good,Nat.le_refl _⟩
  | cons j js ih =>
    intro p good done
    obtain ⟨p',hit,tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨next,spent⟩ := advance_ok indexed good hit
    obtain ⟨final,rest⟩ := ih p' next tail
    exact ⟨final,by rw [List.length_cons];omega⟩

-- An arithmetic output is never an independent input, even when
-- it has no currently enabled writer. Keep its original heap address.
private def outputs (s : Data) :=
  Std.HashSet.ofList ((List.range s.index.source.rules.size).filterMap fun i =>
    (WriterBounds.writer s.index.source i).map Producer.z)

def missing (s : Data) (free : List Nat) :=
  let written := outputs s
  free.filter fun i => !s.fixed i && decide (i ∉ written)

theorem missing_iff {free : List Nat} :
    i ∈ missing s free ↔ i ∈ free ∧ s.fixed i = false ∧
      ∀ j e, WriterBounds.writer s.index.source j = some e → e.z ≠ i := by
  have written : i ∈ outputs s ↔ ∃ j e, WriterBounds.writer s.index.source j = some e ∧
      e.z = i := by
    simp only [outputs,Std.HashSet.mem_ofList,List.contains_iff,List.mem_filterMap,List.mem_range,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨j,_,hit⟩
      exact ⟨j,hit⟩
    · rintro ⟨j,e,row,rfl⟩
      refine ⟨j,?_,e,row,rfl⟩
      obtain ⟨_,pos,_⟩ := Option.bind_eq_some_iff.mp row
      exact (Array.getElem?_eq_some_iff.mp pos).choose
  simp [missing,written]

-- Positions in the discovery prefix and the two observations refer
-- to the same source array. The credit is measured at the collision,
-- after any earlier proposals or retries have spent their work.
structure Proposal where
  pops : List Nat
  labels : List Nat
  collision : Nat
  credit : Nat
  writers : List Nat

def Proposal.check (r : Proposal) (s : Data) (free : List Nat) (work : Nat) :
    Option (Nat × DirectedBounds.Table) := do
  let (index,left) ← ZeroProbe.start s.index.source work
  let source := {s with index := index}
  let p ← mark source left r.pops
  let cost := index.source.size + index.source.rules.size + r.labels.length + 1
  guard (0 < r.credit ∧ cost + r.credit ≤ p.left)
  let data := source.withMarks p.extra
  let [input] := missing data free | failure
  return (input,← certify data input r.labels r.collision r.credit free r.writers)

-- The only agreement supplied by the caller concerns the chosen
-- pivots. The result includes every requested original position.
-- The work bound covers the prefix up to the collision.
theorem Proposal.checked {r : Proposal} {input free table}
    (axes : Pair (s.withMarks ∅) v w) (hit : r.check s free work = some (input,table)) :
    (s.index.source.size + s.index.source.delayed + r.pops.length +
      s.index.source.size + s.index.source.rules.size + r.labels.length + 1 + r.credit ≤ work) ∧
    input ∈ free ∧ (∀ j e, WriterBounds.writer s.index.source j = some e → e.z ≠ input) ∧
    v input = w input ∧
    ∀ i ∈ free, v i = w i ∧ DirectedBounds.Bounded table v i ∧
      (v i).natAbs ≤ s.index.source.limit := by
  obtain ⟨⟨index,left⟩,start,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,enough,done⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨setup,balance⟩ := Prod.mk.inj (Option.some.inj done)
  subst index left
  obtain ⟨f,used,rest⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,room,certificate⟩ := Option.bind_eq_some_iff.mp rest
  have prepared : Pair ({s with index := ZeroProbe.prepare s.index.source}.withMarks ∅) v w :=
    ⟨axes.first,axes.second,axes.agree,axes.projected,axes.produced,axes.covered⟩
  obtain ⟨ready,spent⟩ := mark_ok rfl prepared used
  dsimp only at certificate
  split at certificate <;> try contradiction
  next i choices =>
    obtain ⟨_,result,eq⟩ := Option.bind_eq_some_iff.mp certificate
    cases eq
    obtain ⟨recovered,full,_⟩ := certified ready.agreement result
    have occurs := List.mem_cons_self (a:=input) (l:=[])
    rw [← choices] at occurs
    have slot := missing_iff.mp occurs
    refine ⟨?_,slot.1,slot.2.2,recovered,full⟩
    simp [guard,ZeroProbe.prepare] at enough room
    omega

-- One excluded root does not settle a quadratic. x²*y = y+z has
-- two possible singular pivots. The guard on z rules out both.
#guard Id.run do
  let id : View := ⟨false,0⟩
  let query := fun guardIndex holes owners =>
    let pins := (∅ : ZeroProbe.Heap).insert 5 0
    let snap : ZeroProbe.Snapshot := ⟨7,4,10,pins,
      #[.factor (.define ⟨.mul,0,0,3⟩ true),.factor (.define ⟨.mul,3,1,4⟩ true),
        .factor (.define ⟨.add,1,2,4⟩ true),.factor (.different guardIndex 5)]⟩
    let c : Local := ⟨1,QuadraticOrigin.store 2 1 ⟨0,1,0⟩⟩
    Data.mk (ZeroProbe.prepare snap) (fun _ => true)
      (fun i => if i = 3 then none else some ⟨i,id,id⟩)
      (fun i => if i = 0 then some holes else if i = 2 then some [⟨-2,2⟩] else none)
      owners (fun i => if i = 3 then some c else none) 0
  let left : List Span := [⟨-2,-2⟩,⟨0,2⟩]
  let all : List Span := [⟨-2,2⟩]
  let trial : Proposal := ⟨[2,1,0,1],[1],2,100,[0,1,2]⟩
  let run := fun p s => Proposal.check p s [0,1,2,3,4] 200
  let valid := query 2 all #[2,0]
  let some (slot,_) := run trial valid | return false
  -- Neither a stale positive bitmap nor an unrelated writer can
  -- supply the square. Processing the producer first also works.
  return slot == 1 && (run {trial with pops := [0,1,2]} valid).isSome &&
    (run {trial with pops := [2,1]} valid).isNone &&
    (run trial (query 1 left #[2,0])).isNone && (run trial (query 2 all #[2,6])).isNone

-- 2*x*y = 3*z*y. The only potential obstruction to y = 0 is a
-- common pair x=3*t, z=2*t. A missing x rank can remove the last
-- pair. With a surviving pair the original guard must do so.
#guard Id.run do
  let id : View := ⟨false,0⟩
  let model := fun xs test =>
    let pins := ((∅ : ZeroProbe.Heap).insert 6 2).insert 7 3
    let snap : ZeroProbe.Snapshot := ⟨8,5,16,pins,
      #[.factor (.define ⟨.mul,0,6,3⟩ true),.factor (.define ⟨.mul,2,7,4⟩ true),
        .factor (.define ⟨.mul,3,1,5⟩ true),.factor (.define ⟨.mul,4,1,5⟩ true),test]⟩
    Data.mk (ZeroProbe.prepare snap) (fun _ => false)
      (fun i => if i = 0 ∨ i = 2 then some ⟨i,id,id⟩ else none)
      (fun i => if i = 0 then some xs else if i = 2 then some [⟨-2,2⟩] else none) #[0,2]
      (fun i => if i = 3 then some ⟨0,⟨⟨2,0,0⟩,0,0⟩⟩
        else if i = 4 then some ⟨1,⟨⟨3,0,0⟩,0,0⟩⟩ else none) 0
  let nx : List Span := [⟨-2,-1⟩,⟨1,2⟩]
  let wide : List Span := [⟨-4,-1⟩,⟨1,2⟩]
  let run := fun xs test =>
    let p : Proposal := ⟨[0,1],[2],3,80,[0,1,2,3]⟩
    p.check (model xs test) [0,1,2,3,4,5] 200
  return (run nx (.integer 0)).isSome && (run wide (.integer 0)).isNone &&
    (run wide (.factor (.different 3 4))).isSome

-- A single zero test serves two inverse products at the same source
-- multiplier. Reusing a failed test must leave both targets unknown.
#guard Id.run do
  let test := fun guardId => Id.run do
    let snap : ZeroProbe.Snapshot := ⟨6,3,10,(∅ : ZeroProbe.Heap).insert 5 0,
      #[.factor (.define ⟨.mul,0,1,3⟩ true),.factor (.define ⟨.mul,0,2,4⟩ true),
        .factor (.different guardId 5)]⟩
    let s := Data.mk (ZeroProbe.prepare snap) (fun _ => false) (fun _ => none)
      (fun i => if [0,3,4].contains i then some [⟨-2,2⟩] else none) #[] (fun _ => none) 0
    let some first := advance s {left := 50} 0 | return none
    let some next := advance s first 1 | return none
    if next.left + 1 != first.left then return none
    return some (next.extra.contains 1,next.extra.contains 2)
  return test 3 == some (true,true) && test 1 == some (false,false)

#print axioms advance_ok
#print axioms mark_ok
#print axioms missing_iff
#print axioms Proposal.checked
end No.Fiber
