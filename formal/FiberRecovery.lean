import WriterBounds
import FiberCross

/- Check a proposed difference argument for an original input.
   Every update names its actual equation. The proof is independent
   of the order that discovered the repeated observation. -/
namespace No.Fiber
open AffineView (Assignment Domain View)
open ZeroProbe (Rule singular)
open RankedRuns (Span)

def seed (input : Nat) (center : Int) : Labels :=
  (∅ : Labels).insert input ⟨.literal 1,⟨some center,some center,[]⟩⟩

def Data.observe (s : Data) (cells : Labels) (j : Nat) : Option (Nat × Label) := do
  let someRule ← s.index.source.rules[j]?
  let .factor (.define e _) := someRule | none
  s.derive cells e

def Data.update (s : Data) (cells : Labels) (j : Nat) : Labels :=
  match s.observe cells j with
  | none => cells
  | some (i,l) =>
    if s.fixed i then cells else cells.insertIfNew i l

variable {s : Data} {v w : Assignment} {input : Nat} {cells : Labels} {j i : Nat} {l : Label}

theorem seed_ok (s v w input) : Good s v w input (seed input s.center) := by
  intro k p hit
  simp [seed,Std.HashMap.getElem?_insert] at hit
  obtain ⟨rfl,rfl⟩ := hit
  simp [Label.valid,Delta.eval,Domain.allows]; omega

theorem observed (ok : Pair s v w) (good : Good s v w input cells)
    (hit : s.observe cells j = some (i,l)) :
    l.valid v (v i) (w i) (v input - s.center) (w input - s.center) := by
  obtain ⟨r,atSlot,rest⟩ := Option.bind_eq_some_iff.mp hit
  split at rest <;> try contradiction
  next e tag =>
    have seen := Array.mem_of_getElem? atSlot
    exact derive_ok ok good (ok.first.rules _ seen) (ok.second.rules _ seen) rest

theorem update_ok (ok : Pair s v w) (good : Good s v w input cells) (j) :
    Good s v w input (s.update cells j) := by
  unfold Data.update
  split
  · exact good
  next i l move =>
    split
    · exact good
    intro k p hit
    rw [Std.HashMap.getElem?_insertIfNew] at hit
    split at hit
    · next test =>
      have same : i = k := by grind
      subst k
      cases hit
      exact observed ok good move
    · exact good k p hit

theorem replay_ok (ok : Pair s v w) (js : List Nat) (good : Good s v w input cells) :
    Good s v w input (js.foldl s.update cells) := by
  induction js generalizing cells with
  | nil => exact good
  | cons j js ih => exact ih (update_ok ok good j)

-- Each distinct slope zero still present in the pivot ranks needs
-- its own contradictory specialization. The second hypothesis only
-- receives the remaining work from the first.
def Data.separates (s : Data) (input work : Nat) (d : Delta) : Bool :=
  d.root.all (fun i => (s.runs i).isSome) &&
    (d.screen (fun i => (s.runs i).getD [])
      (fun i z cost => singular s.index i z input cost) work).1

theorem probe_budget (q : ZeroProbe.Snapshot) (runs : Nat → List Span)
    (input work : Nat) (d : Delta) :
    (d.screen runs (fun i z n => singular (ZeroProbe.prepare q) i z input n) work).2 ≤ work :=
  Delta.screen_le (fun i z n => (ZeroProbe.singular_budget q i z input n).1) runs work d

theorem separated {work d} (ok : Pair s v w)
    (hit : s.separates input work d = true) : d.eval v ≠ 0 := by
  obtain ⟨present,yes⟩ := Bool.and_eq_true_iff.mp hit
  apply Delta.screen_ok _ (fun _ _ _ blocked => ZeroProbe.singular_ok ok.first blocked) yes
  intro k same
  rw [same] at present
  obtain ⟨rs,ready⟩ := Option.isSome_iff_exists.mp present
  simpa [ready] using ok.covered k rs ready

-- Distinct pivot coordinates cannot be subtracted as if they were
-- the same parameter. Use the two-coordinate test in that case.
def Data.different (s : Data) (input work : Nat) (l r : Label) : Bool :=
  if l.slope.separate r.slope then (s.cross input work l r).1 else
  (Label.apply s.index.source.limit .sub l r).any fun d =>
    s.separates input work d.slope

def Data.collision (s : Data) (input work : Nat) (next old : Label) : Option Nat := do
  guard (s.different input work next old)
  radius next.offset old.offset

variable {work bound : Nat}

theorem different_ok {m : Label} (ok : Pair s v w)
    (new : l.valid v (v i) (w i) (v input - s.center) (w input - s.center))
    (prior : m.valid v (v i) (w i) (v input - s.center) (w input - s.center))
    (hit : s.different input work l m = true) : l.slope.eval v ≠ m.slope.eval v := by
  unfold Data.different at hit
  split at hit
  · exact cross_ok ok new prior hit
  obtain ⟨d,applied,against⟩ := (Option.any_eq_true ..).mp hit
  have live := separated ok against
  obtain ⟨slope,sub,checked⟩ := Option.bind_eq_some_iff.mp applied
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp checked
  cases same
  intro eq
  apply live
  simpa [DirectedBounds.signed,SignedText.Op.eval,eq] using Delta.apply_ok sub v

theorem collision_ok {m : Label} (ok : Pair s v w)
    (new : l.valid v (v i) (w i) (v input - s.center) (w input - s.center))
    (prior : m.valid v (v i) (w i) (v input - s.center) (w input - s.center))
    (hit : s.collision input work l m = some bound) :
    v input = w input ∧ (v input - s.center).natAbs ≤ bound := by
  obtain ⟨_,passed,h⟩ := Option.bind_eq_some_iff.mp hit
  have ne := different_ok (work:=work) ok new prior (by simpa [guard] using passed)
  obtain ⟨first,left⟩ := new
  obtain ⟨second,right⟩ := prior
  refine ⟨?_,radius_ok h left right ?_ ne⟩
  · apply Classical.byContradiction
    intro unequal
    exact ne (Int.eq_of_mul_eq_mul_right (show (v input - s.center) - (w input - s.center) ≠ 0 by omega) (first.symm.trans second))
  · omega

-- The source keeps every equation, including the two observations
-- that detect the collision. A failed proposal has no negative verdict.
def recover (s : Data) (input : Nat) (js : List Nat) (j work : Nat) : Option Nat := do
  let cells := js.foldl s.update (seed input s.center)
  let (i,next) ← s.observe cells j
  let old ← s.read cells i
  s.collision input work next old

theorem recovered {js} (ok : Pair s v w) (hit : recover s input js j work = some bound) :
    v input = w input ∧ (v input - s.center).natAbs ≤ bound := by
  simp only [recover] at hit
  obtain ⟨⟨i,_⟩,next,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,known,endStep⟩ := Option.bind_eq_some_iff.mp rest
  have good := replay_ok ok js (seed_ok s v w input)
  exact collision_ok ok (observed ok good next) (read_ok ok good known) endStep

-- Preexisting input ranges and the newly recovered symmetric range
-- all enter the original producer check. An oversized range cannot
-- disappear because a later equation might shrink it.
private def Data.collect (s : Data) (t : DirectedBounds.Table) (i : Nat) :=
  if s.marked i then
    match s.rawScale i with
    | none => t
    | some l => t.insert i l.offset
  else t

def Data.initial (s : Data) (input bound : Nat) : DirectedBounds.Table :=
  let marked := (List.range s.index.source.size).foldl s.collect ∅
  marked.insert input ⟨some (s.center-bound),some (s.center+bound),[]⟩

private theorem inserted {t : DirectedBounds.Table} {d : Domain}
    (prior : WriterBounds.Supplied t v) (inside : d.allows (v i)) :
    WriterBounds.Supplied (t.insert i d) v := by
  intro k c hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · next same => cases hit; exact beq_iff_eq.mp same ▸ inside
  · exact prior _ _ hit

private theorem collected (ok : Pair s v w) (ids : List Nat) {t}
    (prior : WriterBounds.Supplied t v) :
    WriterBounds.Supplied (ids.foldl s.collect t) v := by
  induction ids generalizing t with
  | nil => exact prior
  | cons k ks ih =>
    apply ih
    unfold Data.collect
    split
    · split
      · exact prior
      · next read => exact inserted prior (rawScale_ok ok read).2.2
    · exact prior

theorem initial_ok (ok : Pair s v w) (inside : (v input - s.center).natAbs ≤ bound) :
    WriterBounds.Supplied (s.initial input bound) v := by
  apply inserted (collected ok _ (by simp [WriterBounds.Supplied]))
  simp [Domain.allows]
  omega

def certify (s : Data) (input : Nat) (js : List Nat) (j work : Nat)
    (free order : List Nat) : Option DirectedBounds.Table := do
  let bound ← recover s input js j work
  WriterBounds.check s.index.source (s.initial input bound) free order

theorem certified {js free order t} (ok : Pair s v w)
    (hit : certify s input js j work free order = some t) :
    v input = w input ∧
    (∀ i ∈ free, DirectedBounds.Bounded t v i ∧ (v i).natAbs ≤ s.index.source.limit) ∧
    ∃ b, (v input - s.center).natAbs ≤ b ∧
      WriterBounds.Certificate s.index.source (s.initial input b) free order t := by
  obtain ⟨bound,issued,checked⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨eq,cap⟩ := recovered ok issued
  have all := WriterBounds.checked checked
  exact ⟨eq,all.completion ok.first (initial_ok ok cap),bound,cap,all⟩

-- x*y = y+z. At the singular pivot x=1 the two reads cancel the
-- indeterminate y and force z=0. Only the guard on z excludes it.
#guard Id.run do
  let id : View := ⟨false,0⟩
  let sample := fun test limit =>
    let pins := (∅ : ZeroProbe.Heap).insert 3 1 |>.insert 6 0
    let snap : ZeroProbe.Snapshot := ⟨7,4,limit,pins,
      #[.factor (.define ⟨.mul,0,1,4⟩ true),.factor (.define ⟨.mul,3,1,5⟩ true),
        .factor (.define ⟨.add,5,2,4⟩ true),.factor (.different test 6)]⟩
    Data.mk (ZeroProbe.prepare snap) (fun i => i == 0 || i == 2)
      (fun i => some ⟨i,id,id⟩)
      (fun i => if i = 0 then some [⟨-2,2⟩] else some [⟨-3,3⟩]) #[] (fun _ => none) 0
  let check := fun s order => certify s 1 [0,1] 2 50 [0,1,2,4,5] order
  let valid := sample 2 6
  let small := sample 2 5
  return recover valid 1 [0,1] 2 50 == some 3 &&
    (check valid [0,1,2]).isSome && (check valid [1,0,2]).isSome &&
    (check valid [1,2]).isNone && (recover valid 1 [0,1] 2 1).isNone &&
    (check (sample 1 6) [0,1,2]).isNone &&
    (recover small 1 [0,1] 2 50).isSome && (check small [0,1,2]).isNone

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
    Data.mk (ZeroProbe.prepare snap) (fun i => [0,2,3].contains i)
      (fun i => if i = 3 then none else some ⟨i,id,id⟩)
      (fun i => if i = 0 then some holes else if i = 2 then some [⟨-2,2⟩] else none)
      owners (fun i => if i = 3 then some c else none) 0
  let left : List Span := [⟨-2,-2⟩,⟨0,2⟩]
  let all : List Span := [⟨-2,2⟩]
  let run := fun s => certify s 1 [1] 2 100 [0,1,2,3,4] [0,1,2]
  return (run (query 2 all #[2,0])).isSome &&
    (run (query 1 left #[2,0])).isNone && (run (query 2 all #[2,6])).isNone

-- A translated square can have huge raw coefficients and a small
-- image. An oversized local shift retains the original enclosure.
#guard Id.run do
  let h := (2 : Int)^255
  let d : Domain := ⟨some (h-4),some (h+2),[]⟩
  let p : SpanRows.Poly := ⟨-2*h,1,h*h⟩
  let exact := image (2^512-1) d p
  return exact.low == some 0 && exact.high == some 16 &&
    (image 5 d p).high.any (16 < ·)

#print axioms probe_budget
-- x*y = z*y+w. With w=0 we must handle the diagonal x=z.
-- Testing x≠z suffices. Testing x≠y leaves y independent of x.
#guard Id.run do
  let id : View := ⟨false,0⟩
  let query := fun w test low =>
    let pins := (∅ : ZeroProbe.Heap).insert 5 w
    let snap : ZeroProbe.Snapshot := ⟨6,4,32,pins,
      #[.factor (.define ⟨.mul,0,1,3⟩ true),.factor (.define ⟨.mul,2,1,4⟩ true),
        .factor (.define ⟨.add,4,5,3⟩ true),.factor (.different 0 test)]⟩
    Data.mk (ZeroProbe.prepare snap) (fun i => i == 0 || i == 2)
      (fun i => some ⟨i,id,id⟩)
      (fun i => if i = 0 then some [⟨-2,2⟩] else some [⟨low,4⟩])
      #[] (fun _ => none) 0
  let run := fun s work => certify s 1 [0,1] 2 work [0,1,2,3,4] [0,1,2]
  return (run (query 0 2 (-2)) 30).isSome && (run (query 0 2 (-2)) 1).isNone &&
    (run (query 0 1 (-2)) 30).isNone && (run (query 0 1 3) 2).isSome &&
    (run (query 1 1 (-2)) 30).isSome

-- During a centered retry the interval is still written back to
-- the original argument. Here X*(5−Y)=Z, X in [1,2], Z in [-2,2].
-- At center 0 an intermediate exceeds 16. At 5, Y lies in [3,7].
#guard Id.run do
  let id : View := ⟨false,0⟩
  let pins := (∅ : ZeroProbe.Heap).insert 3 5
  let snap : ZeroProbe.Snapshot := ⟨5,2,16,pins,
    #[.factor (.define ⟨.sub,3,1,4⟩ true),.factor (.define ⟨.mul,0,4,2⟩ true)]⟩
  let trial := fun origin =>
    let s := Data.mk (ZeroProbe.prepare snap) (fun i => i == 0 || i == 2)
      (fun i => some ⟨i,id,id⟩)
      (fun i => if i = 0 then some [⟨1,2⟩] else some [⟨-2,2⟩])
      #[] (fun _ => none) origin
    certify s 1 [0] 1 20 [0,1,2,4] [0,1]
  let some bounds := trial 5 | return false
  let some y := bounds[1]? | return false
  return (trial 0).isNone && y.low == some 3 && y.high == some 7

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
    Data.mk (ZeroProbe.prepare snap) (fun i => [0,2,3,4].contains i)
      (fun i => if i = 0 ∨ i = 2 then some ⟨i,id,id⟩ else none)
      (fun i => if i = 0 then some xs else some [⟨-2,2⟩]) #[0,2]
      (fun i => if i = 3 then some ⟨0,⟨⟨2,0,0⟩,0,0⟩⟩
        else if i = 4 then some ⟨1,⟨⟨3,0,0⟩,0,0⟩⟩ else none) 0
  let nx : List Span := [⟨-2,-1⟩,⟨1,2⟩]
  let wide : List Span := [⟨-4,-1⟩,⟨1,2⟩]
  let run := fun xs test =>
    certify (model xs test) 1 [2] 3 80 [0,1,2,3,4,5] [0,1,2,3]
  return (run nx (.integer 0)).isSome && (run wide (.integer 0)).isNone &&
    (run wide (.factor (.different 3 4))).isSome

#print axioms certified
#print axioms recovered
end No.Fiber
