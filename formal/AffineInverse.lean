import AffineLine

/- Recover the root of a displayed tuple at its first varying field.
   Reconstruct the entire public spine and locate the root in the legal
   runs before accepting any proposed inverse or private assignment. -/
namespace No.AffineLine
open AffineCover.Dense (Alternative)
open SpanRows
open AnswerShuffle (Key)

private def pivot : List Poly → Key → Option Int
  | f::fs,z::zs => if f.x = 0 then pivot fs zs else some ((z-f.bias)/f.x)
  | _,_ => none

def coordinate (a : Alternative) (p : Line) (k : Key) : Option Int := do
  let x ← pivot (AnswerSupport.select a.mask p.fields.toList) k
  guard (key a p x = k)
  return x

private def flip (p : Line) (i : Nat) :=
  if p.reverse then RankedRuns.size p.runs-1-i else i

def index (a : Alternative) (p : Line) (k : Key) : Option Nat := do
  let x ← coordinate a p k
  (RankedRuns.rank p.runs x).map (flip p)

def recover (a : Alternative) (p : Line) (k : Key) : Option Key := do
  let x ← coordinate a p k
  guard (RankedRuns.rank p.runs x).isSome
  return RunEnvelope.full p.fields x

def projection (a : Alternative) (p : Line) : AnswerSupport.Projection :=
  ⟨RankedRuns.size p.runs,fun i => ((root p i).map (key a p)).getD [],recover a p⟩

private theorem pivot_ok {fs rev} (linear : ∀ f ∈ fs, f.y = 0)
    (oriented : direction fs = some rev) (x : Int) :
    pivot fs (fs.map (SpanCheck.eval · x)) = some x := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    obtain ⟨flat,rest⟩ := List.forall_mem_cons.mp linear
    rw [direction] at oriented
    rw [List.map_cons,pivot]
    split
    · exact ih rest (by rwa [if_pos (by assumption)] at oriented)
    · next slope =>
      simp [SpanCheck.eval,QuadraticBounds.term,flat]
      rw [show f.bias + f.x*x - f.bias = f.x*x by omega,Int.mul_ediv_cancel_left _ slope]

theorem coordinate_iff {a p k x} (ok : compile a = some p) :
    coordinate a p k = some x ↔ key a p x = k := by
  constructor
  · intro hit
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,valid,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    simpa [guard] using valid
  · rintro rfl
    have exact := compiled ok
    have linear : ∀ f ∈ AnswerSupport.select a.mask p.fields.toList, f.y = 0 := by
      intro f mem
      obtain ⟨⟨v,b⟩,pair,eq⟩ := List.mem_filterMap.mp mem
      cases b <;> simp at eq
      subst f
      exact exact.linear _ (Array.mem_toList_iff.mp (List.of_mem_zip pair).1)
    have hit := pivot_ok linear exact.oriented x
    have eq : key a p x = (AnswerSupport.select a.mask p.fields.toList).map
        (SpanCheck.eval · x) := by
      rw [key,RunEnvelope.key,RunEnvelope.full,values,Array.toList_map]
      exact SpanRows.project ..
    rw [← eq] at hit
    simp [coordinate,guard,hit]

private theorem select_lt {rs j x} (hit : RankedRuns.select rs j = some x) :
    j < RankedRuns.size rs := by
  rw [RankedRuns.select_eq] at hit
  rw [← RankedRuns.length]
  exact (List.getElem?_eq_some_iff.mp hit).choose

private theorem reflected {p : Line} {i} (inside : i < RankedRuns.size p.runs) :
    flip p i < RankedRuns.size p.runs ∧ flip p (flip p i) = i := by
  cases h : p.reverse <;> simp [flip,h] <;> omega

theorem index_iff {a p} (ok : compile a = some p) (k i) :
    index a p k = some i ↔ (root p i).map (key a p) = some k := by
  simp only [index,Option.bind_eq_bind,Option.bind_eq_some_iff,coordinate_iff ok,
    Option.map_eq_some_iff,(compiled ok).normal.rank_iff]
  constructor
  · rintro ⟨x,same,j,found,rfl⟩
    obtain ⟨inside,back⟩ := reflected (p:=p) (select_lt found)
    refine ⟨x,?_,same⟩
    rw [root,if_pos inside]
    change RankedRuns.select p.runs (flip p (flip p j)) = _
    rwa [back]
  · rintro ⟨x,found,same⟩
    by_cases inside : i < RankedRuns.size p.runs
    · rw [root,if_pos inside] at found
      exact ⟨x,same,flip p i,found,(reflected (p:=p) inside).2⟩
    · rw [root,if_neg inside] at found; contradiction

private theorem live {p : Line} (normal : RankedRuns.Normal p.runs) (x) :
    (RankedRuns.rank p.runs x).isSome = true ↔ x ∈ RankedRuns.values p.runs := by
  simp only [Option.isSome_iff_exists,normal.rank_iff,RankedRuns.select_eq,
    List.mem_iff_getElem?]

theorem recover_iff {a p k row} (ok : compile a = some p) :
    recover a p k = some row ↔
      SignedText.Statement a.query row.toArray ∧ AnswerSupport.select a.mask row = k := by
  simp only [recover,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,coordinate_iff ok,live (p:=p) (compiled ok).normal,guard]
  constructor
  · rintro ⟨x,same,_,passed,rfl⟩
    split at passed
    · next member =>
      refine ⟨?_,same⟩
      rw [RunEnvelope.full,Array.toArray_toList]
      exact ((compiled ok).rows _).mpr ⟨_,member,rfl⟩
    · contradiction
  · rintro ⟨stmt,rfl⟩
    obtain ⟨x,mem,result⟩ := ((compiled ok).rows _).mp stmt
    refine ⟨x,?_,(),by rw [if_pos mem],?_⟩
    · simp [key,RunEnvelope.key,RunEnvelope.full,result,AffineCover.Dense.Alternative.source]
    · simp [RunEnvelope.full,result]

theorem projection_key (a p i) :
    (projection a p).key? i = (root p i).map (key a p) := by
  by_cases inside : i < RankedRuns.size p.runs
  · have ht : i < p.roots.length := by
      simpa [keys] using (length a p ▸ inside : i < (keys a p).length)
    simp [projection,AnswerSupport.Projection.key?,inside,root_eq,ht]
  · simp [projection,AnswerSupport.Projection.key?,inside,root]

theorem projection_keys (a p) : (projection a p).keys = keys a p := by
  apply List.ext_getElem?
  intro i
  rw [← AnswerSupport.Projection.key_eq,projection_key,root_eq,keys,List.getElem?_map]

theorem dense {a p} (ok : compile a = some p) :
    (projection a p).keys.filter (projection a p).accepts = (projection a p).keys := by
  apply List.filter_eq_self.mpr
  intro k mem
  rw [projection_keys] at mem
  obtain ⟨vs,stmt,read⟩ := (support ok k).mp mem
  exact Option.isSome_iff_exists.mpr ⟨vs.toList,(recover_iff ok).mpr ⟨by simpa,read⟩⟩

theorem valid {a p} (ok : compile a = some p) :
    AnswerSupport.Valid a.query a.mask (fun _ => true) (projection a p) := by
  constructor
  · rw [projection_keys]
    apply (ordered ok).imp
    rintro x _ lt rfl
    exact List.lt_irrefl _ lt
  · intro k
    rw [dense ok,projection_keys,support ok]
    simp only [true_and]
    exact ⟨fun ⟨vs,stmt,key⟩ => ⟨vs.toList,by simpa using stmt,key⟩,
      fun ⟨xs,stmt,key⟩ => ⟨xs.toArray,stmt,by simpa using key⟩⟩
  · intro k row selected
    obtain ⟨stmt,read⟩ := (recover_iff ok).mp selected
    exact ⟨stmt,rfl,read⟩

theorem prefix_count {a p} {seen rest : List Key} (ok : compile a = some p)
    (feasible : (seen ++ rest).Perm (keys a p)) :
    AnswerShuffle.ways (projection a p) seen = AnswerOrder.factorial rest.length := by
  have nd := (valid ok).distinct
  rw [AnswerShuffle.ways_eq nd]
  exact AnswerOrder.dense_count nd (dense ok) (by rwa [projection_keys])

theorem next_count {a p k} {seen rest : List Key} (ok : compile a = some p)
    (feasible : (seen ++ rest).Perm (keys a p)) (remaining : k ∈ rest) :
    0 < AnswerShuffle.ways (projection a p) seen ∧
    AnswerShuffle.ways (projection a p) seen =
      rest.length * AnswerShuffle.ways (projection a p) (seen ++ [k]) :=
  AnswerShuffle.next (valid ok).distinct (by rwa [dense ok,projection_keys]) remaining

theorem permutation {a p ts} (ok : compile a = some p)
    (choices : ts ∈ AnswerShuffle.transcripts (RankedRuns.size p.runs)) :
    ∃ order, AnswerShuffle.sample (projection a p) ts = some order ∧ order.Perm (keys a p) := by
  let q := projection a p
  have nd := (valid ok).distinct
  have mem := (AnswerShuffle.complete nd).mem_iff.mp
    (List.mem_map_of_mem (show ts ∈ AnswerShuffle.transcripts q.size from choices))
  obtain ⟨ks,order,eq⟩ := List.mem_map.mp mem
  have rearranged := (((AnswerOrder.permutations nd).2 ks).mp order).filter q.accepts
  rw [show q = projection a p from rfl,dense ok,projection_keys] at rearranged
  exact ⟨_,eq.symm,rearranged⟩

-- Dense projections can traverse ranks before checking claims.
-- Reconstruct each full row once, when checking its selected key.
def order (a : Alternative) (p : Line) (ts : List Nat) :=
  AnswerShuffle.visit (projection a p) (AnswerShuffle.start (RankedRuns.size p.runs)) ts

theorem ordered_slots {a p ts} (ok : compile a = some p)
    (choices : ts ∈ AnswerShuffle.transcripts (RankedRuns.size p.runs)) :
    order a p ts = AnswerShuffle.sample (projection a p) ts := by
  have nd := (valid ok).distinct
  have mem := (AnswerShuffle.all_orders nd).mem_iff.mp
    (List.mem_map_of_mem (show ts ∈ AnswerShuffle.transcripts (projection a p).size from choices))
  obtain ⟨ks,inside,eq⟩ := List.mem_map.mp mem
  have perm := ((AnswerOrder.permutations nd).2 ks).mp inside
  have keep : ks.filter (projection a p).accepts = ks := List.filter_eq_self.mpr
    (fun k member => List.filter_eq_self.mp (dense ok) k (perm.mem_iff.mp member))
  rw [AnswerShuffle.sampled,← eq,Option.map_some,keep]
  exact eq.symm

def replayKey (c : SignEnvelope.Checker) (limit : Nat) (a : Alternative) (p : Line) (k : Key) :=
  (recover a p k).bind (SignEnvelope.run c limit a.source k)

private theorem replay_eq {c limit a p k value}
    (ok : replayKey c limit a p k = some value) : value = k := by
  simp [replayKey,SignEnvelope.run,guard,Option.bind_eq_some_iff] at ok
  grind

-- Only the complete sequence can be published. Errors and exhausted
-- trials are not evidence of absence and cannot filter individual keys.
def publish (c : SignEnvelope.Checker) (limit : Nat) (a : Alternative) (p : Line)
    (ts : List Nat) : Option (List Key) := do
  (← order a p ts).mapM (replayKey c limit a p)

private theorem checked_iff {c limit a p} (ks out : List Key) :
    ks.mapM (replayKey c limit a p) = some out ↔
    out = ks ∧ ∀ k ∈ ks, replayKey c limit a p k = some k := by
  induction ks generalizing out with
  | nil => simp [eq_comm]
  | cons k ks ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,ih,List.forall_mem_cons]
    constructor
    · rintro ⟨x,read,_,⟨rfl,later⟩,rfl⟩
      obtain rfl := replay_eq read
      exact ⟨rfl,read,later⟩
    · rintro ⟨rfl,read,later⟩
      exact ⟨_,read,_,⟨rfl,later⟩,rfl⟩

-- This test is only a specification. No independent census is built
-- by the projection, inverse, slot traversal or publication functions.
def allPass (c : SignEnvelope.Checker) (limit : Nat) (a : Alternative) (p : Line) :=
  (keys a p).all (fun k => replayKey c limit a p k == some k)

theorem published {a p ts} (ok : compile a = some p)
    (choices : ts ∈ AnswerShuffle.transcripts (RankedRuns.size p.runs)) (c limit) :
    publish c limit a p ts =
      if allPass c limit a p then AnswerShuffle.sample (projection a p) ts else none := by
  obtain ⟨ks,read,perm⟩ := permutation ok choices
  rw [publish,ordered_slots ok choices,read,Option.bind_eq_bind,Option.bind_some]
  have accepted : allPass c limit a p = true ↔
      ∀ k ∈ ks, replayKey c limit a p k = some k := by
    simp only [allPass,List.all_eq_true,beq_iff_eq,perm.mem_iff]
  split
  · next pass => exact (checked_iff ..).mpr ⟨rfl,accepted.mp pass⟩
  next failed =>
    cases hit : ks.mapM (replayKey c limit a p) with
    | none => rfl
    | some out => exact (failed (accepted.mpr ((checked_iff ..).mp hit).2)).elim

def publishedWays (c : SignEnvelope.Checker) (limit : Nat) (a : Alternative)
    (p : Line) (seen : List Key) :=
  ((AnswerShuffle.transcripts (RankedRuns.size p.runs)).map (publish c limit a p)).countP
    fun order => order.any (seen.isPrefixOf ·)

theorem publication_count {a p} {seen rest : List Key} (ok : compile a = some p)
    (feasible : (seen ++ rest).Perm (keys a p)) (c limit) :
    publishedWays c limit a p seen =
      if allPass c limit a p then AnswerOrder.factorial rest.length else 0 := by
  unfold publishedWays
  split
  · next pass =>
    rw [← prefix_count ok feasible,AnswerShuffle.ways]
    congr 1
    exact List.map_congr_left fun _ choice => (published ok choice c limit).trans (if_pos pass)
  · next failed =>
    rw [List.countP_map,List.countP_eq_zero]
    intro ts choice
    simp [published ok choice c limit,failed]

-- A pin, a repeated label and a root excluded by a guard can all
-- invalidate the inverse. Reject the final checked claim to exercise
-- publication after several successful rows.
#guard Id.run do
  let some q := SignedText.parse (
    "p : nat -> int -> int -> int -> type = t x y z => " ++
    "lt -3 x & lt x 3 & not (ne (int_add x y) 0) & ne x 0. %query all p 7 _ Y Y.") true
    | return false
  let a := AffineCover.Dense.Alternative.mk q [true,false,true,true]
  let some p := compile a | return false
  for k in ([[8,-1,-1],[7,-1,1],[7,0,0],[7,-1],[7,1,1,1],[7,3,3]] : List Key) do
    unless (index a p k).isNone && (recover a p k).isNone do return false
  let slots := [1,1,1,0]
  let some drawn := order a p slots | return false
  let good : SignEnvelope.Checker := ⟨0,fun _ => true,fun src vs =>
    some (AnswerSupport.select src.mask vs,1)⟩
  let bad := {good with replay := fun src vs =>
    if (vs[2]? == some (-2 : Int)) then none else good.replay src vs}
  unless drawn == [[7,-1,-1],[7,2,2],[7,1,1],[7,-2,-2]] &&
      recover a p [7,-1,-1] == some [7,1,-1,-1] && index a p [7,-1,-1] == some 1 do
    return false
  let seen := drawn.take 2
  return publish good 2 a p slots == some drawn && (publish bad 2 a p slots).isNone &&
    publishedWays good 2 a p seen == 2 && publishedWays bad 2 a p seen == 0

#print axioms coordinate_iff
#print axioms index_iff
#print axioms recover_iff
#print axioms valid
#print axioms dense
#print axioms permutation
#print axioms prefix_count
#print axioms next_count
#print axioms ordered_slots
#print axioms published
#print axioms publication_count
end No.AffineLine
