import PaddingMask

/- A bounded observer may choose the next point from the ordered transcript
   of the five column evaluations. The domain split, challenge tape,
   selectors and observer (including any public random seed) stay fixed.
   The observer has no other access to the data or reservation coins. -/
namespace No.PaddingMask.Schedule

abbrev Observer (F : Type) := List F → List (Air.Row F) → Option F

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] (s : Schedule F)
  (ask : Observer F)

-- An invalid request ends the transcript without releasing a row.
-- Repeated points do not spend another reserved row.
private def more (xs : List F) : Option F → List F
  | none => []
  | some x =>
    if x^s.n ≠ 1 ∧ (xs ++ [x]).eraseDups.length ≤ s.reserve.length then [x] else []

-- Starting from the initial fixed points, make at most n further queries.
-- The same prefix always gives the same next request, including a stop.
def branch (read : F → Air.Row F) : Nat → List F
  | 0 => s.points
  | n+1 =>
    let xs := branch read n
    xs ++ s.more xs (ask xs (xs.map read))

theorem branch_valid (valid : s.Valid) (read : F → Air.Row F) (n : Nat) :
    ({s with points := s.branch ask read n} : Schedule F).Valid := by
  induction n with
  | zero => exact valid
  | succ n ih =>
    rw [branch]
    generalize s.branch ask read n = xs at *
    cases ask xs (xs.map read) with
    | none => simpa [more] using ih
    | some x =>
      simp only [more]
      split
      · next ok =>
        refine ⟨valid.domain,?_,ok.2⟩
        intro y hit
        change y ∈ xs ++ [x] at hit
        rcases List.mem_append.mp hit with early | last
        · exact ih.outside y early
        · exact (List.mem_singleton.mp last).symm ▸ ok.1
      · simpa using ih

theorem stopped (read : F → Air.Row F) {n : Nat}
    (stop : s.branch ask read (n+1) = s.branch ask read n) (extra : Nat) :
    s.branch ask read (n+extra) = s.branch ask read n := by
  induction extra with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,branch,ih]
    exact stop

theorem packed (valid : s.Valid) (fullRows : s.active.length = s.n)
    (read : F → Air.Row F) (n : Nat) : s.branch ask read n = [] :=
  (full _ (s.branch_valid ask valid read n) fullRows).2.2

-- Agreement just along the first branch suffices. Each shorter list
-- of replies is a prefix of the final one, so induction makes every
-- choice again, in the same order, on the other side.
theorem replay (a b : F → Air.Row F) (n : Nat)
    (same : (s.branch ask a n).map a = (s.branch ask a n).map b) :
    s.branch ask a n = s.branch ask b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [branch,List.map_append,List.map_append] at same
    have prior := List.append_inj_left same (by simp)
    rw [branch,branch,← ih prior,prior]

variable (n : Nat) (data : Data F)

def adaptive (r : s.Coins) :=
  let read := s.extend data r
  let xs := s.branch ask read n
  ({s with points := xs}, xs.map read)

def adaptiveSim (r : s.Coins) := s.adaptive ask n (fun _ _ => 0) r

-- These maps prove equality of distributions. The simulator itself
-- needs only the public schedule, observer, horizon and fresh coins.
private def shift (xs : List F) : s.Coins := ({s with points := xs} : Schedule F).offset data

def toSim (r : s.Coins) : s.Coins :=
  let xs := s.branch ask (s.extend data r) n
  fun i => r i + s.shift data xs i

def fromSim (r : s.Coins) : s.Coins :=
  let xs := s.branch ask (s.extend (fun _ _ => 0) r) n
  fun i => r i - s.shift data xs i

theorem coupled (valid : s.Valid) (r : s.Coins) :
    s.adaptive ask n data r = s.adaptiveSim ask n (s.toSim ask n data r) := by
  let a := s.extend data r
  let b := s.extend (fun _ _ => 0) (s.toSim ask n data r)
  have fixed := shifted _ (s.branch_valid ask valid a n) data r
  have same : (s.branch ask a n).map a = (s.branch ask a n).map b :=
    congrArg Prod.snd fixed
  change ({s with points := s.branch ask a n}, (s.branch ask a n).map a) =
    ({s with points := s.branch ask b n}, (s.branch ask b n).map b)
  rw [same,s.replay ask a b n same]

-- Each direction recovers the same list of points from its own run,
-- so the translations also cancel on branches chosen by the simulator.
theorem inverse (valid : s.Valid) :
    (∀ r, s.fromSim ask n data (s.toSim ask n data r) = r) ∧
    (∀ r, s.toSim ask n data (s.fromSim ask n data r) = r) := by
  constructor
  · intro r
    have same := congrArg (fun t => t.1.points) (s.coupled ask n data valid r)
    change s.branch ask (s.extend data r) n =
      s.branch ask (s.extend (fun _ _ => 0) (s.toSim ask n data r)) n at same
    funext i
    rw [fromSim,← same,toSim]
    grind
  · intro r
    let a := s.extend (fun _ _ => 0) r
    let b := s.extend data (s.fromSim ask n data r)
    let xs := s.branch ask a n
    have fixed := shifted _ (s.branch_valid ask valid a n) data (s.fromSim ask n data r)
    have restore : (fun i => s.fromSim ask n data r i + s.shift data xs i) = r := by
      funext i
      change r i - s.shift data xs i + s.shift data xs i = r i
      grind
    have rows : xs.map b = xs.map (s.extend (fun _ _ => 0)
        (fun i => s.fromSim ask n data r i + s.shift data xs i)) := congrArg Prod.snd fixed
    rw [restore] at rows
    have same := s.replay ask a b n rows.symm
    change (fun i => s.fromSim ask n data r i + s.shift data (s.branch ask b n) i) = r
    rw [← same]
    exact restore

theorem adaptive_uniform {B : Type} (valid : s.Valid)
    (allCoins : List s.Coins) (once : allCoins.Nodup) (full : ∀ r, r ∈ allCoins)
    (process : Schedule F × List (Air.Row F) → B) :
    (allCoins.map (fun r => process (s.adaptive ask n data r))).Perm
      (allCoins.map (fun r => process (s.adaptiveSim ask n r))) := by
  obtain ⟨left,right⟩ := s.inverse ask n data valid
  have perm := permute_coins allCoins once full left right
  have obs := perm.map (fun r => process (s.adaptiveSim ask n r))
  simpa only [List.map_map,Function.comp_def,s.coupled ask n data valid] using obs

#print axioms branch_valid
#print axioms stopped
#print axioms packed
#print axioms replay
#print axioms coupled
#print axioms inverse
#print axioms adaptive_uniform
end No.PaddingMask.Schedule

namespace No.PaddingMask
-- Opening and sample are indices into the public view, never points
-- supplied by a second oracle. The opening must precede the sample.
structure Blend (F : Type) where
  opening : Nat
  sample : Nat
  weights : List F

namespace Blend
open Extraction
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] (q : Blend F)

def points (s : Schedule F) : Option (F × F) := do
  let u ← s.points[q.opening]?
  let x ← s.points[q.sample]?
  guard (q.opening < q.sample ∧ u ≠ x ∧ u^s.n ≠ 1 ∧ x^s.n ≠ 1 ∧
    q.weights.length = 3 * slots.length)
  return (u,x)

private def terms (n : Nat) (u x : F) (a b : Air.Row F) :=
  slots.flatMap fun j =>
    let v := column (fun _ => b) j x
    [v,x^n*v,(v - column (fun _ => a) j u) / (x-u)]

private def combine (v : F) (pair : F × F) := v + pair.2 * pair.1

def read (v : Schedule F × List (Air.Row F)) : Option (F × List F × F) := do
  let (u,x) ← q.points v.1
  let a ← v.2[q.opening]?
  let b ← v.2[q.sample]?
  let base := Air.constraint b / (x^v.1.n-1)
  let cols := terms v.1.n u x a b
  return (base,cols,(cols.zip q.weights).foldl combine base)

omit [DecidableEq F] in
private theorem terms_at (n : Nat) (u x : F) (t : F → Air.Row F) :
    terms n u x (t u) (t x) = (components n u t (fun j => column t j u)).map (· x) := by
  rw [components,List.map_flatMap]
  unfold terms
  congr 1
  funext j
  cases j <;> rfl

omit [DecidableEq F] in
private theorem sum_at (x : F) (b : F → F) (cols : List (F → F)) (ws : List F) :
    (((cols.map (· x)).zip ws).foldl combine (b x)) = Batch.sum b (cols.zip ws) x := by
  induction cols generalizing b ws with
  | nil => rfl
  | cons c cols ih =>
    cases ws with
    | nil => rfl
    | cons w ws => exact ih (Batch.mix b c w) ws

-- Mathematical reference using the column functions. The reader above
-- evaluates these quantities from the two observed rows alone.
def formula (s : Schedule F) (t : F → Air.Row F) : Option (F × List F × F) := do
  let (u,x) ← q.points s
  let cols := components s.n u t (fun j => column t j u)
  let base := quotient s.n t
  return (base x,cols.map (· x),Batch.sum base (cols.zip q.weights) x)

theorem read_eq (s : Schedule F) (t : F → Air.Row F) :
    q.read (s,s.points.map t) = q.formula s t := by
  unfold read formula
  dsimp only
  cases pair : q.points s with
  | none => rfl
  | some z =>
    obtain ⟨u,x⟩ := z
    simp [points,guard,Option.bind_eq_some_iff] at pair
    obtain ⟨_,atU,_,atX,_,rfl,rfl⟩ := pair
    simp only [List.getElem?_map,atU,atX,Option.map_some,Option.bind_eq_bind,
      Option.bind_some,terms_at]
    rw [← sum_at]
    rfl

-- Pointwise processing may select indices, weights and the number of
-- requests from the transcript itself. It has no other inputs.
theorem uniform {s : Schedule F} (valid : s.Valid)
    (ask : Schedule.Observer F) (n : Nat) (data : Schedule.Data F)
    (allCoins : List s.Coins) (once : allCoins.Nodup) (full : ∀ r, r ∈ allCoins)
    (choose : Schedule F × List (Air.Row F) → List (Blend F)) :
    (allCoins.map (fun r =>
      let v := s.adaptive ask n data r
      (v,(choose v).map (fun req => req.formula v.1 (s.extend data r))))).Perm
      (allCoins.map (fun r =>
        let v := s.adaptiveSim ask n r
        (v,(choose v).map (·.read v)))) := by
  have same (r : s.Coins) (req : Blend F) :
      req.read (s.adaptive ask n data r) =
        req.formula (s.adaptive ask n data r).1 (s.extend data r) :=
    req.read_eq _ _
  simpa only [same] using s.adaptive_uniform ask n data valid allCoins once full
    (fun v => (v,(choose v).map (·.read v)))

#print axioms read_eq
#print axioms uniform
end Blend

section Controls

private def pair : Schedule Rat :=
  ⟨[1],[-1],[],fun _ => (1,0),[5],[]⟩

private def inputs : Schedule.Data Rat
  | .x, _ => 3
  | .y, _ => 4
  | .z, _ => 7

private def coins : pair.Coins := fun p =>
  match p.1 with | .x => 2 | .y => 1 | .z => 6

-- Choosing the existing point uses no more reserved rows.
private def ask (_ : List Rat) : List (Air.Row Rat) → Option Rat
  | [] => some 3
  | [r] => if r.x = 4 then some 3 else none
  | _ => some 7

#guard
  let real := pair.adaptive ask 3 inputs coins
  let matched := pair.toSim ask 3 inputs coins
  let simulated := pair.adaptiveSim ask 3 matched
  let restored := pair.fromSim ask 3 inputs matched
  let readout := fun rs : List (Air.Row Rat) => rs.map fun r => [r.x,r.y,r.z,r.add,r.mul]
  real.1.points == [3,3] &&
    readout real.2 == [[4,7,8,2,0],[4,7,8,2,0]] &&
    simulated.1.points == real.1.points && readout simulated.2 == readout real.2 &&
    [Column.x, .y, .z].all fun j => restored (j,⟨-1,by simp [pair]⟩) == coins (j,⟨-1,by simp [pair]⟩)

#guard
  let packed : Schedule Rat := ⟨[1,-1],[],[],fun _ => (0,0),[],[]⟩
  let read := pair.extend inputs coins
  let zero := pair.extend (fun _ _ => 0) coins
  -- The first answer can choose to stop. Trace roots and an exhausted
  -- reservation cannot release a new answer.
  pair.branch ask zero 3 == [3] && pair.branch (fun _ _ => some 1) read 3 == [] &&
    packed.branch ask read 3 == []

-- Starting with the fixed sample at 3, two different responses select
-- different legal points. The union of both paths exceeds the reserve.
#guard
  let s : Schedule Rat := ⟨[],[1,-1],[],fun _ => (0,0),[],[3]⟩
  let choose : Schedule.Observer Rat := fun _ rows =>
    match rows with
    | [r] => if r.x = 0 then some 4 else some 5
    | _ => some 6
  (s.adaptiveSim choose 2 (fun _ => 0)).1.points == [3,4] &&
    (s.adaptiveSim choose 2 (fun _ => 1)).1.points == [3,5]

#guard
  let s : Schedule Rat := ⟨[],[1,-1],[],fun _ => (0,0),[],[3]⟩
  let c : s.Coins := fun i =>
    (match i.1 with | .x => 2 | .y => 3 | .z => 4) - i.2.val
  let v := s.adaptiveSim (fun _ _ => some 4) 2 c
  let request : Blend Rat := ⟨0,1,(List.range 15).map fun i => ((i+1 : Nat) : Rat)⟩
  let terms := [-2,-32,-1, -1,-16,-1, 0,0,-1] ++ List.replicate 6 (0 : Rat)
  request.read v == some (0,terms,-168) &&
    ({request with sample := 3}).read v == none &&
    ({request with opening := 1,sample := 2}).read v == none &&
    ({request with opening := 2,sample := 1}).read v == none &&
    ({request with weights := request.weights.tail}).read v == none

end Controls
end No.PaddingMask
