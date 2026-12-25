import ChoiceTape

/- A digit picks one surviving candidate in source order. A fixed radix
   suffices when earlier rows remove fixed, mutually disjoint shares
   of each later row. Check the original rows, without enumerating
   assignments or assuming symmetry of the compatibility test. -/
namespace No.Pattern.Uniform
open ChoiceTape (Within)

variable {α : Type} (ok : α → α → Bool)

abbrev Allowed (rows : List (List α)) (ys : List α) :=
  rows.length = ys.length ∧ (∀ e ∈ rows.zip ys, e.2 ∈ e.1) ∧
    ys.Pairwise (fun a b => ok a b = true)

-- Visit each row once, using retained earlier starts and original later
-- starts. Each other row must offer a witness in the correct direction.
-- These witnesses need not work together. Fixed still checks the survivors.
private def prune (ps : List (List α)) : List (List α) → List (List α)
  | [] => []
  | r::rs =>
    let kept := r.filter fun x =>
      (ps.all fun p => p.any (ok · x)) && (rs.all fun q => q.any (ok x))
    kept :: prune (kept::ps) rs

private theorem allowed_cons {x : α} {xs r : List α} {rs : List (List α)} :
    Allowed ok (r::rs) (x::xs) ↔ x ∈ r ∧ Allowed ok rs xs ∧ ∀ y ∈ xs, ok x y = true := by
  simp [Allowed,List.pairwise_cons,and_assoc,and_left_comm,and_comm]

-- A full choice supplies every needed witness, including one per
-- already processed row that works for the entire remaining suffix.
private theorem prune_iff (ps rows : List (List α)) (ys : List α)
    (prior : ∀ p ∈ ps, ∃ a ∈ p, ∀ b ∈ ys, ok a b = true) :
    Allowed ok (prune ok ps rows) ys ↔ Allowed ok rows ys := by
  induction rows generalizing ps ys with
  | nil => simp [prune]
  | cons r rs ih =>
    cases ys with
    | nil => simp [Allowed,prune]
    | cons x xs =>
      rw [prune,allowed_cons,allowed_cons]
      have tail (p : List α) (mem : x ∈ p) (good : ∀ y ∈ xs, ok x y = true) :=
        ih (p::ps) xs (List.forall_mem_cons.mpr ⟨⟨x,mem,good⟩,fun q h => by
          obtain ⟨a,ha,fit⟩ := prior q h
          exact ⟨a,ha,(List.forall_mem_cons.mp fit).2⟩⟩)
      constructor
      · rintro ⟨hit,rest,good⟩
        exact ⟨(List.mem_filter.mp hit).1,(tail _ hit good).mp rest,good⟩
      · rintro ⟨hit,rest,good⟩
        suffices kept : x ∈ r.filter (fun z =>
            (ps.all fun p => p.any (ok · z)) && (rs.all fun q => q.any (ok z))) from
          ⟨kept,(tail _ kept good).mpr rest,good⟩
        refine List.mem_filter.mpr ⟨hit,Bool.and_eq_true_iff.mpr
          ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩⟩
        · intro p h
          obtain ⟨a,ha,fit⟩ := prior p h
          exact List.any_eq_true.mpr ⟨a,ha,fit _ List.mem_cons_self⟩
        · intro q h
          obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp h
          have bound : i < xs.length := rest.1 ▸ (List.getElem?_eq_some_iff.mp read).choose
          have mem := rest.2.1 (q,xs[i]) (List.mem_iff_getElem?.mpr
            ⟨i,List.getElem?_zip_eq_some.mpr ⟨read,List.getElem?_eq_getElem bound⟩⟩)
          exact List.any_eq_true.mpr ⟨xs[i],mem,good _ (List.getElem_mem bound)⟩

def supported (rows : List (List α)) := prune ok [] rows

theorem supported_iff (rows : List (List α)) (ys : List α) :
    Allowed ok (supported ok rows) ys ↔ Allowed ok rows ys :=
  prune_iff ok [] rows ys (by simp)

#print axioms supported_iff

private def loss (r : List α) (x : α) := r.countP fun y => !ok x y

private def charge (r : List α) (p : List α) :=
  (p.head?.map (loss ok r)).getD 0

private def width (ps : List (List α)) (r : List α) :=
  r.length - (ps.map (charge ok r)).sum

private abbrev Fixed (ps : List (List α)) (r : List α) :=
  (∀ p ∈ ps, ∀ x ∈ p, loss ok r x = charge ok r p) ∧
    ps.Pairwise fun p q =>
      ∀ x ∈ p, ∀ y ∈ q, ok x y → ∀ z ∈ r, ok x z = false → ok y z = true

private def steps (ps : List (List α)) : List (List α) → List (List (List α) × List α)
  | [] => []
  | r::rs => (ps,r) :: steps (ps ++ [r]) rs

private abbrev Ready (ps rs : List (List α)) :=
  ∀ e ∈ steps ps rs, e.2.Nodup ∧ 0 < width ok e.1 e.2 ∧ Fixed ok e.1 e.2

private def sizes (ps rs : List (List α)) :=
  (steps ps rs).map fun e => width ok e.1 e.2

def Valid (rows : List (List α)) : Prop :=
  Ready ok [] rows

-- For each earlier candidate, scan the target row once. Its count
-- contributes to the radix. Bit i records a blocked start at position
-- i, using as many bits of a Nat as there are candidates in this row.
private def tally (x : α) : List α → Nat × Nat
  | [] => (0,0)
  | z::zs =>
    let (count,bits) := tally x zs
    if ok x z then (count,bits <<< 1) else (count+1,(bits <<< 1) ||| 1)

private theorem tally_count (x : α) (r : List α) : (tally ok x r).1 = loss ok r x := by
  unfold loss
  induction r with
  | nil => rfl
  | cons z zs ih => cases h : ok x z <;> simp [tally,h,ih]

private theorem tally_bit (x : α) (r : List α) (i : Nat) :
    (tally ok x r).2.testBit i = true ↔ ∃ z, r[i]? = some z ∧ ok x z = false := by
  induction r generalizing i with
  | nil => simp [tally]
  | cons z zs ih =>
    cases i <;> cases h : ok x z <;>
      simp [tally,h,Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero,ih]

private theorem apart (x y : α) (r : List α) :
    ((tally ok x r).2 &&& (tally ok y r).2) = 0 ↔
      ∀ z ∈ r, ok x z = false → ok y z = true := by
  constructor
  · intro clear z hz bad
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp hz
    cases h : ok y z with
    | true => rfl
    | false =>
      have eq := congrArg (fun n : Nat => n.testBit i) clear
      simp [Nat.testBit_and,(tally_bit ok x r i).mpr ⟨z,hit,bad⟩,
        (tally_bit ok y r i).mpr ⟨z,hit,h⟩] at eq
  · intro disjoint
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff]
    intro h
    rw [Bool.and_eq_true_iff,tally_bit,tally_bit] at h
    obtain ⟨⟨z,left,bad⟩,w,right,also⟩ := h
    cases left.symm.trans right
    exact Bool.noConfusion (also.symm.trans (disjoint _ (List.mem_of_getElem? left) bad))

private abbrev Score (α : Type) := α × Nat × Nat

private def score (r : List α) (x : α) : Score α := (x,tally ok x r)

private def firstLoss (p : List (Score α)) :=
  (p.head?.map fun e => e.2.1).getD 0

private theorem firstLoss_map (r p : List α) :
    firstLoss (p.map (score ok r)) = charge ok r p := by
  cases p <;> simp [firstLoss,charge,score,tally_count]

-- Each compatible pair costs one intersection of target-width masks
-- instead of a fresh scan of all starts in that third row.
private def fits (n : Nat) (scores : List (List (Score α))) : Bool :=
  decide (0 < n - (scores.map firstLoss).sum ∧
    (∀ p ∈ scores, ∀ x ∈ p, x.2.1 = firstLoss p) ∧
    scores.Pairwise fun p q =>
      ∀ x ∈ p, ∀ y ∈ q, ok x.1 y.1 → (x.2.2 &&& y.2.2) = 0)

private theorem fits_iff (ps : List (List α)) (r : List α) :
    fits ok r.length (ps.map (List.map (score ok r))) = true ↔
      0 < width ok ps r ∧ Fixed ok ps r := by
  simp only [fits,decide_eq_true_eq,List.map_map,Function.comp_def,
    List.forall_mem_map,List.pairwise_map,firstLoss_map,width,Fixed]
  simp only [score,tally_count,apart]

instance [DecidableEq α] (rows : List (List α)) : Decidable (Valid ok rows) :=
  decidable_of_iff (∀ e ∈ steps [] rows, e.2.Nodup ∧
    fits ok e.2.length (e.1.map (List.map (score ok e.2)))) (by
      simp only [Valid,Ready,fits_iff])

#print axioms fits_iff

def bases (rows : List (List α)) :=
  sizes ok [] rows

private def available (xs r : List α) := r.filter fun y => xs.all (ok · y)

private def pick (xs : List α) : List (List α) → List Nat → List α
  | r::rs, j::js =>
    match (available ok xs r)[j]? with
    | none => []
    | some y => y :: pick (xs ++ [y]) rs js
  | _, _ => []

private def read [DecidableEq α] (xs : List α) : List (List α) → List α → Option (List Nat)
  | [], [] => some []
  | r::rs, y::ys => do
    let j ← (available ok xs r).idxOf? y
    return j :: (← read (xs ++ [y]) rs ys)
  | _, _ => none

def select (rows : List (List α)) (cs : List Nat) := pick ok [] rows cs

def rank [DecidableEq α] (rows : List (List α)) (ys : List α) := read ok [] rows ys

variable {ok} {ps rows : List (List α)} {xs ys r : List α} {y : α} {cs : List Nat}

private theorem source (prior : Allowed ok ps xs) (hit : y ∈ xs) :
    ∃ p ∈ ps, y ∈ p := by
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
  have bound : i < ps.length := prior.1.symm ▸ (List.getElem?_eq_some_iff.mp read).choose
  refine ⟨ps[i],List.getElem_mem bound,prior.2.1 (ps[i],y) ?_⟩
  exact List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem bound,read⟩⟩

-- Every option blocked by the first choice survives the tail.
private theorem removed {x : α} (safe : ∀ z ∈ r, ok x z = false → ∀ y ∈ xs, ok y z = true) :
    (available ok (x::xs) r).length + loss ok r x = (available ok xs r).length := by
  have same : ((available ok xs r).filter fun z => !ok x z) = r.filter fun z => !ok x z := by
    rw [available,List.filter_filter]
    apply List.filter_congr
    intro z mem
    cases h : ok x z with
    | true => simp
    | false => simp [List.all_eq_true.mpr (safe z mem h)]
  have eq := List.length_eq_countP_add_countP (ok x) (l:=available ok xs r)
  simp only [List.countP_eq_length_filter,decide_not,Bool.decide_eq_true,same] at eq
  simpa [available,List.filter_filter,loss,List.countP_eq_length_filter] using eq.symm

private theorem remaining (prior : Allowed ok ps xs) (fixed : Fixed ok ps r) :
    (available ok xs r).length = width ok ps r := by
  induction ps generalizing xs with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp prior.1.symm
    simp [this,available,width]
  | cons p ps ih =>
    cases xs with
    | nil => exact False.elim (Nat.succ_ne_zero _ prior.1)
    | cons x xs =>
      obtain ⟨len,mem,pair⟩ := prior
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp mem
      obtain ⟨fit,pairs⟩ := List.pairwise_cons.mp pair
      have tail : Allowed ok ps xs := ⟨Nat.succ.inj len,rest,pairs⟩
      obtain ⟨cost,costs⟩ := List.forall_mem_cons.mp fixed.1
      obtain ⟨apart,others⟩ := List.pairwise_cons.mp fixed.2
      have blocked : (available ok (x::xs) r).length + loss ok r x =
          (available ok xs r).length := by
        apply removed
        intro z hz bad y hy
        obtain ⟨q,hq,inRow⟩ := source tail hy
        exact apart q hq x first y inRow (fit y hy) z hz bad
      rw [cost _ first,ih tail ⟨costs,others⟩,width] at blocked
      rw [width,List.map_cons,List.sum_cons]
      omega

private theorem next (prior : Allowed ok ps xs) (hit : y ∈ available ok xs r) :
    Allowed ok (ps ++ [r]) (xs ++ [y]) := by
  obtain ⟨mem,good⟩ := List.mem_filter.mp hit
  refine ⟨by simp [prior.1],?_,List.pairwise_append.mpr ⟨prior.2.2,by simp,?_⟩⟩
  · rw [List.zip_append prior.1]
    exact List.forall_mem_append.mpr ⟨prior.2.1,List.forall_mem_cons.mpr ⟨mem,by simp⟩⟩
  · simpa using List.all_eq_true.mp good

variable [DecidableEq α]

private theorem found (xs ys : List α) :
    (read ok xs rows ys).isSome ↔
      Allowed ok rows ys ∧ ∀ a ∈ xs, ∀ b ∈ ys, ok a b = true := by
  induction rows generalizing xs ys with
  | nil => cases ys <;> simp [read,Allowed]
  | cons r rs ih =>
    cases ys with
    | nil => simp [read,Allowed]
    | cons y ys =>
      have step : (read ok xs (r::rs) (y::ys)).isSome ↔ y ∈ available ok xs r ∧
          (read ok (xs ++ [y]) rs ys).isSome := by
        rw [← List.isSome_idxOf?,read]
        cases (available ok xs r).idxOf? y <;> cases read ok (xs ++ [y]) rs ys <;> simp
      rw [step,ih,List.forall_mem_append]
      simp [available,List.all_eq_true,Allowed,List.pairwise_cons,
        forall_and,and_assoc,and_comm,and_left_comm]

private theorem invert (prior : Allowed ok ps xs) (valid : Ready ok ps rows) :
    read ok xs rows ys = some cs ↔ Within (sizes ok ps rows) cs ∧ pick ok xs rows cs = ys := by
  induction rows generalizing ps xs ys cs with
  | nil =>
    cases ys <;> cases cs <;> simp [read,sizes,steps,pick]
    · exact .nil
    · intro h
      cases h
  | cons r rs ih =>
    obtain ⟨⟨nd,_,fixed⟩,rest⟩ := List.forall_mem_cons.mp valid
    have eq := remaining prior fixed
    have distinct : (available ok xs r).Nodup := nd.filter _
    constructor
    · intro enc
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [read,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at enc
        obtain ⟨j,pos,js,more,rfl⟩ := enc
        have mem : y ∈ available ok xs r :=
          List.isSome_idxOf?.mp (Option.isSome_iff_exists.mpr ⟨j,pos⟩)
        obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
        cases (ChoiceTape.rank distinct hit).symm.trans pos
        obtain ⟨fits,restore⟩ := (ih (next prior mem) rest).mp more
        have inside := (List.getElem?_eq_some_iff.mp hit).choose
        refine ⟨.cons (Nat.lt_of_lt_of_le inside (Nat.le_of_eq eq)) fits,?_⟩
        simp [pick,hit,restore]
    · rintro ⟨digits,rfl⟩
      cases digits with
      | cons bound more =>
        have hit := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le bound (Nat.le_of_eq eq.symm))
        have back := (ih (next prior (List.mem_of_getElem? hit)) rest).mpr ⟨more,rfl⟩
        simp [pick,hit,read,ChoiceTape.rank distinct hit,back]

theorem rankable (_valid : Valid ok rows) :
    (rank ok rows ys).isSome ↔ Allowed ok rows ys := by
  simpa [rank] using found (ok:=ok) (rows:=rows) [] ys

theorem rank_iff (valid : Valid ok rows) :
    rank ok rows ys = some cs ↔ Within (bases ok rows) cs ∧ select ok rows cs = ys :=
  invert (ps:=[]) (xs:=[]) (by simp [Allowed]) valid

theorem run (valid : Valid ok rows) (digits : Within (bases ok rows) cs) :
    Allowed ok rows (select ok rows cs) ∧ rank ok rows (select ok rows cs) = some cs := by
  have hit := (rank_iff valid).mpr ⟨digits,rfl⟩
  exact ⟨(rankable valid).mp (Option.isSome_iff_exists.mpr ⟨cs,hit⟩),hit⟩

theorem complete (valid : Valid ok rows) (allowed : Allowed ok rows ys) :
    ∃ cs, Within (bases ok rows) cs ∧ select ok rows cs = ys := by
  obtain ⟨cs,hit⟩ := Option.isSome_iff_exists.mp ((rankable valid).mpr allowed)
  exact ⟨cs,(rank_iff valid).mp hit⟩

omit [DecidableEq α] in
private theorem zero (valid : Ready ok ps rows) :
    Within (sizes ok ps rows) (List.replicate rows.length 0) := by
  induction rows generalizing ps with
  | nil => exact .nil
  | cons r rows ih =>
    obtain ⟨⟨_,positive,_⟩,more⟩ := List.forall_mem_cons.mp valid
    exact .cons positive (ih more)

omit [DecidableEq α] in
theorem length (valid : Valid ok rows) : (bases ok rows).length = rows.length := by
  simpa [bases] using (zero (ps:=[]) valid).length_eq.symm

theorem initial (valid : Valid ok rows) :
    Allowed ok rows (select ok rows (List.replicate rows.length 0)) :=
  (run valid (zero (ps:=[]) valid)).1

#print axioms run
#print axioms complete
#print axioms rankable
#print axioms rank_iff
#print axioms length
#print axioms initial

private def disjoint (x y : Nat × Nat) :=
  decide (x.1 ≠ y.1 ∧ x.2 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.2)

private def cycle (i n : Nat) := (List.range n).map fun x => (i+x,i+(x+1)%n)

-- Each edge excludes three starts. Two disjoint edges can both
-- exclude a third, even when the subtracted width is positive.
#guard Id.run do
  let six := cycle 0 6
  let row := cycle 0 4 ++ cycle 4 4
  return decide (Valid disjoint [row,row]) && bases disjoint [row,row] == [8,5] &&
    rank disjoint [row,row] [(0,1),(2,3)] == some [0,0] &&
    rank disjoint [row,row] [(0,1),(1,2)] == none &&
    !decide (Valid disjoint [six,six,six]) && !decide (Valid disjoint [row,row,row])

-- A path endpoint, its middle edge and the isolated pair block
-- two, three and one starts respectively.
#guard let row := [(0,1),(1,2),(2,3),(4,5)]
       !decide (Valid disjoint [row,row])

-- A shared exclusion removes the high bit once. A start blocked by
-- just one earlier row can also be dead in an already valid schedule.
#guard Id.run do
  let rows := [[300],[301],List.range 257]
  let clear := fun a b : Nat => !(a ≥ 300 && b == a - 45)
  let overlap := fun a b : Nat => !(a ≥ 300 && b == 256)
  let live := supported overlap rows
  return decide (Valid clear rows) && bases clear rows == [1,1,255] &&
    select clear rows [0,0,254] == [300,301,254] &&
    rank clear rows [300,301,254] == some [0,0,254] &&
    rank clear rows [300,301,255] == none && !decide (Valid overlap rows) &&
    decide (Valid overlap live) && bases overlap live == [1,1,256]

-- Every edge has a partner in each other row. The third fanout
-- nevertheless depends on how far apart the first two edges are.
#guard Id.run do
  let row := cycle 0 7
  let rows := [row,row,row]
  return supported disjoint rows == rows && !decide (Valid disjoint rows) &&
    (available disjoint [(0,1),(2,3)] row).length == 2 &&
    (available disjoint [(0,1),(3,4)] row).length == 1

-- The middle edge has no partner, even if tried first.
#guard Id.run do
  let path := [(1,2),(0,1),(2,3)]
  let rows := supported disjoint [path,path]
  return !decide (Valid disjoint [path,path]) && decide (Valid disjoint rows) &&
    bases disjoint rows == [2,1] && select disjoint rows [0,0] == [(0,1),(2,3)] &&
    rank disjoint rows [(2,3),(0,1)] == some [1,0]

-- Each support query must preserve the earlier-to-later direction.
#guard Id.run do
  let lt := fun x y : Nat => decide (x < y)
  let rows := supported lt [[3,1],[2],[1,4,5]]
  return decide (Valid lt rows) && bases lt rows == [1,1,2] &&
    select lt rows [0,0,1] == [1,2,5] && rank lt rows [1,2,5] == some [0,0,1]

end No.Pattern.Uniform
