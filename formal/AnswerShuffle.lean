import AnswerOrder

/- The shrinking array used by Draws::remove in src/solver/ambient.rs.
   Missing entries refer to the original rank at the same index. -/
namespace No.AnswerShuffle
open AnswerSupport AnswerOrder

structure Deck where
  left : Nat
  swaps : Std.HashMap Nat Nat

def start (n : Nat) : Deck := ⟨n,∅⟩

def Deck.rank (d : Deck) (i : Nat) := d.swaps.getD i i

def Deck.live (d : Deck) := (List.range d.left).map d.rank

private def Deck.drop (d : Deck) (slot : Nat) : Deck :=
  let last := d.left - 1
  let m := d.swaps.erase slot
  ⟨last,if slot = last then m else (m.erase last).insert slot (d.rank last)⟩

def Deck.remove (d : Deck) (slot : Nat) : Option (Nat × Deck) := do
  guard (slot < d.left)
  return (d.rank slot,d.drop slot)

private theorem read_drop (d : Deck) (i : Nat) {j} (lt : j < d.left-1) :
    (d.drop i).rank j = if i = j then d.rank (d.left-1) else d.rank j := by
  simp [Deck.rank,Deck.drop]
  split <;> simp [Std.HashMap.getD_insert,Std.HashMap.getD_erase] <;> grind

-- The permutation alone does not identify which old rank a later
-- slot choice will read. Record the exact replacement at every slot.
theorem remove_at {d : Deck} {slot rank next}
    (ok : d.remove slot = some (rank,next)) :
    slot < d.left ∧ rank = d.rank slot ∧
      ∀ i < next.left, next.rank i = if i = slot then d.rank next.left else d.rank i := by
  simp [Deck.remove,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨lt,rfl,rfl⟩ := ok
  refine ⟨lt,rfl,fun i inside => ?_⟩
  rw [read_drop _ _ inside]
  simp only [eq_comm (a:=slot)]
  rfl

-- No assumptions about the table. Every step removes exactly the
-- reported rank, including when that rank is already at the last slot.
theorem remove_perm {d : Deck} {slot rank next}
    (ok : d.remove slot = some (rank,next)) :
    next.left + 1 = d.left ∧ (rank :: next.live).Perm d.live := by
  simp [Deck.remove,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨lt,rfl,rfl⟩ := ok
  have pos : d.left-1+1 = d.left := by omega
  refine ⟨pos,?_⟩
  let last := d.left-1
  let xs := List.range last
  have end_perm : d.live.Perm (d.rank last :: xs.map d.rank) := by
    unfold Deck.live
    conv => lhs; rw [← pos,List.range_succ,List.map_append]
    exact List.perm_append_comm
  apply List.Perm.trans _ end_perm.symm
  change (d.rank slot :: xs.map (d.drop slot).rank).Perm _
  by_cases h : slot = last
  · subst slot
    apply List.Perm.cons
    have eq : xs.map (d.drop last).rank = xs.map d.rank := by
      apply List.map_congr_left
      intro j hj
      have lt' := List.mem_range.mp hj
      rw [read_drop _ _ lt',if_neg (Nat.ne_of_gt lt')]
    rw [eq]
  have hit : slot ∈ xs := List.mem_range.mpr (by unfold last at *; omega)
  have take := List.perm_cons_erase hit
  have rest : (xs.erase slot).map (d.drop slot).rank = (xs.erase slot).map d.rank := by
    apply List.map_congr_left
    intro j hj
    obtain ⟨ne,mem⟩ := List.nodup_range.mem_erase_iff.mp hj
    rw [read_drop _ _ (List.mem_range.mp mem),if_neg ne.symm]
  have tail := take.map (d.drop slot).rank
  rw [List.map_cons,read_drop _ _ (List.mem_range.mp hit),if_pos rfl,rest] at tail
  exact ((tail.cons _).trans (List.Perm.swap ..)).trans ((take.map d.rank).cons _).symm

abbrev Key := List Int

structure Pending where
  rank : Nat
  key : Key
  tail : Deck

def reserve (p : Projection) (d : Deck) (slot : Nat) : Option Pending := do
  let (rank,tail) ← d.remove slot
  return ⟨rank,← p.key? rank,tail⟩

-- A full transcript contains one live slot per reservation. This
-- specification reads no private coordinates.
private def read (p : Projection) (d : Deck) (rev : List Key) : List Nat → Option (List Key)
  | [] => if d.left = 0 then some rev.reverse else none
  | slot :: rest =>
    match reserve p d slot with
    | none => none
    | some u => read p u.tail (u.key :: rev) rest

def visit (p : Projection) (d : Deck) := read p d []

theorem visit_nil (p d) :
    visit p d [] = if d.left = 0 then some [] else none := by simp [visit,read]

theorem visit_step (p d i ts) :
    visit p d (i :: ts) = (do
      let u ← reserve p d i
      return u.key :: (← visit p u.tail ts)) := by
  have aux (s rev) : read p s rev ts =
      (visit p s ts).map (rev.reverse ++ ·) := by
    induction ts generalizing rev s with
    | nil => by_cases h : s.left = 0 <;> simp [visit,read,h]
    | cons j ts ih =>
      cases step : reserve p s j with
      | none => simp [visit,read,step]
      | some u =>
        unfold visit
        rw [read,read,step]
        change read p u.tail (u.key :: rev) ts =
          (read p u.tail [u.key] ts).map _
        rw [ih,ih u.tail [u.key]]
        simp [Function.comp_def]
  cases slot : reserve p d i with
  | none => simp [visit,read,slot]
  | some u =>
    rw [visit,read,slot]
    simpa [visit,Option.map_eq_bind] using aux u.tail [u.key]

-- Every transcript has the same weight under independent uniform choices
-- at the successive widths n, n-1, ..., 1.
def transcripts : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range (n+1)).flatMap fun i => (transcripts n).map (i :: ·)

theorem transcript_count (n : Nat) : (transcripts n).length = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [transcripts,factorial,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih]

private theorem realize {p : Projection} {d : Deck} {ys : List Key}
    (perm : (ys.map some).Perm (d.live.map p.key?)) :
    ∃ ts ∈ transcripts d.left, visit p d ts = some ys := by
  induction ys generalizing d with
  | nil =>
    have zero : d.left = 0 := by simpa [Deck.live] using perm.length_eq.symm
    exact ⟨[],by simp [zero,transcripts],by simp [visit_nil,zero]⟩
  | cons y ys ih =>
    rw [List.map_cons] at perm
    have mem : some y ∈ d.live.map p.key? := perm.mem_iff.mp (by simp)
    obtain ⟨rank,hit,read⟩ := List.mem_map.mp mem
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp hit
    have lt := List.mem_range.mp inside
    have ok : d.remove i = some (d.rank i,d.drop i) := by simp [Deck.remove,guard,lt]
    obtain ⟨len,reorder⟩ := remove_perm ok
    have step : reserve p d i = some ⟨d.rank i,y,d.drop i⟩ := by simp [reserve,ok,read]
    have mapped := reorder.map p.key?
    rw [List.map_cons,read] at mapped
    obtain ⟨ts,valid,done⟩ := ih (perm.trans mapped.symm).cons_inv
    refine ⟨i::ts,?_,by simp [visit_step,step,done]⟩
    rw [← len,transcripts,List.mem_flatMap]
    exact ⟨i,by rw [len]; exact inside,List.mem_map.mpr ⟨ts,valid,rfl⟩⟩

-- Each candidate order occurs exactly once, with no invalid transcripts.
theorem all_orders {p : Projection} (nd : p.keys.Nodup) :
    ((transcripts p.size).map (visit p (start p.size))).Perm ((orders p.keys).map some) := by
  have init : (start p.size).live.map p.key? = p.keys.map some := by
    simp [start,Deck.live,Deck.rank,Projection.keys,List.map_map]
    intro i lt
    simp [Projection.key?,lt]
  apply List.Perm.symm
  apply perm_of_cover
  · rw [List.Nodup,List.pairwise_map]
    exact (permutations nd).1.imp (by simp)
  · simp [size,transcript_count,Projection.keys]
  · intro v hv
    obtain ⟨ys,mem,rfl⟩ := List.mem_map.mp hv
    have perm := ((permutations nd).2 ys).mp mem
    exact List.mem_map.mpr (realize (ys:=ys) (by rw [init]; exact perm.map some))

-- No decision yet, conclusive absence, or a complete original witness.
-- A blocked request keeps the selected rank and the unused slot choices.
abbrev Probe := Pending → Option (Option Key)

inductive Stop where
  | done
  | invalid
  | blocked (u : Pending) (slots : List Nat)

structure Trace where
  entries : List (Key × Key)
  stop : Stop

private def emit (u : Pending) (reply : Option Key) (rev : List (Key × Key)) :=
  match reply with
  | some row => (u.key,row) :: rev
  | none => rev

-- The accumulator keeps the scan tail recursive up to the rank budget.
private def scan (p : Projection) (check : Probe) (d : Deck)
    (rev : List (Key × Key)) : List Nat → Trace
  | [] => ⟨rev.reverse, if d.left = 0 then .done else .invalid⟩
  | slot :: ts =>
    match reserve p d slot with
    | none => ⟨rev.reverse,.invalid⟩
    | some u =>
      match check u with
      | none => ⟨rev.reverse,.blocked u ts⟩
      | some reply => scan p check u.tail (emit u reply rev) ts

def run (p : Projection) (check : Probe) (ts : List Nat) :=
  scan p check (start p.size) [] ts

def resolved (p : Projection) : Probe := fun u => some (p.witness u.key)

def resume (p : Projection) (t : Trace) : Trace :=
  match t.stop with
  | .blocked u ts =>
    scan p (resolved p) u.tail (emit u (p.witness u.key) t.entries.reverse) ts
  | _ => t

-- Any number of earlier definitive responses may precede a suspension.
-- Resolving that same pending key consumes no additional slot choice.
theorem suspension (p : Projection) (check : Probe)
    (correct : ∀ u answer, check u = some answer → answer = p.witness u.key) (ts) :
    resume p (run p check ts) = run p (resolved p) ts := by
  have aux (d rev) : resume p (scan p check d rev ts) = scan p (resolved p) d rev ts := by
    induction ts generalizing d rev with
    | nil => by_cases h : d.left = 0 <;> simp [scan,resume,h]
    | cons i ts ih =>
      cases hit : reserve p d i with
      | none => simp [scan,resume,hit]
      | some u =>
        cases reply : check u with
        | none => simp [scan,hit,reply,resume,resolved]
        | some a =>
          have agree := correct u a reply
          simpa [scan,hit,reply,resolved,agree] using ih u.tail (emit u a rev)
  exact aux _ _

def Trace.keys? (t : Trace) : Option (List Key) :=
  match t.stop with
  | .done => some (t.entries.map Prod.fst)
  | _ => none

private theorem resolved_keys (p : Projection) (d : Deck) (rev ts) :
    (scan p (resolved p) d rev ts).keys? =
      (visit p d ts).map (fun xs => rev.reverse.map Prod.fst ++ xs.filter p.accepts) := by
  induction ts generalizing d rev with
  | nil => by_cases h : d.left = 0 <;> simp [scan,visit_nil,h,Trace.keys?]
  | cons i ts ih =>
    cases hit : reserve p d i with
    | none => simp [scan,visit_step,hit,Trace.keys?]
    | some u =>
      rw [scan,hit]
      change (scan p (resolved p) u.tail (emit u (p.witness u.key) rev) ts).keys? = _
      rw [ih]
      cases value : p.witness u.key <;> cases seen : visit p u.tail ts <;>
        simp [visit_step,hit,seen,emit,Projection.accepts,value]

-- Accepted answers retain the complete checked assignment that
-- witnesses the projected key, including all the private coordinates.
theorem checked {q mask allow p ts key row} (ok : Valid q mask allow p)
    (hit : (key,row) ∈ (run p (resolved p) ts).entries) :
    SignedText.Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  have aux (d rev) (mem : (key,row) ∈ (scan p (resolved p) d rev ts).entries) :
      (key,row) ∈ rev ∨ p.witness key = some row := by
    clear hit
    induction ts generalizing d rev with
    | nil => exact Or.inl (by simpa [scan] using mem)
    | cons i ts ih =>
      cases h : reserve p d i with
      | none => exact Or.inl (by simpa [scan,h] using mem)
      | some u =>
        rw [scan,h] at mem
        have found := ih u.tail (emit u (p.witness u.key) rev) mem
        cases r : p.witness u.key with
        | none => simpa [emit,r] using found
        | some x =>
          rw [r,emit,List.mem_cons,Prod.mk.injEq] at found
          rcases found with (⟨rfl,rfl⟩|earlier)|witness
          · exact Or.inr r
          · exact Or.inl earlier
          · exact Or.inr witness
  exact ok.witness ((aux _ [] hit).resolve_left (by simp))

def sample (p : Projection) (ts : List Nat) :=
  (run p (resolved p) ts).keys?

-- Two schedules can return different private witnesses. Their visible
-- streams agree as soon as their definitive membership decisions agree.
theorem same_keys (p : Projection) (check : Probe)
    (agree : ∀ u answer, check u = some answer → answer.isSome = p.accepts u.key) (ts) :
    (resume p (run p check ts)).keys? = sample p ts := by
  have aux (d rev) : (resume p (scan p check d rev ts)).keys? =
      (scan p (resolved p) d rev ts).keys? := by
    induction ts generalizing d rev with
    | nil => by_cases h : d.left = 0 <;> simp [scan,resume,h]
    | cons i ts ih =>
      cases hit : reserve p d i with
      | none => simp [scan,resume,hit]
      | some u =>
        cases reply : check u with
        | none => simp [scan,hit,reply,resume,resolved]
        | some a =>
          have known := agree u a reply
          simp only [scan,hit,reply]
          change (resume p (scan p check u.tail (emit u a rev) ts)).keys? =
            (scan p (resolved p) u.tail (emit u (p.witness u.key) rev) ts).keys?
          rw [ih,resolved_keys,resolved_keys]
          cases a <;> cases val : p.witness u.key <;>
            simp [Projection.accepts,val,emit] at known ⊢
  exact aux _ _

theorem sampled (p : Projection) (ts : List Nat) :
    sample p ts = (visit p (start p.size) ts).map (List.filter p.accepts) := by
  simpa [sample,run] using resolved_keys p (start p.size) [] ts

-- The slot transcript is held fixed. Removing newly admitted keys from
-- the wider draw recovers the earlier order, even if witnesses differ.
theorem restrict {p r : Projection} (size : p.size = r.size) (keys : p.key? = r.key?)
    (keep : ∀ key, p.accepts key = true → r.accepts key = true) (ts : List Nat) :
    sample p ts = (sample r ts).map (List.filter p.accepts) := by
  have same (d) : visit p d ts = visit r d ts := by
    induction ts generalizing d with
    | nil => simp [visit_nil]
    | cons i ts ih =>
      have step : reserve p d i = reserve r d i := by simp only [reserve,keys]
      rw [visit_step,visit_step,step]
      simp only [ih]
  rw [sampled,sampled,size,same]
  cases visit r (start r.size) ts with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,List.filter_filter]
    congr 1
    apply List.filter_congr
    intro key _
    cases h : p.accepts key
    · simp
    · simp [keep _ h]

#print axioms restrict

theorem complete {p : Projection} (nd : p.keys.Nodup) :
    ((transcripts p.size).map (sample p)).Perm
      ((orders p.keys).map fun ys => some (ys.filter p.accepts)) := by
  have eq : sample p = Option.map (List.filter p.accepts) ∘ visit p (start p.size) :=
    funext (sampled p)
  rw [eq]
  simpa [List.map_map,Function.comp_def] using (all_orders nd).map (Option.map (List.filter p.accepts))

theorem exhaustive {q mask allow p ts} (ok : Valid q mask allow p)
    (valid : ts ∈ transcripts p.size) :
    ∃ ks, sample p ts = some ks ∧ ks.Nodup ∧
      ∀ key, key ∈ ks ↔ ∃ row, SignedText.Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  have mem := (complete ok.distinct).mem_iff.mp (List.mem_map_of_mem valid)
  obtain ⟨ys,order,eq⟩ := List.mem_map.mp mem
  obtain ⟨nd,support,_⟩ := ok
  have perm := (((permutations nd).2 ys).mp order).filter p.accepts
  exact ⟨_,eq.symm,perm.symm.nodup (nd.filter _),fun k => perm.mem_iff.trans (support k)⟩

def ways (p : Projection) (seen : List Key) :=
  ((transcripts p.size).map (sample p)).countP fun xs => xs.any (seen.isPrefixOf ·)

theorem ways_eq {p : Projection} (nd : p.keys.Nodup) (seen : List Key) :
    ways p seen = AnswerOrder.ways p.keys p.accepts seen := by
  rw [ways,(complete nd).countP_eq,List.countP_map]
  apply List.countP_congr
  intro order _
  simp [List.isPrefixOf_iff_prefix]

theorem next {p : Projection} {seen rest key} (nd : p.keys.Nodup)
    (valid : (seen ++ rest).Perm (p.keys.filter p.accepts)) (live : key ∈ rest) :
    0 < ways p seen ∧ ways p seen = rest.length * ways p (seen ++ [key]) := by
  rw [ways_eq nd,ways_eq nd]
  exact next_key nd valid live

-- The second read of slot 1 must see the rank moved there by the first.
-- Only key 0 has no witness. The other keys have one, two and three.
#guard Id.run do
  let some q := SignedText.parse
    "p : nat -> nat -> type = x h => lt x 4 & lt h 3 & lt h x. %query p _ _."
    | return false
  let some p := visible q [true,false] | return false
  let ts := [1,1,0,0]
  let paused := run p (fun u => if u.rank = 3 then none else resolved p u) ts
  let .blocked u rest := paused.stop | return false
  unless u.rank = 3 ∧ u.key = [3] ∧ rest = [0,0] ∧ paused.keys? = none do return false
  let answer := (resume p paused).keys?
  let alternative := fun h => resume p (run p (fun request =>
    if request.rank = 3 then some (some [3,h])
    else if request.rank = 0 then none else resolved p request) ts)
  let a := alternative 0
  let b := alternative 2
  return a.entries != b.entries && a.keys? == answer && b.keys? == answer &&
    answer == some [[1],[3],[2]] && sample p ts == answer &&
    (sample p [1,1,0]).isNone && (sample p [4,0,0,0]).isNone &&
    ways p [[0]] == 0 && ways p [[3]] == 8 && ways p [[1],[2]] == 4

#print axioms remove_at
#print axioms remove_perm
#print axioms transcript_count
#print axioms all_orders
#print axioms exhaustive
#print axioms suspension
#print axioms same_keys
#print axioms checked
#print axioms complete
#print axioms ways_eq
#print axioms next
end No.AnswerShuffle
