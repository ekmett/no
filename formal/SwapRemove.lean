import AffineInverse

/- Compare the shrinking array used for a sorted answer table with
   the sparse rank deck, using the same slot choices. The permutation
   invariant alone would not identify the next occurrence at a slot. -/
namespace No.SwapRemove
open AnswerShuffle (Deck Key)
open AnswerSupport (Projection)
variable {α : Type}

def remove (xs : Array α) (slot : Nat) : Option (α × Array α) :=
  if h : slot < xs.size then
    some (xs[slot],(xs.swap slot (xs.size-1) h (by omega)).pop)
  else none

structure Matches (read : Nat → Option α) (d : Deck) (xs : Array α) : Prop where
  size : xs.size = d.left
  slot : ∀ i < d.left, read (d.rank i) = xs[i]?

theorem selected {read : Nat → Option α} {d xs slot rank next}
    (same : Matches read d xs) (chosen : d.remove slot = some (rank,next)) :
    ∃ value tail, remove xs slot = some (value,tail) ∧ read rank = some value ∧
      Matches read next tail := by
  obtain ⟨inside,rfl,updated⟩ := AnswerShuffle.remove_at chosen
  have step := (AnswerShuffle.remove_perm chosen).1
  have size := same.size
  have valid : slot < xs.size := by omega
  rw [remove,dif_pos valid]
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · rw [same.slot _ inside,Array.getElem?_eq_getElem valid]
  · simp; omega
  · intro i h
    have last : next.left = xs.size-1 := by omega
    rw [updated i h,Array.getElem?_eq_getElem (by simp;omega),
      Array.getElem_pop,Array.getElem_swap]
    by_cases hit : i = slot
    · simp only [if_pos hit,last,same.slot _ (show xs.size-1 < d.left by omega),
        Array.getElem?_eq_getElem (by omega : xs.size-1 < xs.size)]
    · rw [if_neg hit,if_neg hit,if_neg (by omega : i ≠ xs.size-1),same.slot i (by omega),
        Array.getElem?_eq_getElem (by omega : i < xs.size)]

theorem invalid {read : Nat → Option α} {d xs slot} (same : Matches read d xs) :
    remove xs slot = none ↔ d.remove slot = none := by
  simp [remove,Deck.remove,guard,same.size]

-- Each event records the number of choices just before removal, as
-- in the census iterator. Failure cannot release a partial sequence.
private def scan (rev : List (Nat × α)) (xs : Array α) :
    List Nat → Option (List (Nat × α))
  | [] => if xs.size = 0 then some rev.reverse else none
  | slot::ts => do
    let (value,tail) ← remove xs slot
    scan ((xs.size,value)::rev) tail ts

def run (xs : Array α) := scan [] xs

theorem step (xs : Array α) (slot ts) :
    run xs (slot::ts) = (do
      let (value,tail) ← remove xs slot
      return (xs.size,value) :: (← run tail ts)) := by
  have aux (ys : Array α) (rev) :
      scan rev ys ts = (run ys ts).map (rev.reverse ++ ·) := by
    induction ts generalizing ys rev with
    | nil => simp [scan,run]
    | cons i ts ih =>
      cases hit : remove ys i with
      | none => simp [scan,run,hit]
      | some pair =>
        obtain ⟨v,zs⟩ := pair
        unfold run
        rw [scan,scan,hit]
        change scan ((ys.size,v)::rev) zs ts =
          (scan [(ys.size,v)] zs ts).map (rev.reverse ++ ·)
        rw [ih,ih zs [(ys.size,v)]]
        simp [Function.comp_def]
  cases selected : remove xs slot with
  | none => simp [run,scan,selected]
  | some pair =>
    obtain ⟨v,ys⟩ := pair
    rw [run,scan,selected]
    simpa [run,Option.map_eq_bind] using aux ys [(xs.size,v)]

private theorem reduced {xs : Array α} {i v ys} (ok : remove xs i = some (v,ys)) :
    ys.size + 1 = xs.size := by
  unfold remove at ok
  split at ok
  · cases ok
    simp
    omega
  · contradiction

-- The input slots are consumed at the same successive choice bounds.
theorem widths {xs : Array α} {ts out} (ok : run xs ts = some out) :
    out.map Prod.fst = (List.range xs.size).reverse.map Nat.succ := by
  induction ts generalizing xs out with
  | nil =>
    simp [run,scan] at ok
    obtain ⟨size,rfl⟩ := ok
    simp [size]
  | cons i ts ih =>
    rw [step] at ok
    obtain ⟨⟨v,ys⟩,picked,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨events,tail,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    have count := reduced picked
    simp [ih tail,← count,List.range_succ]

theorem choices (xs : Array α) (ts) :
    (run xs ts).isSome = true ↔ ts ∈ AnswerShuffle.transcripts xs.size := by
  induction ts generalizing xs with
  | nil =>
    cases eq : xs.size <;> simp [run,scan,eq,AnswerShuffle.transcripts]
  | cons i ts ih =>
    rw [step]
    cases hit : remove xs i with
    | none =>
      have bad : xs.size ≤ i := by
        unfold remove at hit
        split at hit <;> simp_all
      cases eq : xs.size <;> simp [AnswerShuffle.transcripts] <;> omega
    | some pair =>
      obtain ⟨v,ys⟩ := pair
      have good : i < xs.size := by
        unfold remove at hit
        split at hit <;> first | assumption | contradiction
      have count := reduced hit
      rw [← count] at good ⊢
      simp [AnswerShuffle.transcripts,good,← ih,Option.isSome_iff_exists,Option.bind_eq_some_iff]
      grind

def draw (xs : Array α) (ts : List Nat) :=
  (run xs ts).map (List.map Prod.snd)

theorem matches_visit {p : Projection} {d xs} (same : Matches p.key? d xs) (ts) :
    draw xs ts = AnswerShuffle.visit p d ts := by
  induction ts generalizing xs d with
  | nil => simp [draw,run,scan,AnswerShuffle.visit_nil,same.size]
  | cons i ts ih =>
    rw [draw,step,AnswerShuffle.visit_step]
    cases taken : d.remove i with
    | none => simp [AnswerShuffle.reserve,taken,(invalid same).mpr taken]
    | some pair =>
      obtain ⟨rank,deck⟩ := pair
      obtain ⟨k,ys,picked,hit,valid⟩ := selected same taken
      have held : AnswerShuffle.reserve p d i = some ⟨rank,k,deck⟩ := by
        simp [AnswerShuffle.reserve,taken,hit]
      rw [picked,held]
      simp only [Option.bind_eq_bind,Option.bind_some,← ih valid,draw]
      cases run ys ts <;> rfl

-- Specialize the relation to the actual rank vector. This fixes the
-- entire live suffix even before interpreting a rank as an answer.
private theorem identity (d : Deck) : Matches some d d.live.toArray := by
  refine ⟨by simp [Deck.live],?_⟩
  intro i h
  simp [Deck.live,List.getElem?_range h]

private theorem unique {d xs} (same : Matches some d xs) : xs = d.live.toArray := by
  have right := identity d
  apply Array.ext (same.size.trans right.size.symm)
  intro i a b
  have valid : i < d.left := same.size ▸ a
  have eq := (same.slot i valid).symm.trans (right.slot i valid)
  rwa [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b,Option.some.injEq] at eq

theorem rank_step (d : Deck) (slot) :
    remove d.live.toArray slot = (d.remove slot).map (fun (i,t) => (i,t.live.toArray)) := by
  cases result : d.remove slot with
  | none => exact (invalid (identity d)).mpr result
  | some pair =>
    obtain ⟨rank,next⟩ := pair
    obtain ⟨v,ys,got,eq,left⟩ := selected (identity d) result
    obtain rfl := Option.some.inj eq
    rw [got,unique left]; rfl

theorem ranks (p : Projection) (d : Deck) (ts) :
    (draw d.live.toArray ts).bind (List.mapM p.key?) = AnswerShuffle.visit p d ts := by
  induction ts generalizing d with
  | nil => simp [draw,run,scan,AnswerShuffle.visit_nil,Deck.live]; split <;> rfl
  | cons i ts ih =>
    rw [draw,step,rank_step,AnswerShuffle.visit_step]
    cases taken : d.remove i with
    | none => simp [AnswerShuffle.reserve,taken]
    | some pair =>
      obtain ⟨rank,next⟩ := pair
      cases ready : p.key? rank <;> cases tail : run next.live.toArray ts <;>
        simp [AnswerShuffle.reserve,taken,ready] <;>
        simp [← ih next,draw,tail,ready,List.mapM_cons]

theorem initial (p : Projection) :
    Matches p.key? (AnswerShuffle.start p.size) p.keys.toArray := by
  constructor
  · simp [AnswerSupport.Projection.keys,AnswerShuffle.start]
  · intro i _
    simp [AnswerShuffle.start,Deck.rank,AnswerSupport.Projection.key_eq]

-- Pointwise equality holds for any transcript, invalid ones included,
-- without restrictions on duplicate values or private membership.
theorem census (p : Projection) (ts) :
    draw p.keys.toArray ts = AnswerShuffle.visit p (AnswerShuffle.start p.size) ts :=
  matches_visit (initial p) ts

theorem affine (a p ts) :
    draw (AffineLine.keys a p).toArray ts = AffineLine.order a p ts := by
  rw [← AffineLine.projection_keys,census]
  rfl

-- An independently collected and sorted census can stand in for
-- the specification list whenever it contains exactly the source keys.
theorem sorted_table {a p} (ok : AffineLine.compile a = some p)
    {table : List Key} (sorted : table.Pairwise (· < ·))
    (support : ∀ k, k ∈ table ↔ ∃ vs, SignedText.Statement a.query vs ∧
      AnswerSupport.select a.mask vs.toList = k) (ts) :
    draw table.toArray ts = AffineLine.order a p ts := by
  have eq := Rectangle.same_sorted sorted (AffineLine.ordered ok)
    (fun k => (support k).trans (AffineLine.support ok k).symm)
  rw [eq,affine]

theorem publication (c limit a p ts) :
    AffineLine.publish c limit a p ts = (do
      let keys ← draw (AffineLine.keys a p).toArray ts
      keys.mapM (AffineLine.replayKey c limit a p)) := by
  rw [affine]
  rfl

-- The same slot first returns the old value and next the moved
-- tail. Equal payloads still have independent original positions.
#guard Id.run do
  let cells := #[7,5,7,3]
  let slots := [1,1,1,0]
  return run cells slots == some [(4,5),(3,3),(2,7),(1,7)] &&
    draw (Array.range cells.size) slots == some [1,3,2,0] &&
    (run cells [4]).isNone && (run cells [1,1]).isNone &&
    (run cells (slots ++ [0])).isNone && run (#[] : Array Nat) [] == some []

#print axioms selected
#print axioms invalid
#print axioms step
#print axioms widths
#print axioms choices
#print axioms matches_visit
#print axioms rank_step
#print axioms ranks
#print axioms census
#print axioms affine
#print axioms sorted_table
#print axioms publication
end No.SwapRemove
