import PathMass
import RangeBound

/- A terminal callback charges the covered account and one selected
   account, a displayed class or failure. A suspended or unpaid path
   has no terminal observation. An unresolved branch aborts enumeration
   and contributes no terminal failure. -/
namespace No.PathMass
open Exposure DyadicExposure

structure Callback (α : Type) where
  emitted : List Bool
  deferred : Nat
  lo : Nat
  hi : Nat
  answer : Option α

variable {α : Type} {xs : List (Callback α)} {n : Nat}

def Callback.ok (c : Callback α) := c.lo < c.hi ∧ c.hi ≤ 2^32

def Callback.depth (c : Callback α) := 32 + c.emitted.length + c.deferred

def Callback.observation (c : Callback α) :=
  RangeBound.observation c.emitted c.deferred c.lo c.hi c.answer

def Callback.charge (c : Callback α) : Charge := (c.hi-c.lo,c.depth)

def charges (pick : Option α → Bool) (xs : List (Callback α)) :=
  (xs.filter fun c => pick c.answer).map Callback.charge

def collect (pick : Option α → Bool) (xs : List (Callback α)) (m : Bits := []) :=
  xs.foldlM (fun ds c =>
    if pick c.answer then wordAdd ds (c.hi-c.lo).toUInt64 c.depth
    else some ds) m

theorem collect_eq (live : ∀ c ∈ xs, c.ok) (pick : Option α → Bool) (m : Bits) :
    collect pick xs m = accumulate (charges pick xs) m := by
  induction xs generalizing m with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp live
    have bound := Nat.le_trans (Nat.sub_le c.hi c.lo) good.2
    cases h : pick c.answer with
    | false =>
      simpa [collect,accumulate,charges,h] using ih rest m
    | true =>
      have same := congrArg (fun f => add m (c.hi-c.lo) c.depth >>= f) (funext (ih rest))
      simpa [collect,accumulate,charges,h,machine m bound,Callback.charge] using same

def placesNeeded (xs : List (Callback α)) :=
  xs.foldr (fun c d => max c.depth d) 0

def frames (xs : List (Callback α)) := xs.map Callback.observation

private theorem sized (xs : List (Callback α)) : ∀ c ∈ xs, c.depth ≤ placesNeeded xs := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    change ∀ x ∈ c::xs, x.depth ≤ max c.depth (placesNeeded xs)
    exact List.forall_mem_cons.mpr ⟨Nat.le_max_left ..,
      fun x h => Nat.le_trans (ih x h) (Nat.le_max_right ..)⟩

private theorem raw {c : Callback α} (live : c.ok) :
    digits c.observation ≤ c.depth ∧ (aligned c.depth c.observation).width = c.hi - c.lo :=
  RangeBound.callback live.1 live.2 c.emitted c.deferred c.answer

private theorem precision_le (live : ∀ c ∈ xs, c.ok) :
    precision (frames xs) ≤ placesNeeded xs := by
  apply (least ..).mpr
  intro e h
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp h
  exact Nat.le_trans (raw (live c hit)).1 (sized xs c hit)

private theorem at_depth (live : ∀ c ∈ xs, c.ok) (size : ∀ c ∈ xs, c.depth ≤ n)
    (pick : Option α → Bool) :
    amount n (charges pick xs) = mass pick ((frames xs).map (aligned n)) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp live
    obtain ⟨bound,tail⟩ := List.forall_mem_cons.mp size
    obtain ⟨ready,eq⟩ := raw good
    have width := width_at ready (n-c.depth)
    rw [Nat.add_sub_of_le bound,eq] at width
    have same : (aligned n c.observation).answer = c.answer := rfl
    specialize ih rest tail
    cases h : pick c.answer <;>
      simp only [amount,charges,mass,frames,List.map_cons,List.filter_cons,h,same,width,
        List.sum_cons,if_true,Bool.false_eq_true,if_false,Nat.zero_add] at ih ⊢
    · exact ih
    · exact congrArg (fun x => (c.hi-c.lo)*2^(n-c.depth)+x) ih

-- The stored vector may be deeper than every printed endpoint.
-- Comparing them introduces one common power of two.
theorem amount_eq (live : ∀ c ∈ xs, c.ok) (pick : Option α → Bool) :
    amount (placesNeeded xs) (charges pick xs) =
      mass pick (normalize (frames xs)) * 2^(placesNeeded xs - precision (frames xs)) := by
  rw [at_depth live (sized xs),resized (precision_le live),(scale_tally ..).2]

private theorem charge_depth (xs : List (Callback α)) (pick : Option α → Bool) :
    ∀ w ∈ charges pick xs, w.2 ≤ placesNeeded xs := by
  intro w h
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp h
  exact sized xs c (List.mem_filter.mp hit).1

theorem account (live : ∀ c ∈ xs, c.ok)
    (apart : disjoint (precision (frames xs)) (normalize (frames xs)))
    (pick : Option α → Bool) :
    ∃ ds, collect pick xs = some ds ∧
      units (placesNeeded xs) ds =
        mass pick (normalize (frames xs)) * 2^(placesNeeded xs - precision (frames xs)) ∧
      (isOne ds = true ↔ mass pick (normalize (frames xs)) = 2^precision (frames xs)) := by
  have shift : 2^placesNeeded xs =
      2^precision (frames xs) * 2^(placesNeeded xs - precision (frames xs)) := by
    rw [←Nat.pow_add,Nat.add_sub_of_le (precision_le live)]
  have limit := (balance apart).1
  have split := (partition pick (normalize (frames xs))).2
  have bound : amount (placesNeeded xs) (charges pick xs) ≤ 2^placesNeeded xs := by
    rw [amount_eq live,shift]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨ds,result,value,test⟩ := charged (charge_depth xs pick) bound
  rw [amount_eq live] at value test
  rw [shift,Nat.mul_right_cancel_iff (Nat.pow_pos (by decide))] at test
  rw [collect_eq live]
  exact ⟨ds,result,value,test⟩

theorem covered (live : ∀ c ∈ xs, c.ok)
    (apart : disjoint (precision (frames xs)) (normalize (frames xs))) :
    ∃ ds, collect (fun _ => true) xs = some ds ∧
      isOne ds = closed (precision (frames xs)) (normalize (frames xs)) := by
  obtain ⟨ds,done,_,test⟩ := account live apart (fun _ => true)
  exact ⟨ds,done,Bool.eq_iff_iff.mpr (test.trans (balance apart).2)⟩

theorem gap (live : ∀ c ∈ xs, c.ok)
    (apart : disjoint (precision (frames xs)) (normalize (frames xs))) {i}
    (address : i < 2^precision (frames xs))
    (miss : (normalize (frames xs)).filter (owns i) = []) :
    ∃ ds, collect (fun _ => true) xs = some ds ∧ isOne ds = false := by
  obtain ⟨ds,done,test⟩ := covered live apart
  refine ⟨ds,done,?_⟩
  rw [test]
  apply Bool.eq_false_iff.mpr
  intro paid
  have hit := coverage paid i
  simp [miss,address] at hit

-- This direction uses the observed digit vector, even when the
-- individual claims have no assumed separation.
theorem paid (live : ∀ c ∈ xs, c.ok) {ds}
    (ok : collect (fun _ => true) xs = some ds) (unit : isOne ds = true) :
    mass (fun _ => true) (normalize (frames xs)) = 2^precision (frames xs) := by
  rw [collect_eq live] at ok
  obtain ⟨len,exact⟩ := measured (by simp) (charge_depth xs _) ok
  have eq := (one_iff len).mp unit
  have zero : units (placesNeeded xs) [] = 0 := by simp [units,BitTape.number]
  rw [exact,zero,Nat.zero_add,amount_eq live] at eq
  apply Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 2)
    (n:=placesNeeded xs - precision (frames xs)))
  rw [eq,←Nat.pow_add,Nat.add_sub_of_le (precision_le live)]

private theorem bounded {e : Endpoint} (fit : places e ≤ n) :
    DyadicExposure.units n e ≤ 2^n := by
  cases e with
  | none => simp [DyadicExposure.units,places]
  | some bs =>
    change bs.length ≤ n at fit
    change BitTape.number bs * 2^(n-bs.length) ≤ _
    have top := Nat.mul_le_mul_right (2^(n-bs.length)) (Nat.le_of_lt (BitTape.canonical bs).1)
    rwa [←Nat.pow_add,Nat.add_sub_of_le fit] at top

theorem endpoints (live : ∀ c ∈ xs, c.ok) :
    ∀ p ∈ normalize (frames xs), p.lo < p.hi ∧ p.hi ≤ 2^precision (frames xs) := by
  intro p h
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
  have ready := (least (frames xs) _).mp (Nat.le_refl _) e mem
  refine ⟨?_,bounded (Nat.max_le.mp ready).2⟩
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
  have good := live c hit
  have width := RangeBound.mass good.1 good.2 c.emitted c.deferred c.answer ready
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt good.1)
    (Nat.pow_pos (by decide : 0 < 2) (n:=precision (frames xs)))
  rw [←width] at pos
  have nonempty := Nat.pos_of_mul_pos_right pos
  unfold Path.width at nonempty
  unfold Callback.observation
  omega

#print axioms paid
#print axioms endpoints

theorem released {d row t} (live : ∀ c ∈ xs, c.ok)
    (hit : release d row (frames xs) = some t) :
    ∃ ds, collect (fun _ => true) xs = some ds ∧ isOne ds = true := by
  have complete := (WeightedTable.released.mp hit).1
  have done := (WeightedTable.complete_iff.mp complete).1
  obtain ⟨ds,ok,test⟩ := covered live (disjoint_of_closed done)
  exact ⟨ds,ok,test.trans done⟩

-- A repeated half can mask a missing half in the numerical sum.
-- Endpoint disjointness is a genuine premise of the completion test.
#guard Id.run do
  let a : Callback Unit := ⟨[false],0,0,2^32,some ()⟩
  let b : Callback Unit := ⟨[true],0,0,2^32,none⟩
  let paid := fun xs => ((collect (fun _ => true) xs).map isOne).getD false
  let both := frames [b,a]
  let twice := frames [a,a]
  return paid [a,a] && paid [b,a] && !paid [a] &&
    closed (precision both) (normalize both) && !disjoint (precision twice) (normalize twice)

#print axioms collect_eq
#print axioms amount_eq
#print axioms account
#print axioms covered
#print axioms gap
#print axioms released
end No.PathMass
