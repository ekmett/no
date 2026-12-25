import ExactPeak
import Relabel

/- A gate-only lower bound survives a permutation of reconstructed
   destinations. Emission waits depend on the numbering. The real gate
   reads, including comparisons, still impose closed lifetimes. -/
namespace No.DestinationPeak
open Record Relabel ExactSweep SlotPeak
open SlotSweep (Colors)

def start (p : Plan) :=
  let generated := Std.HashSet.ofList (hidden p)
  fun g : Gate => g.reads.filter generated.contains

def live (p : Plan) (k : Nat) := liveAt (start p) Gate.reads p.gates k []

def unavoidable (p : Plan) (w : Witness) :=
  p.gates[w.gate]?.isSome && cover (start p) Gate.reads p.gates w.gate w.wires

def best (p : Plan) := certify (validate p) (unavoidable p)

private theorem sides (es : List Event) (k : Nat) :
    let n := ExactPeak.locate es k
    (es.filterMap Event.gate).take (k+1) = (es.take (n+1)).filterMap Event.gate ∧
    (es.filterMap Event.gate).drop k = (es.drop n).filterMap Event.gate := by
  induction es generalizing k with
  | nil => simp
  | cons e es ih =>
    cases e <;> cases k <;> simp [ExactPeak.locate,Event.gate,ih]

private theorem accesses {i : Nat} {es : List Event}
    (used : i ∈ (es.filterMap Event.gate).flatMap Gate.reads) :
    i ∈ es.flatMap Event.reads := by
  obtain ⟨g,m,read⟩ := List.mem_flatMap.mp used
  obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp m
  apply List.mem_flatMap.mpr
  refine ⟨e,mem,?_⟩
  cases e <;> simp [Event.gate] at eq <;> rw [← eq] at read <;> exact read

private theorem used {p k i} :
    live p k i ↔ i ∈ hidden p ∧ i ∈ (p.gates.take (k+1)).flatMap Gate.reads ∧
      i ∈ (p.gates.drop k).flatMap Gate.reads := by
  simp [live,liveAt,start,List.mem_flatMap]
  grind

theorem fits {p c} (safe : validate p c = true) (k : Nat) :
    Fits c.slot c.peak (live p k) := by
  let n := ExactPeak.locate (events p) k
  have sub (i) (yes : live p k i) :
      liveAt Event.writes Event.reads (events p) n [] i := by
    obtain ⟨gen,early,late⟩ := used.mp yes
    obtain ⟨a,b⟩ := sides (events p) k
    rw [← gate_order p,a] at early
    rw [← gate_order p,b] at late
    exact ⟨List.mem_append_left _ (produced safe _ gen (accesses early)),accesses late⟩
  intro i hi
  have held := ExactPeak.fits safe n i (sub i hi)
  exact ⟨held.1,fun j hj => held.2 j (sub j hj)⟩

private theorem stays {p q r s} (ok : valid p q r s = true) {i}
    (mem : i ∈ hidden p) : index s (index r i) = i ∧ index r i ∈ hidden q := by
  rw [valid_iff] at ok
  have inDomain := (List.getElem?_eq_some_iff.mp (Boundary.private_slot .opening p i mem)).choose
  obtain ⟨bound,back,_⟩ := ok.2 i inDomain
  refine ⟨back,?_⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨off,eq⟩ := (ok.2 _ bound).2.2 miss
  exact off ((eq.symm.trans back).symm ▸ mem)

private theorem renamed {f : Nat → Nat} {gs : List Gate} {i : Nat}
    (mem : i ∈ gs.flatMap Gate.reads) :
    f i ∈ (gs.map (gate f)).flatMap Gate.reads := by
  obtain ⟨g,m,r⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨gate f g,List.mem_map_of_mem m,by
    rw [Relabel.reads]; exact List.mem_map_of_mem r⟩

theorem transport {p q r s k i} (ok : valid p q r s = true) (here : live p k i) :
    live q k (index r i) := by
  obtain ⟨mem,early,late⟩ := used.mp here
  have mapped := (stays ok mem).2
  rw [valid_iff] at ok
  rw [used,ok.1.2.2.1,← List.map_take,← List.map_drop]
  exact ⟨mapped,renamed early,renamed late⟩

theorem lower {p q r s c w} (ok : valid p q r s = true)
    (safe : validate q c = true) (bound : unavoidable p w = true) : w.wires.length ≤ c.peak := by
  apply lowerAt (slot := c.slot ∘ index r) (Bool.and_eq_true_iff.mp bound).2
  intro i hit
  have room := fits safe w.gate _ (transport ok hit)
  refine ⟨room.1,?_⟩
  intro j other eq
  have back := congrArg (index s) (room.2 _ (transport ok other) eq)
  rw [(stays ok (used.mp hit).1).1,(stays ok (used.mp other).1).1] at back
  exact back

-- The bound compares schedules across declaration orders, retaining
-- the gate order. The competing schedule can use different colors.
theorem least {p c w} (yes : best p c w = true)
    {q r s d} (ok : valid p q r s = true) (safe : validate q d = true) :
    validate p c = true ∧ c.peak ≤ d.peak := by
  obtain ⟨checked,size⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨checked,?_⟩
  cases w with
  | none => simp at size; simp [size]
  | some w =>
    simp only [Bool.and_eq_true,beq_iff_eq] at size
    rw [← size.1]
    exact lower ok safe size.2

#print axioms fits
#print axioms lower
#print axioms least
end No.DestinationPeak
