import SlotPeak
import ExactSweep

/- The integer allocator has a different lifetime from the field
   allocator. A word is born when its defining gate executes and
   remains live for gate checks and declaration-order emissions. -/
namespace No.ExactPeak
open ExactSweep SlotPeak
open SlotSweep (Colors)

-- Translate the original gate index to the exact schedule, which can
-- interleave zero or more declaration visits after every gate.
def locate : List Event → Nat → Nat
  | [], _ => 0
  | .emit _ :: es, n => locate es n + 1
  | _ :: _, 0 => 0
  | _ :: es, n+1 => locate es n + 1

private theorem located (es : List Event) (k : Nat) :
    es[locate es k]?.bind Event.gate = (es.filterMap Event.gate)[k]? := by
  induction es generalizing k with
  | nil => simp
  | cons e es ih => cases e <;> cases k <;> simp [locate,Event.gate,ih]

theorem original (p : Record.Plan) (k : Nat) :
    let es := events p
    es[locate es k]?.bind Event.gate = p.gates[k]? := by
  dsimp only
  rw [located,gate_order]

def witness (p : Record.Plan) (w : Witness) : Bool :=
  let es := events p
  p.gates[w.gate]?.isSome && cover Event.writes Event.reads es (locate es w.gate) w.wires

def optimal (p : Record.Plan) := certify (validate p) (witness p)

theorem fits {p c} (safe : validate p c = true) (k : Nat) :
    Fits c.slot c.peak (liveAt Event.writes Event.reads (events p) k []) := by
  obtain ⟨o,ready⟩ := resident safe k
  intro i hi
  simp only [liveAt,List.append_nil] at hi
  obtain ⟨bound,first⟩ := ready i hi.1 hi.2
  refine ⟨bound,?_⟩
  intro j hj equal
  simp only [liveAt,List.append_nil] at hj
  rw [equal,(ready j hj.1 hj.2).2] at first
  exact (Option.some.inj (Option.some.inj first)).symm

theorem lower {p c w} (safe : validate p c = true) (ok : witness p w = true) :
    w.wires.length ≤ c.peak :=
  lowerAt (Bool.and_eq_true_iff.mp ok).2 (fits safe _)

theorem minimum {p c w} (claimed : optimal p c w = true) :
    validate p c = true ∧ ∀ d, validate p d = true → c.peak ≤ d.peak :=
  least claimed (fun _ checked _ valid => lower checked valid)

-- The same minimum-size scratch works for every compact record,
-- preserving the declaration sequence on success and all rejections.
theorem replay {p c w d} (claimed : optimal p c w = true)
    (other : validate p d = true) (data : List Nat) :
    c.peak ≤ d.peak ∧ replayExact p c data = replayExact p d data := by
  obtain ⟨ok,small⟩ := minimum claimed
  exact ⟨small d other,Option.ext fun _ => (replay_iff ok).trans (replay_iff other).symm⟩

#print axioms original
#print axioms fits
#print axioms minimum
#print axioms replay
end No.ExactPeak
