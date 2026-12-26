import SimulationWords

/- Read one complete 32-byte block at the next unused position.
   The absence of an answer is distinct from a valid zero word. -/
namespace No.SimulationBackground
set_option autoImplicit false
open SaltedBatch (Word Schedule)
variable {A : Type} {n : Nat}

private def block (bg : Nat → Option ByteArray) (j : Nat) : Option Word := do
  let a ← bg j
  guard (a.size = 32)
  return Fin.ofNat _ (Encoding.decode a.data.toList)

private theorem read_exact (a : ByteArray) (size : a.size = 32) :
    Fin.ofNat (2^256) (Encoding.decode a.data.toList) = SimulationWords.stream a 0 := by
  have full : (a.extract 0 32).data.toList = a.data.toList := by
    rw [← size]
    simp [ByteArray.extract,ByteArray.copySlice,ByteArray.empty,ByteArray.emptyWithCapacity,
      ByteArray.size]
  simp [SimulationWords.stream,full,size]

private theorem block_iff (bg : Nat → Option ByteArray) (j : Nat) (w : Word) :
    block bg j = some w ↔
      ∃ a, bg j = some a ∧ a.size = 32 ∧ SimulationWords.stream a 0 = w := by
  cases got : bg j with
  | none => simp [block,got]
  | some a =>
    by_cases size : a.size = 32
    · simp [block,got,guard,size,read_exact a size]
    · simp [block,got,guard,size,Option.bind_eq_some_iff]

def stream (q : Schedule.Reads A n) (bg : Nat → Option ByteArray) :=
  checked q (block bg)

theorem stream_iff {q : Schedule.Reads A n} {bg : Nat → Option ByteArray} {out : Result A} :
    stream q bg = some out ↔
      ∃ draw, measure q draw = out ∧ ∀ j < out.draws,
        ∃ a, bg j = some a ∧ a.size = 32 ∧ SimulationWords.stream a 0 = draw j := by
  simp only [stream,checked_iff,block_iff]

theorem stream_of (q : Schedule.Reads A n) (bg : Nat → Option ByteArray) (draw : Nat → Word)
    (ok : ∀ j < (measure q draw).draws,
      ∃ a, bg j = some a ∧ a.size = 32 ∧ SimulationWords.stream a 0 = draw j) :
    stream q bg = some (measure q draw) :=
  stream_iff.mpr ⟨draw,rfl,ok⟩

theorem stream_prefix {q : Schedule.Reads A n} {bg : Nat → Option ByteArray} {out : Result A}
    (hit : stream q bg = some out) (other : Nat → Option ByteArray)
    (same : ∀ j < out.draws, other j = bg j) :
    stream q other = some out := by
  obtain ⟨draw,ok,used⟩ := stream_iff.mp hit
  exact stream_iff.mpr ⟨draw,ok,fun j lt => by rw [same j lt]; exact used j lt⟩

-- If the preceding blocks match the run, no future input can make
-- up for a missing, truncated or oversized block at the next miss.
theorem shortage (q : Schedule.Reads A n) (bg : Nat → Option ByteArray) (draw : Nat → Word)
    {i : Nat} (needed : i < (measure q draw).draws)
    (prior : ∀ j < i,
      ∃ a, bg j = some a ∧ a.size = 32 ∧ SimulationWords.stream a 0 = draw j)
    (bad : ∀ a, bg i = some a → a.size ≠ 32) : stream q bg = none := by
  cases ran : stream q bg with
  | none => rfl
  | some out =>
    obtain ⟨other,rfl,used⟩ := stream_iff.mp ran
    have before : (measure q other).draws ≤ i := by
      apply Nat.le_of_not_gt
      intro more
      obtain ⟨a,read,size,_⟩ := used i more
      exact bad a read size
    have eq : measure q other = measure q draw := by
      apply prefix_eq
      intro j lt
      obtain ⟨a,ha,_,x⟩ := used j lt
      obtain ⟨b,hb,_,y⟩ := prior j (Nat.lt_of_lt_of_le lt before)
      cases Option.some.inj (ha.symm.trans hb)
      exact x.symm.trans y
    rw [eq] at before
    exact False.elim (Nat.not_lt_of_le before needed)

-- A cache hit costs no word. A changed row at the same site
-- needs one more exact block even for the final request.
#guard
  let key : SaltedBatch.Key := ⟨(⟨0,0⟩,3),0,[7]⟩
  let q : Schedule.Reads (List Word) 4096 :=
    .ask key fun a => .ask key fun b =>
    .ask {key with row := [8]} fun c => .done [a,b,c]
  let bytes := fun n => ByteArray.mk (Array.replicate n 0)
  let bg := fun last i => if i = 0 then some (bytes 32) else if i = 1 then last else none
  let second := ByteArray.mk ((Array.replicate 32 0).set! 0 7)
  match stream q (bg (some second)) with
  | none => false
  | some result =>
    result.value == [0,0,7] && result.reads == 3 && result.draws == 2 &&
    (stream q (bg none)).isNone && (stream q (bg (some (bytes 31)))).isNone &&
    (stream q (bg (some (bytes 33)))).isNone

#print axioms stream_prefix
#print axioms shortage
#print axioms stream_iff
#print axioms stream_of
end No.SimulationBackground
