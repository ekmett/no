import GoldPaddedTape

/- Read at most as many whole words as there are successes still
   needed. Even if every word succeeds, no byte from the following
   stage can enter this chunk. Rejection consumes one whole word. -/
namespace No.GoldPaddedChunks
open Encoding (Bytes decode)
open ProverBytes (Draw)

structure State (q : Nat) where
  left : Nat
  rev : List (Fin q)

variable {q : Nat}

def State.need (s : State q) (d : Draw q) := min s.left 1024 * d.width

theorem bounded (s : State q) (d : Draw q) (left : 0 < s.left) (pos : 0 < d.width) :
    0 < s.need d ∧ s.need d ≤ 1024*d.width :=
  ⟨Nat.mul_pos (by omega : 0 < min s.left 1024) pos, Nat.mul_le_mul_right _ (Nat.min_le_right ..)⟩

private def advance (s : State q) (d : Draw q) (bytes : Bytes) : State q :=
  match d.sample (decode bytes) with
  | none => s
  | some x => ⟨s.left-1,x::s.rev⟩

private def feed (d : Draw q) : Nat → State q → Bytes → State q
  | 0, s, _ => s
  | n+1, s, chunk =>
    feed d n (advance s d (chunk.take d.width)) (chunk.drop d.width)

-- Called only with a complete request, as specified by more.
def State.step (s : State q) (d : Draw q) (chunk : Bytes) : State q :=
  feed d (min s.left 1024) s chunk

def State.run (s : State q) (d : Draw q) (tape : Bytes) :=
  GoldPaddedTape.loop d s.left tape s.rev

theorem start (d : Draw q) (k : Nat) (tape : Bytes) :
    (State.mk k []).run d tape = GoldPaddedTape.scan d k tape := rfl

theorem finished (s : State q) (d : Draw q) (tape : Bytes) (done : s.left = 0) :
    s.run d tape = some (s.rev.reverse,tape) := by
  rw [State.run,done,GoldPaddedTape.loop]

private theorem one (s : State q) (d : Draw q) (tape : Bytes)
    (left : 0 < s.left) (pos : 0 < d.width) :
    s.run d tape = if d.width ≤ tape.length then
      (advance s d (tape.take d.width)).run d (tape.drop d.width) else none := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt left)
  rw [State.run,hk,GoldPaddedTape.loop]
  by_cases room : d.width ≤ tape.length
  · have len : (tape.take d.width).length = d.width := by
      rw [List.length_take,Nat.min_eq_left room]
    rw [dif_pos ⟨pos,len⟩,if_pos room]
    unfold advance
    cases d.sample (decode (tape.take d.width)) <;> simp [State.run,hk]
  · have bad : ¬ (0 < d.width ∧ (tape.take d.width).length = d.width) := by
      rw [List.length_take]
      omega
    rw [dif_neg bad,if_neg room]

private theorem remains (s : State q) (d : Draw q) (word : Bytes) (n : Nat)
    (h : n+1 ≤ s.left) : n ≤ (advance s d word).left := by
  unfold advance
  split
  · omega
  · change n ≤ s.left - 1
    omega

private theorem insufficient (d : Draw q) (s : State q) (tape : Bytes) (n : Nat)
    (bound : n ≤ s.left) (few : tape.length < n * d.width) : s.run d tape = none := by
  induction n generalizing s tape with
  | zero => simp at few
  | succ n ih =>
    have pos : 0 < d.width := Nat.pos_of_ne_zero (by intro e; simp [e] at few)
    rw [one s d tape (by omega) pos]
    split
    · apply ih _ _ (remains _ _ _ _ bound)
      rw [List.length_drop]
      rw [Nat.succ_mul] at few
      omega
    · rfl

theorem short (s : State q) (d : Draw q) {tape : Bytes} (h : tape.length < s.need d) :
    s.run d tape = none :=
  insufficient d s tape _ (Nat.min_le_left ..) h

private theorem consume (d : Draw q) (pos : 0 < d.width) (s : State q)
    (chunk suffix : Bytes) (n : Nat) (bound : n ≤ s.left)
    (len : chunk.length = n * d.width) :
    s.run d (chunk ++ suffix) = (feed d n s chunk).run d suffix := by
  induction n generalizing s chunk with
  | zero =>
    have nil : chunk = [] := List.length_eq_zero_iff.mp (by simpa using len)
    rw [nil,List.nil_append,feed]
  | succ n ih =>
    rw [Nat.succ_mul] at len
    have room : d.width ≤ chunk.length := by omega
    rw [one s d _ (by omega) pos,if_pos (by rw [List.length_append]; omega),
      List.take_append_of_le_length room,List.drop_append_of_le_length room,feed]
    exact ih _ _ (remains s d _ n bound) (by rw [List.length_drop]; omega)

theorem more (s : State q) (d : Draw q) {chunk : Bytes} (suffix : Bytes)
    (len : chunk.length = s.need d) (_left : 0 < s.left) (pos : 0 < d.width) :
    s.run d (chunk ++ suffix) = (s.step d chunk).run d suffix :=
  consume d pos s chunk suffix (min s.left 1024) (Nat.min_le_left ..) len

#print axioms bounded
#print axioms start
#print axioms finished
#print axioms short
#print axioms more
end No.GoldPaddedChunks
