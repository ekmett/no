import IntegerInput
import InputCharge
import PooledCalc

/- Reading a hidden input trailer. Only the complete words preceding
   the first unpaid digit or lexical error enter the caller's pool.
   The cost of a successful word is its original digit count. -/
namespace No.PooledInput
open InputCharge WordPool SharedCalc.Pooled

def load (h : Hash) : Store → List Literal → Option (List Word × Store)
  | s,[] => some ([],s)
  | s,x::xs => do
    let (w,t) ← Numeral.token h s x.minus x.word
    let (tail,u) ← load h t xs
    return (w::tail,u)

def readback (s : Store) (ws : List Word) :=
  ws.map fun w => (WordPool.read s.values w false).map AnswerKey.Cell.value

variable {s t : Store} {h : Hash}

theorem loaded (xs : List Literal) (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + xs.length ≤ radix) :
    ∃ ws t, load h s xs = some (ws,t) ∧ Growth h s t xs.length ∧
      (∀ w ∈ ws, w.length = 4) ∧ readback t ws = xs.map (some ∘ Literal.value) := by
  induction xs generalizing s with
  | nil => exact ⟨[],s,rfl,Growth.refl live _,by simp,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    have spare : s.values.size < radix := by omega
    have token : Numeral.token h s x.minus x.word =
        some (Arithmetic.issue h s x.value) := by
      rw [Numeral.token_eq live spare cache,x.exact];rfl
    let pair := Arithmetic.issue h s x.value
    have event := allocated live spare (x.value,false)
    rw [materialize_eq] at event
    have keep : Growth h s pair.2 1 := event.2
    have bound := keep.limit
    obtain ⟨ws,u,done,next,width,exact⟩ := ih keep.live (cache.kept keep.same) (by omega)
    obtain ⟨size,c,got,eq⟩ := Holds.kept event.1 next.same
    refine ⟨pair.1::ws,u,?_,by simpa [Nat.add_comm 1] using keep.compose next,
      List.forall_mem_cons.mpr ⟨size,width⟩,?_⟩
    · rw [load,token]
      simp [done,pair] at done ⊢
    · change (WordPool.read u.values pair.1 false).map _ :: readback u ws = _
      change WordPool.read u.values pair.1 false = some c at got
      rw [got,Option.map_some,exact,List.map_cons]
      exact congrArg (fun v => some v :: _) (congrArg Prod.fst eq)

structure Report where
  pool : Store
  words : List Word
  trace : Trace
  complete : Bool

-- The lexical prefix contains no conversion work. On an exhausted
-- word the unpaid position is exactly its zero-based source index.
def run (h : Hash) (s : Store) (n : Nat) (tokens : List String) (fuel : Nat) :
    Option Report := do
  let (xs,valid) := input n tokens
  let trace := charge (visitsAt 0 (xs.map Literal.width)) fuel
  let count := trace.unpaid.getD xs.length
  let (ws,t) ← load h s (xs.take count)
  return ⟨t,ws,trace,valid && trace.unpaid.isNone⟩

def replay (h : Hash) (s : Store) (n tokens fuel) :=
  (run h s n tokens fuel).map fun r => (r.pool.rewind h s.values.size,r.complete)

-- A malformed token or delimiter can follow a valid prefix. Earlier
-- words remain available for the trial, and only those words whose
-- final digit was paid can have allocated a new entry.
theorem prefix_ok (live : History h s) (cache : Numeral.Cached s) (n tokens fuel)
    (room : s.values.size + n ≤ radix) :
    let (xs,valid) := input n tokens
    let trace := charge (visitsAt 0 (xs.map Literal.width)) fuel
    let paid := xs.take (trace.unpaid.getD xs.length)
    ∃ r, run h s n tokens fuel = some r ∧ Growth h s r.pool paid.length ∧
      r.trace = trace ∧ r.complete = (valid && trace.unpaid.isNone) ∧
      (∀ w ∈ r.words, w.length = 4) ∧
      readback r.pool r.words = paid.map (some ∘ Literal.value) := by
  have bound := (input_bound n tokens).1
  rw [run]
  cases raw : input n tokens with
  | mk xs valid =>
    rw [raw] at bound
    let trace := charge (visitsAt 0 (xs.map Literal.width)) fuel
    let paid := xs.take (trace.unpaid.getD xs.length)
    have small : paid.length ≤ n := Nat.le_trans (List.length_take_le' ..) bound
    obtain ⟨ws,t,done,more,width,values⟩ := loaded paid live cache (by omega)
    exact ⟨⟨t,ws,trace,valid && trace.unpaid.isNone⟩,by simp [paid,trace] at done; simp [done,trace],
      more,rfl,rfl,width,values⟩

-- This is the input phase only. Spending the last tick on the last
-- digit permits conversion but cannot pay for any subsequent LF work.
theorem replay_eq (live : History h s) (cache : Numeral.Cached s) (n tokens fuel)
    (room : s.values.size + n ≤ radix) :
    replay h s n tokens fuel =
      some (s,(scan n tokens).any (fun p => decide (p.2.length ≤ fuel))) := by
  have facts := prefix_ok live cache n tokens fuel room
  rw [scan]
  cases raw : input n tokens with
  | mk xs valid =>
    rw [raw] at facts
    obtain ⟨r,done,grow,_,result,_⟩ := facts
    rw [replay,done,Option.map_some,grow.restore,result]
    have paid (xs : List Nat) : xs[fuel]?.isNone = decide (xs.length ≤ fuel) := by
      apply Bool.eq_iff_iff.mpr; simp
    cases valid with
    | false => rfl
    | true => simp [guard,charged,paid]

theorem scanned {n tokens vs labels} (read : scan n tokens = some (vs,labels))
    (live : History h s) (cache : Numeral.Cached s) (fuel)
    (room : s.values.size + n ≤ radix) :
    let trace := charge labels fuel
    let paid := vs.toList.take (trace.unpaid.getD vs.size)
    ∃ r, run h s n tokens fuel = some r ∧ Growth h s r.pool paid.length ∧
      r.trace = trace ∧ (r.complete ↔ labels.length ≤ fuel) ∧
      (∀ w ∈ r.words, w.length = 4) ∧ readback r.pool r.words = paid.map some := by
  have facts := prefix_ok live cache n tokens fuel room
  rw [scan] at read
  cases raw : input n tokens with
  | mk xs valid =>
    rw [raw] at facts read
    cases valid with
    | false => contradiction
    | true =>
      simp [guard] at read
      obtain ⟨rfl,rfl⟩ := read
      obtain ⟨r,done,grow,trace,accepted,width,values⟩ := facts
      refine ⟨r,done,by simpa using grow,trace,?_,width,?_⟩
      · simp [accepted,charged]
      · simpa [List.map_take] using values

-- The source arity fixes the ordered input list in the original
-- certificate. The caller supplies the preceding claim judgment.
theorem certificate {bits source p vs} (src : SignedText.problem bits source = some p)
    (ready : p.call.Realizes vs) (live : History h s) (cache : Numeral.Cached s) (fuel)
    (room : s.values.size + (p.call.args.size - p.call.arity) ≤ radix) :
    let body := (LFSyntax.tokens (SignedText.certificate p vs)).drop (header p vs).length
    let trace := charge (visits p.call vs) fuel
    let xs := p.call.hidden vs
    let paid := xs.toList.take (trace.unpaid.getD xs.size)
    ∃ r, run h s (p.call.args.size-p.call.arity) body fuel = some r ∧
      r.pool.rewind h s.values.size = s ∧ r.trace = trace ∧
      (r.complete ↔ count p.call vs ≤ fuel) ∧ readback r.pool r.words = paid.map some := by
  have ok := InputCharge.complete src vs
  have size : (p.call.hidden vs).size = p.call.args.size - p.call.arity := by
    simp [SignedText.Application.hidden,ready.1]
  rw [size] at ok
  obtain ⟨r,done,grow,trace,good,_,values⟩ := scanned ok live cache fuel room
  rw [visits_length] at good
  exact ⟨r,done,grow.restore,trace,good,values⟩

#print axioms loaded
#print axioms prefix_ok
#print axioms replay_eq
#print axioms scanned
#print axioms certificate
end No.PooledInput
