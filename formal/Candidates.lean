import CandidateMask
import Projection
import CompareLink

/- Selection on a supplied sequence of candidate pairs. Hashing the
   commitment and decoding the byte string are separate operations. -/
namespace No.Candidates
open PrimeCheck

abbrev Pair := Nat × Nat

structure Selection where
  attempts : Nat
  q : Nat
  w : Nat

def selectFrom (offset : Nat) : List Pair → Option Selection
  | [] => none
  | (k,a)::pairs =>
    match test k a with
    | some w => some ⟨offset+1,modulus k,w⟩
    | none => selectFrom (offset+1) pairs

def select := selectFrom 0

private theorem firstFrom {pairs c offset} (h : selectFrom offset pairs = some c) :
    ∃ before k a after,
      pairs = before ++ (k,a)::after ∧ c.attempts = offset + before.length + 1 ∧
      (∀ x ∈ before, test x.1 x.2 = none) ∧
      c.q = modulus k ∧ test k a = some c.w := by
  induction pairs generalizing offset with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,a⟩ := x
    rw [selectFrom] at h
    cases ok : test k a with
    | some w =>
      rw [ok] at h
      cases h
      exact ⟨[],k,a,xs,rfl,rfl,by simp,rfl,ok⟩
    | none =>
      rw [ok] at h
      obtain ⟨prior,m,b,tail,rfl,amount,reject,q,pass⟩ := ih (offset:=offset+1) h
      exact ⟨(k,a)::prior,m,b,tail,rfl,by simp [amount]; omega,
        List.forall_mem_cons.mpr ⟨ok,reject⟩,q,pass⟩

theorem first {pairs c} (h : select pairs = some c) :
    ∃ before k a after,
      pairs = before ++ (k,a)::after ∧ c.attempts = before.length + 1 ∧
      (∀ x ∈ before, test x.1 x.2 = none) ∧
      c.q = modulus k ∧ test k a = some c.w := by
  simpa using firstFrom (offset:=0) (pairs:=pairs) h

theorem selected {pairs c} (ok : select pairs = some c) :
    Proth.Prime c.q ∧ 2^253 < c.q ∧ c.q < 2^254 ∧ Proth.Order c.q c.w (2^128) := by
  obtain ⟨_,k,a,_,_,_,_,q,pass⟩ := first ok
  obtain ⟨p,r,_⟩ := accepted pass
  obtain ⟨lo,hi,_⟩ := range (test_iff.mp pass).1
  rw [q]
  exact ⟨p,lo,hi,r⟩

theorem separated {a b} (ha : Proth.Prime a) (hb : Proth.Prime b) (ne : a ≠ b) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases ha.2 _ (Nat.gcd_dvd_left a b) with one | left
  · exact one
  rcases hb.2 _ (Nat.gcd_dvd_right a b) with one | right
  · exact one
  exact False.elim (ne (left.symm.trans right))

def Certified (q : Nat) := ∃ pairs c, select pairs = some c ∧ c.q = q

theorem bounds {qs : List Nat} (unique : qs.Nodup) (cert : ∀ q ∈ qs, Certified q) :
    qs.Pairwise Nat.Coprime ∧ ∀ q ∈ qs, 2^253 ≤ q := by
  have valid : ∀ q ∈ qs, Proth.Prime q ∧ 2^253 < q := by
    intro q h
    obtain ⟨_,_,ok,rfl⟩ := cert q h
    exact ⟨(selected ok).1,(selected ok).2.1⟩
  exact ⟨List.Pairwise.imp_of_mem (fun x y => separated (valid _ x).1 (valid _ y).1)
    unique,fun q h => Nat.le_of_lt (valid q h).2⟩

theorem projection {qs n bits} (unique : List.Nodup qs)
    (cert : ∀ q ∈ qs, Certified q) (positive : 0 < n) (limit : n < 2^bits)
    (bad : ∀ q ∈ qs, q ∣ n) : 253 * qs.length < bits := by
  obtain ⟨sep,large⟩ := bounds unique cert
  exact Projection.bad_count positive limit sep large bad

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

private def little : List Char → Option Nat
  | [] => some 0
  | a::b::rest => return 16 * (← nibble a) + (← nibble b) + 256 * (← little rest)
  | _ => failure

def decode (s : String) : Option Pair := do
  guard (s.length = 64)
  let x ← little (s.toList.take 32)
  let a ← little (s.toList.drop 32)
  guard (x < 2^128 ∧ a < 2^128)
  return (CandidateMask.key x,a)

def parse (s : String) : Option (List Pair) := do
  guard (s.utf8ByteSize ≤ 6500000)
  let lines := s.trim.splitOn "\n"
  guard (lines.length ≤ 100000)
  lines.mapM decode

theorem decoded {s k a} (h : decode s = some (k,a)) : validK k ∧ a < 2^128 := by
  unfold decode at h
  simp [guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,x,_,_,_,⟨_,lt⟩,rfl,rfl⟩ := h
  exact ⟨CandidateMask.valid x,lt⟩

-- The per-modulus hypotheses below are now supplied by successful
-- arithmetic checks of distinct candidates rather than by the caller.
theorem ring_evidence {p inputs xs scratch ys qs query formula}
    (source : Source.certified query p formula = true)
    (ready : Record.prepare p inputs = some xs) (positive : 0 < p.width)
    (compiled : Record.prepare (Compare.compile p) (inputs ++ scratch) = some ys)
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Compare.compile p).gates (Record.values ys) q)
    (many : (Bridge.bits p.width (Compare.compile p).gates - 1) / 253 < qs.length) :
    ArithmeticLink.link query p formula inputs
      (ArithmeticLink.formula (Record.values xs) formula) .decide = true := by
  obtain ⟨sep,large⟩ := bounds unique cert
  exact Compare.frequent_evidence source ready positive compiled sep large passes many

#print axioms ring_evidence
#print axioms decoded
#print axioms first
#print axioms selected
#print axioms bounds
#print axioms projection
end No.Candidates
