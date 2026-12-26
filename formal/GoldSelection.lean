import NativeDraw
import HonestRate
import NativeWorld
import FreshExact
import ProverBytes
import GoldCell

/- Availability of the actual bounded first-success scan. All counts
   range over complete finite worlds, with no prior success filter. The
   single-block rejection count uses the actual masked candidate and test.
   It is a symbolic finite count, not a prime-density estimate. -/
namespace No.GoldSelection
open Encoding NativeProjection
open NativeWorld (Tape hashes pool)
open NativeRaw (Support Agree Blind)
open Distance (count)
open Classical
noncomputable section

def message (pin : Bytes) (i : Nat) :=
  "No/projection/254/v1".toUTF8.data.toList ++ (pin ++ little 4 i)

def reject (b : Bytes) :=
  PrimeCheck.test (CandidateMask.key (decode (b.take 16))) (decode (b.drop 16)) = none

def misses := count (ProverBytes.tape 32) reject

def before (pin : Bytes) (n : Nat) (w : Tape) :=
  ∀ i < n, reject ((hashes w).shake (message pin i) 32)

theorem exhausted (pin : Bytes) (w : Tape) :
    select (hashes w) pin = none ↔ before pin limit w := by
  have len (msg) : ((hashes w).shake msg 32).length = 32 :=
    (NativeWorld.xof w).size .shake msg 32
  rw [HonestRate.no_candidate_pin pin len]
  simp [before,reject,candidate,message,len,guard,and_assoc]

private theorem separate {p q : Bytes} {i j : Nat} (hp : p.length = 32) (hq : q.length = 32)
    (hi : i < limit) (hj : j < limit) (same : message p i = message q j) :
    p = q ∧ i = j := by
  have eq := PriorFixation.distinct (pin:=⟨p,hp⟩) (pin':=⟨q,hq⟩)
    (i:=⟨i,Nat.lt_trans hi (by decide)⟩) (j:=⟨j,Nat.lt_trans hj (by decide)⟩) same
  exact ⟨congrArg Subtype.val eq.1,congrArg Fin.val eq.2⟩

variable {support : Support} {horizon : Nat} {pin : Bytes} {s : List Tape}

structure Scan (support : Support) (horizon : Nat) (pin : Bytes) (s : List Tape) : Prop where
  width : pin.length = 32
  covered : ∀ i < limit, (.shake,message pin i) ∈ support
  unseen : ∀ i < limit, Blind hashes (pool support horizon) s .shake (message pin i) 0

namespace Scan
variable (scan : Scan support horizon pin s)
include scan

private theorem next {n : Nat} (lt : n < limit) :
    2^256 * count s (before pin (n+1)) = count s (before pin n) * misses := by
  let prior := s.filter fun w => decide (before pin n w)
  have blind : Blind hashes (pool support horizon) prior .shake (message pin n) 0 := by
    apply (scan.unseen n lt).filter (Nat.le_refl _)
    intro x y eq
    have same (i) (hi : i < n) :
        (hashes x).shake (message pin i) 32 = (hashes y).shake (message pin i) 32 := by
      apply eq .shake _ _ (.inl _)
      intro e
      have ij := (separate scan.width scan.width (Nat.lt_trans hi lt) lt (Prod.mk.inj e).2).2
      exact Nat.ne_of_lt hi ij
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,before]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]
  let read := fun w => (hashes w).shake (message pin n) 32
  have law : FreshDraw.Fresh prior read (ProverBytes.tape 32).length := by
    rw [ProverBytes.size]
    exact (NativeWorld.laws support horizon).first (scan.covered n lt) blind
  have inside (w : Tape) : read w ∈ ProverBytes.tape 32 := by
    have len : (read w).length = 32 := (NativeWorld.xof w).size .shake _ _
    exact len ▸ ProverBytes.all (read w)
  have here := FreshDraw.supported law (fun w _ => inside w) reject
  rw [ProverBytes.size,show prior.length = count s (before pin n) from Distance.filter_count ..] at here
  suffices count s (before pin (n+1)) = count prior (reject ∘ read) by rw [this]; exact here
  rw [← Distance.filter_count,← Distance.filter_count]
  unfold prior
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,before,Function.comp_apply,read]
  exact ⟨fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩,fun ⟨here,rest⟩ i hi => by
    by_cases last : i = n
    · exact last.symm ▸ here
    exact rest i (by omega)⟩

theorem prefix_count (n : Nat) (le : n ≤ limit) :
    (2^256)^n * count s (before pin n) = s.length * misses^n := by
  induction n with
  | zero =>
    have zero : count s (before pin 0) = s.length := by
      rw [← Distance.filter_count,List.filter_eq_self.mpr (by simp [before])]
    rw [zero,Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,scan.next le,← Nat.mul_assoc,
      ih (Nat.le_of_succ_le le),Nat.mul_assoc,Nat.pow_succ]

theorem exhaustion :
    (2^256)^limit * count s (fun w => select (hashes w) pin = none) =
      s.length * misses^limit := by
  rw [show (fun w => select (hashes w) pin = none) = before pin limit from
    funext fun w => propext (exhausted pin w)]
  exact scan.prefix_count _ (Nat.le_refl _)
end Scan


def chosen (w : Tape) (pin : Bytes) :=
  (select (hashes w) pin).map fun s => s.field.q

private def candidateQ (w : Tape) (pin : Bytes) (i : Nat) :=
  FreshDraw.candidate (NativeRetry.pair ((hashes w).shake (message pin i) 32)).1

private theorem union {A : Type} (xs : List A) {N K : Nat} {bad : A → Tape → Prop}
    (law : ∀ a ∈ xs, N * count s (bad a) ≤ K) :
    N * count s (fun w => ∃ a ∈ xs, bad a w) ≤ xs.length * K := by
  induction xs with
  | nil => rw [Distance.count_zero (by simp),Nat.mul_zero,List.length_nil,Nat.zero_mul]; exact Nat.le_refl _
  | cons a xs ih =>
    obtain ⟨left,right⟩ := List.forall_mem_cons.mp law
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.union _))
    rw [Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add (ih right) left

-- A previously fixed modulus can reappear only through one of the
-- scanned candidate slots. This also counts every rejected slot.
theorem Scan.point (scan : Scan support horizon pin s) (q : Nat) :
    2^124 * count s (fun w => chosen w pin = some q) ≤ limit * s.length := by
  have fresh (i : Nat) (hi : i ∈ List.range limit) :
      2^124 * count s (fun w => candidateQ w pin i = q) ≤ s.length := by
    have lt := List.mem_range.mp hi
    have raw := (NativeWorld.laws support horizon).first (scan.covered i lt) (scan.unseen i lt)
    let j : PriorFixation.Counter := ⟨i,Nat.lt_trans lt (by decide)⟩
    have law := NativeDraw.slot (hashes:=hashes) (pin:=⟨pin,scan.width⟩) (i:=j)
      (fun w _ => (NativeWorld.xof w).size .shake _ 32) raw
    exact FreshDraw.fresh_modulus law q
  have bound := union (bad:=fun i w => candidateQ w pin i = q) _ fresh
  rw [List.length_range] at bound
  apply Nat.le_trans _ bound
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro w _ hit
  obtain ⟨sel,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  have first := NativeProjection.first ok
  refine ⟨sel.counter,List.mem_range.mpr first.1,?_⟩
  have same := NativeRetry.first_pair (root:=⟨pin,scan.width⟩) first
  exact congrArg PrimeCheck.modulus (Prod.mk.inj same).1

private theorem separateScan {other : Bytes} (hp : pin.length = 32)
    (hq : other.length = 32) (ne : pin ≠ other) {i : Nat} (hi : i < limit) {x y : Tape}
    (same : Agree (hashes x) (hashes y) .shake (message pin i) 0) :
    chosen x other = chosen y other := by
  have transfer {x y : Tape} (h : Agree (hashes x) (hashes y) .shake (message pin i) 0)
      {sel} (ok : select (hashes x) other = some sel) : select (hashes y) other = some sel := by
    refine select_eq ok ?_
    intro j le
    have eq : (hashes x).shake (message other j) 32 = (hashes y).shake (message other j) 32 := by
      apply h .shake _ _ (.inl _)
      intro id
      exact ne (separate hp hq hi (Nat.lt_of_le_of_lt le (first ok).1) (Prod.mk.inj id).2.symm).1
    unfold candidate
    unfold message at eq
    rw [eq]
  unfold chosen
  cases a : select (hashes x) other with
  | some sel => rw [transfer same a]
  | none =>
    cases b : select (hashes y) other with
    | none => rfl
    | some sel =>
      have bad := transfer (fun g m n h => (same g m n h).symm) b
      rw [a] at bad
      contradiction

theorem Scan.repeatAt (scan : Scan support horizon pin s) {other : Bytes}
    (hq : other.length = 32) (ne : pin ≠ other) :
    2^124 * count s (fun w => ∃ q, chosen w pin = some q ∧ chosen w other = some q) ≤
      limit * s.length := by
  apply GoldCell.aggregate (fun w => chosen w other) none
  rintro x _ ⟨q,_,hq'⟩
  let branch := NativeRaw.part s (fun w => chosen w other) (chosen x other)
  have fresh : Scan support horizon pin branch := by
    exact ⟨scan.width,scan.covered,fun i hi => (scan.unseen i hi).part_eq _
      (fun _ _ agree => separateScan scan.width hq ne hi agree) _⟩
  apply Nat.le_trans _ (fresh.point q)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro y mem ⟨q',a,b⟩
  exact a.trans (b.symm.trans ((NativeRaw.member.mp mem).2.trans hq'))

def Exhausted (ps : List Bytes) (w : Tape) :=
  ∃ pin ∈ ps, select (hashes w) pin = none

def Repeated (ps : List Bytes) (w : Tape) :=
  ¬(ps.filterMap (chosen w)).Nodup

variable {ps : List Bytes} (covered : ∀ p ∈ ps, Scan support horizon p s)
include covered

theorem empty_scan :
    (2^256)^limit * count s (Exhausted ps) ≤
      ps.length * misses^limit * s.length := by
  rw [Nat.mul_assoc,Nat.mul_comm (misses^limit)]
  apply union (bad:=fun p w => select (hashes w) p = none)
  exact fun p hp => Nat.le_of_eq (covered p hp).exhaustion

theorem duplicates (nd : ps.Nodup) :
    2^124 * count s (Repeated ps) ≤ (List.range ps.length).sum * limit * s.length := by
  induction ps with
  | nil =>
    rw [Distance.count_zero (by simp [Repeated]),Nat.mul_zero]
    exact Nat.zero_le _
  | cons p rest ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp covered
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    have meet := union rest
      (bad:=fun other w => ∃ q, chosen w p = some q ∧ chosen w other = some q)
      (fun other mem => here.repeatAt (tail other mem).width (by rintro rfl; contradiction))
    rw [List.length_cons,List.range_succ,List.sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.add_comm _ rest.length,Nat.add_mul,Nat.add_mul,Nat.mul_assoc rest.length]
    apply Nat.le_trans _ (Nat.add_le_add meet (ih tail nd))
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Distance.union _)
    apply Distance.mono
    intro w _ bad
    apply Classical.or_iff_not_imp_left.mpr
    intro fresh good
    apply bad
    rw [List.filterMap_cons]
    split
    · exact good
    · rename_i q same
      refine List.nodup_cons.mpr ⟨?_,good⟩
      intro seen
      obtain ⟨other,mem,eq⟩ := List.mem_filterMap.mp seen
      exact fresh ⟨other,mem,q,same,eq⟩

#print axioms Scan.exhaustion
#print axioms Scan.point
#print axioms Scan.repeatAt
#print axioms empty_scan
#print axioms duplicates
end
end No.GoldSelection
