import RangeReceipts
import LiteralAddress

/- One round grant controls the work watchdog and the literal quota.
   The caller marks continuation menus from the complete request history.
   A sign, a payload bit and an unrelated binary choice have no such mark. -/
namespace No.RangeBound.Literal
set_option autoImplicit false
open Window (Bits)
open LiteralAddress (encode requests binary)
open DyadicExposure Exposure
open FrontierCut.Retry (Meter Expired)
open Receipts

abbrev Gate := List Request → Bool

def continued (gate : Gate) (past : List Request) (r : Request) :=
  gate past && r.count == 2 && r.weights.isEmpty && r.index == 1

-- Include every occurrence, even repeated choices of the same rank.
def count (gate : Gate) (past : List Request) : List Request → Nat
  | [] => 0
  | r::rs => (continued gate past r).toNat + count gate (past ++ [r]) rs

theorem count_append (gate : Gate) (past xs ys : List Request) :
    count gate past (xs ++ ys) =
      count gate past xs + count gate (past ++ xs) ys := by
  induction xs generalizing past with
  | nil => simp [count]
  | cons r xs ih => simp [count,ih,Nat.add_assoc]

theorem count_mono (gate : Gate) {xs ys : List Request} (sub : xs <+: ys) :
    count gate [] xs ≤ count gate [] ys := by
  obtain ⟨tail,rfl⟩ := sub
  rw [count_append]
  exact Nat.le_add_right _ _

-- An empty allowance still permits a zero marker. A one marker with
-- no allowance stops before its low bit, keeping the prefix live.
def remaining (gate : Gate) (past : List Request) (width : Nat) : List Request → Option Nat
  | [] => some width
  | r::rs =>
    if continued gate past r then
      match width with
      | 0 => none
      | k+1 => remaining gate (past ++ [r]) k rs
    else remaining gate (past ++ [r]) width rs

theorem remaining_iff {gate : Gate} {past rs : List Request} {width left : Nat} :
    remaining gate past width rs = some left ↔ count gate past rs + left = width := by
  induction rs generalizing width past with
  | nil => simp [remaining,count,eq_comm]
  | cons r rs ih =>
    cases mark : continued gate past r <;> cases width <;>
      simp [remaining,count,mark,ih] <;> omega

-- The client starts at the magnitude marker after any sign choice.
def Marked (gate : Gate) (past : List Request) : Bits → Prop
  | [false] => gate past = true
  | true::b::rest => gate past = true ∧ gate (past ++ [binary true]) = false ∧
      Marked gate (past ++ [binary true,binary b]) rest
  | _ => False

theorem count_code {gate : Gate} {past : List Request} {n : Nat}
    (marked : Marked gate past (encode n)) :
    count gate past (requests (encode n)) = (n+1).log2 := by
  induction n using encode.induct generalizing past with
  | case1 => simp [encode,requests,count,continued,binary,show (1:Nat).log2 = 0 from rfl]
  | case2 n ih =>
    rw [encode,Marked] at marked
    obtain ⟨yes,no,tail⟩ := marked
    rw [encode,Nat.log2_def (n+1+1),if_pos (by omega),show (n+1+1)/2 = n/2+1 by omega]
    change count _ _ (binary true :: binary _ :: requests (encode (n/2))) = _
    rw [count,count,List.append_assoc,List.singleton_append,ih tail]
    simp [continued,yes,no,show (binary true).count = 2 from rfl,
      show (binary true).index = 1 from rfl,show (binary true).weights = [] from rfl,
      Nat.add_comm]

-- A sufficient quantum for a fixed witness. Only the metered work
-- contributes to the actual charge of a probe.
def need (work first total : Nat) := max work (total*first)

theorem fits {work first total q : Nat} (positive : 0 < first) :
    need work first total ≤ q ↔ work ≤ q ∧ total ≤ q / first := by
  rw [need,Nat.max_le,Nat.le_div_iff_mul_le positive]

theorem timed {budget grant work first total : Nat} {m : Meter}
    (hit : Expired budget grant work m) :
    Expired budget grant (need work first total) m := by
  obtain ⟨out,low,late⟩ := hit
  have le : work ≤ need work first total := Nat.le_max_left ..
  refine ⟨out,Nat.lt_of_lt_of_le low le,?_⟩
  intro p
  obtain ⟨a,b,c,d,e⟩ := late p
  exact ⟨a,b,c,d,Nat.lt_of_lt_of_le e le⟩

variable {α σ : Type} {g : Witness.Goal α} {h : Height.Schedule} {state : Height.State α}
  {meter : Meter} {bonus : Bool} {gate : Gate} {next : σ → Action σ α}
  {start last paused : σ} {past : List Request} {work : Nat} {e : Observation α}

-- The receipt includes the selected continuation. Its payload bit
-- has not yet been requested. The count before it is the whole quota.
theorem height_literal
    (witness : Follows next start g.path last) (stop : next last = .stop (some g.value))
    (first : 0 < g.first) (cost : g.cost = need work g.first (count gate [] g.path))
    (trace : Trace next start (past ++ [binary true]) paused e)
    (marker : gate past = true)
    (empty : remaining gate [] (state.clock.quantum / g.first) past = some 0)
    (paid : Witness.Probe g state.toWitness meter e bonus) :
    Height.Legal g h state (.park bonus meter e (.literal (count gate [] past + 1))) := by
  rw [remaining_iff,Nat.add_zero] at empty
  refine ⟨paid,first,by rw [empty],?_⟩
  rintro ⟨i,l,r⟩
  have target := Trace.of_replay witness g.replayed (some g.value)
  have sub := (trace.nested target stop paid.size g.precision r l).1
  have bound := count_mono gate sub
  rw [count_append,List.nil_append,count,count] at bound
  have one : continued gate past (binary true) = true := by simp [continued,marker,binary]
  rw [one,Bool.toNat_true,Nat.add_zero] at bound
  rw [cost]
  exact Nat.le_trans (Nat.mul_le_mul_right _ bound) (Nat.le_max_right ..)

-- Identical repeated ranks each consume one continuation. The low
-- bit is also one, but is never a continuation gate.
#guard Id.run do
  let gate : Gate := fun p => p.length % 3 != 1
  let code := requests (encode 2)
  return remaining gate [] 1 code == some 0 &&
    (remaining gate [] 1 (code ++ [binary true])).isNone &&
    remaining gate [] 2 (code ++ code) == some 0 &&
    need 310 256 (count gate [] (code ++ code)) == 512

#print axioms count_append
#print axioms remaining_iff
#print axioms count_code
#print axioms fits
#print axioms timed
#print axioms height_literal
end No.RangeBound.Literal
