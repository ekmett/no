import GoldRawSound

/- For both supported layouts the 512-query term dominates every
   other single group, including all 177 early coefficients. -/
namespace No.GoldRawRate
open GoldLink GoldCharge GoldRawSound
open GoldFinish (Observer compile)
open NativeWorld (Tape hashes xof)
open GoldProtocol (Mode)
open LinkedRetry (Parameters)
open Extraction (lost)
open Encoding (Bytes)

variable {P : Record.Plan} {m : Mode} {source : String} {proof : Bytes}
  {obs : Observer} {fuel Q G : Nat} {p : Parameters}

private theorem scale (p : Parameters) :
    2^134 * (2^119*(LinkedTrial.outsideSize p.late p.exclusions*p.N)) = p.den := by
  rw [← Nat.mul_assoc]; rfl

theorem step (n : p.late ≤ 2^15) (k : p.early ≤ 2^30)
    (early : p.N = GoldRate.N) (ex : p.exclusions ≤ 9) :
    2^134 * rate p ≤ p.den := by
  let u := LinkedTrial.outsideSize p.late p.exclusions
  have enough : 2^134 * (p.late-1) ≤ u := by
    have low := Nat.mul_le_mul ex n
    unfold u LinkedTrial.outsideSize
    omega
  have coeff : 2^134 * (lost p.late+1) ≤ 2^253 := by unfold lost; omega
  have fold : 2^134 * (2*p.late/6+1) ≤ 2^253 := by omega
  have all : 2^134 * (177*(lost p.early+1)) ≤ p.N := by
    rw [early]
    unfold lost GoldRate.N Goldilocks.p
    omega
  have another : 2^134 * (2*p.early/6+1) ≤ p.N := by unfold lost at all; omega
  have both (x y : Nat) : 2^134 * max x y ≤ p.den ↔ 2^134*x ≤ p.den ∧ 2^134*y ≤ p.den := by omega
  unfold rate
  simp only [both,LinkedRetry.price,LinkedRetry.unitCost,Parameters.rows]
  refine ⟨?_,?_,?_,?_,?_,Nat.le_of_eq (scale p)⟩
  · apply Nat.le_trans _ (show 2^253*(2^134*(p.late-1))*p.N ≤ p.den by
      unfold Parameters.den
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ enough))
    exact Nat.le_of_eq (by ac_rfl)
  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ coeff
  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ fold
  · rw [← Nat.mul_assoc 177,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ all)
    exact Nat.le_of_eq (by unfold Parameters.den; ac_rfl)
  · rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ another)
    exact Nat.le_of_eq (by unfold Parameters.den; ac_rfl)

theorem scale_rate {hits n d : Nat} (pos : 0 < p.den)
    (cost : 2^134 * rate p ≤ p.den)
    (bound : 2^256*p.den*hits ≤ (p.den*d + 2^256*(Q*rate p))*n) :
    2^256*hits ≤ (d + Q*2^122)*n := by
  have small : 2^256*(Q*rate p) ≤ p.den*(Q*2^122) := by
    have a := Nat.mul_le_mul_left (Q*2^122) cost
    rw [Nat.mul_comm p.den]
    apply Nat.le_trans _ a
    rw [show 2^256 = 2^122 * 2^134 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm p.den,← Nat.mul_assoc]
  apply Nat.le_trans bound
  rw [← Nat.mul_assoc p.den,Nat.mul_add p.den]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left small _)

theorem late_size {hash : NativeFri.Suite} {v : View}
    (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    (params m P).late ≤ 2^15 := by
  have called := GoldReplay.routedGeneral parsed read
  cases m with
  | plain =>
    have check := (GoldProtocol.plain called).1
    obtain ⟨_,_,_,_,_,derive⟩ := GoldLate.sources check
    have size := (NativeFri.parse_size (NativeFri.sources derive).2.1).2.1
    rw [GoldLate.header_size check] at size
    change GoldTrial.rows P 0 ≤ 2^15
    change 4*GoldTrial.rows P 0 ≤ 2^17 at size
    omega
  | padded =>
    obtain ⟨_,_,small,_⟩ := GoldRotatedLate.sources (GoldReplay.padded called)
    change GoldTrial.rows P (GoldRequest.spares P) ≤ 2^15
    rw [GoldRotation.row_count]
    unfold GoldRotation.used
    omega

def error (Q G : Nat) := Q*G + 3*(Q*(Q-1)/2) + Q*2^122

theorem sound (parsed : TextRecord.decodePlan source = some P)
    (budget : NativeIdeal.Budget (compile fuel m P source obs) Q)
    (spent : ∀ ω ∈ world (compile fuel m P source obs) fuel,
      GoldRawWindows.charge ((compile fuel m P source obs).run (hashes ω)).1 ≤ G) :
    let tapes := world (compile fuel m P source obs) fuel
    2^256 * Distance.count tapes (FalseAccept parsed m fuel obs) ≤ error Q G * tapes.length := by
  intro tapes
  by_cases existsBad : ∃ ω ∈ tapes, FalseAccept parsed m fuel obs ω
  · obtain ⟨ω,_,b,_,pass,_⟩ := existsBad
    obtain ⟨v,read⟩ := decoded pass
    obtain ⟨_,_,_,fit,enough⟩ := facts parsed read.general
    have pos : 0 < (params m P).den :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos enough (by exact (by decide : 0 < GoldRate.N)))
    exact scale_rate pos (step (late_size parsed read.general) (Nat.pow_le_pow_right (by decide) fit)
      rfl (by cases m <;> simp)) (GoldRawSound.sound parsed budget spent)
  rw [Distance.count_zero (fun ω mem h => existsBad ⟨ω,mem,h⟩),Nat.mul_zero]
  exact Nat.zero_le _

-- For an observer with no caller-supplied budgets, take the maximum
-- input width across the finite manifest. Direct totals can be tighter.
noncomputable def maxWindows (prog : Observer) :=
  (((NativeManifest.plan prog).support.map fun k =>
    (GoldPublication.windows k.2).length).max?).getD 0

theorem windows (prog : Observer) (budget : NativeIdeal.Budget prog Q) (ω : Tape) :
    GoldRawWindows.charge (prog.run (hashes ω)).1 ≤ Q * maxWindows prog := by
  let plan := NativeManifest.plan prog
  have per (e) (mem : e ∈ (prog.run (hashes ω)).1) :
      (GoldPublication.windows e.query.input).length ≤ maxWindows prog := by
    have hit := List.mem_map_of_mem
      (f:=fun k : GoldRaw.Key => (GoldPublication.windows k.2).length)
      (((plan.covered.2 _ (xof ω)).2 e mem).1)
    unfold maxWindows
    cases h : (plan.support.map fun k => (GoldPublication.windows k.2).length).max? with
    | none => rw [List.max?_eq_none_iff.mp h] at hit; contradiction
    | some k => exact (List.max?_eq_some_iff.mp h).2 _ hit
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (budget _ (xof ω)))
  generalize (prog.run (hashes ω)).1 = es at per ⊢
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp per
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [GoldRawWindows.charge,List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ (ih rest)
    cases e.query.engine with
    | blake => exact first
    | shake => exact Nat.zero_le _

theorem every_observer (parsed : TextRecord.decodePlan source = some P)
    (m : Mode) (fuel : Nat) (obs : Observer) :
    let prog := compile fuel m P source obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog fuel
    0 < tapes.length ∧
    2^256 * Distance.count tapes (FalseAccept parsed m fuel obs) ≤
      error q (q*maxWindows prog) * tapes.length :=
  ⟨live ..,sound parsed (NativeIdeal.automatic _) (fun ω _ => windows _ (NativeIdeal.automatic _) ω)⟩

theorem unsatisfiable (parsed : TextRecord.decodePlan source = some P)
    (impossible : ¬ ∃ inputs, Record.check P inputs = true)
    (budget : NativeIdeal.Budget (compile fuel m P source obs) Q)
    (spent : ∀ ω ∈ world (compile fuel m P source obs) fuel,
      GoldRawWindows.charge ((compile fuel m P source obs).run (hashes ω)).1 ≤ G) :
    let tapes := world (compile fuel m P source obs) fuel
    2^256 * Distance.count tapes (fun ω => ∃ b ∈ obs.value (hashes ω),
      GoldVerifier.verify (hashes ω) fuel m source b = true) ≤ error Q G * tapes.length := by
  apply Nat.le_trans _ (sound parsed budget spent)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨b,sent,pass⟩
  exact ⟨b,sent,pass,fun ok => impossible (GoldFinalLog.assignment ok)⟩

#print axioms step
#print axioms scale_rate
#print axioms late_size
#print axioms sound
#print axioms windows
#print axioms every_observer
#print axioms unsatisfiable
end No.GoldRawRate
