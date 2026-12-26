import GoldRun
import LinkedTrial

/- The fixed bit columns determine the same bytes across the entire
   candidate tree. The three replies and both sets of later witnesses
   may vary with the selected prime and the outside challenge. -/
namespace No.GoldTrial
open GoldSample LinkedTrial PrimeField
variable {Ω F : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : Mode} {P : Record.Plan} {h N m A : Nat} {first : First F}
  {tapes : List Ω} {out : Ω → Bool}

def rows (P : Record.Plan) (h : Nat) :=
  Merkle.Batch.padded (Residual.active (MaskedSound.layout P).residuals).length h

def experiment (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan)
    (h : Nat) (first : First F) (N m : Nat) : Experiment Ω where
  rows := MaskedSound.layout P
  h := h
  evidence := Evidence e mode (Compare.compile P) (CompareWidths.profile P) h first
  early sel s u msg tapes out :=
    msg.1 = Rows.claims (encoding sel.field).cast (MaskedSound.layout P) s.n s.active u msg.2 ∧
    Game e mode (Compare.compile P) (CompareWidths.profile P) h first sel s u msg.2 N m tapes out

def earlyCost (mode : Mode) (P : Record.Plan) (h N m : Nat) :=
  EarlyRun.cost N (2^EarlyGeometry.depth (mode.width (bytes P h))) m

theorem earlyRate (positive : 0 < N) (room : mode.width (bytes P h) < 2^30) :
    EarlyRate (Ω:=Ω) (experiment e mode P h first N m)
      (N*2^134) (earlyCost mode P h N m) := by
  rintro sel sched u msg s out ⟨eq,game⟩ ordinary
  exact Nat.le_of_not_gt fun many =>
    ordinary ⟨msg.2,heavy_of_game positive room game many,eq⟩

def cap (P : Record.Plan) :=
  RetainedBound.cap (Compare.compile P) (CompareWidths.profile P)

theorem scarce (ok : RetainedRecord.Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (room : mode.width (bytes P h) < 2^30)
    (bad : ¬ GoldSound.Source e P h header (prior e mode P h first)) :
    Scarce (Ω:=Ω) (experiment e mode P h first N m) (cap P) := by
  intro qs distinct frequent
  exact Nat.le_of_not_gt fun many => bad (accepted ok header limit room distinct frequent many)

-- Authentication of the fixed tables and conditional draw laws are
-- hypotheses of Run. Exhaustion is rejection. No Fiat-Shamir reduction,
-- hiding claim or budget for retries of the whole experiment is implied.
theorem sound (ok : RetainedRecord.Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (room : mode.width (bytes P h) < 2^30) (positive : 0 < N)
    (enough : 0 < outsideSize (rows P h))
    (bad : ¬ GoldSound.Source e P h header (prior e mode P h first))
    (game : Run (experiment e mode P h first N m) (rows P h) out 0 A tapes) :
    2^253*(outsideSize (rows P h)*(N*2^134)) *
      Distance.count tapes (fun ω => out ω = true) ≤
    LinkedTrial.cost A (cap P) (rows P h) (N*2^134) (earlyCost mode P h N m) * tapes.length :=
  LinkedTrial.sound (scarce ok header limit room bad) (earlyRate positive room)
    (Nat.mul_pos positive (Nat.two_pow_pos _)) enough game

#print axioms earlyRate
#print axioms scarce
#print axioms sound
end No.GoldTrial
