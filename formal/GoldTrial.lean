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
  exclusions := 5
  width := 16
  Aux _ := Unit
  Reply := Message
  ready _ _ _ := True
  away _ _ u x := x ≠ u
  columns _ n _ _ t u msg := MaskedMix.columns n u t msg.1
  length _ _ _ _ _ _ _ := rfl
  evidence sel s _ u msg :=
    Evidence e mode (Compare.compile P) (CompareWidths.profile P) h first sel s u msg.1
  early sel s _ u msg tapes out :=
    msg.1 = Rows.claims (encoding sel.field).cast (MaskedSound.layout P) s.n s.active u msg.2 ∧
    Game e mode (Compare.compile P) (CompareWidths.profile P) h first sel s u msg.2 N m tapes out

def earlyCost (mode : Mode) (P : Record.Plan) (h N m : Nat) :=
  EarlyRun.cost N (2^EarlyGeometry.depth (mode.width (bytes P h))) m

theorem earlyRate (positive : 0 < N) (room : mode.width (bytes P h) < 2^30) :
    EarlyRate (Ω:=Ω) (experiment e mode P h first N m)
      (N*2^134) (earlyCost mode P h N m) := by
  rintro sel sched _ u msg s out ⟨eq,game⟩ ordinary
  exact Nat.le_of_not_gt fun many =>
    ordinary ⟨msg.2,heavy_of_game positive room game many,eq⟩

def cap (P : Record.Plan) :=
  RetainedBound.cap (Compare.compile P) (CompareWidths.profile P)

theorem trials {q : Nat} (freq : Frequent (Ω:=Ω) (experiment e mode P h first N m) q) :
    ∃ sel : NativeProjection.Selection, sel.field.q = q ∧ Trials e mode P h first sel := by
  obtain ⟨sel,n,L,us,rfl,sep,many,all⟩ := freq
  refine ⟨sel,rfl,L.sched,L.pairs,us,L.mask,L.table,L.valid,L.reserve,L.order,?_,?_,
    sep,?_,?_,?_⟩
  · rw [L.size]; exact L.arity
  · rw [L.size]; exact L.dom
  · rw [L.size]; exact many
  · rw [L.size]; exact fun u hu => (all u hu).1.2
  · rw [L.size]
    intro u hu
    obtain ⟨msg,early,late⟩ := (all u hu).2
    exact ⟨msg.1,early,late⟩

theorem scarce (ok : RetainedRecord.Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (room : mode.width (bytes P h) < 2^30)
    (bad : ¬ GoldSound.Source e P h header (prior e mode P h first)) :
    Scarce (Ω:=Ω) (experiment e mode P h first N m) (cap P) := by
  intro qs distinct frequent
  apply Nat.le_of_not_gt
  intro large
  apply bad
  apply accepted ok header limit room distinct _ large
  intro q hq
  exact trials (frequent q hq)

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
