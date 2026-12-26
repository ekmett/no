import ScalarSound
import GoldRate
import TwoCoset

/- One scalar coin per wire in the early body. The late reserve can
   contain many rows. All three auxiliary polynomials and the scale
   are fixed with the arithmetic trace before choosing u. -/
namespace No.ReserveTrial
open LinkedTrial GoldSample PrimeField
open NativeProjection (Selection)
open PaddingMask (Schedule Column)
open GoldTrial (cap rows earlyCost)

structure Aux (sel : Selection) where
  root : FieldOf sel
  scale : FieldOf sel
  table : Column → Batch.Col (FieldOf sel)

structure Reply (sel : Selection) where
  claim : Claim sel
  values : Column → FieldOf sel
  answer : WireOpening.Reply (FieldOf sel)

def statementFor (P : Record.Plan) (sel : Selection) (s : Schedule (FieldOf sel))
    (b u : FieldOf sel) (a : WireOpening.Reply (FieldOf sel)) :=
  EarlyRows.statement (bytes P 1) sel.field (ScalarSound.weights P sel s b u)
    (fun j => a.get (MaskedAD.slot j))

def agrees (P : Record.Plan) (sel : Selection) (s : Schedule (FieldOf sel))
    (u : FieldOf sel) (msg : Reply sel) :=
  ScaledMix.reduced s u msg.claim msg.values =
    Rows.claims (encoding sel.field).cast (MaskedSound.layout P) s.n s.active u msg.answer

variable {Ω F : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : Mode} {P : Record.Plan} {h N m A : Nat} {first : First F}
  {tapes : List Ω} {out : Ω → Bool}

def experiment (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan)
    (h : Nat) (first : First F) (N m : Nat) : Experiment Ω where
  rows := MaskedSound.layout P
  h := h
  exclusions := 9
  width := 25
  Aux := Aux
  Reply := Reply
  ready _ s v := v.scale ≠ 0 ∧ ∃ rest, s.reserve = v.root :: rest
  away _ v u x := x ≠ u ∧ x ≠ u/v.scale
  columns _ n s v t u msg :=
    ScaledMix.columns n s.reserve.length u v.scale t v.table msg.claim msg.values
  length _ _ _ _ _ _ _ := ScaledMix.width ..
  evidence sel s v u msg :=
    ScalarSound.Sampled e mode P first sel s v.root u msg.answer ∧ agrees P sel s u msg
  early sel s v u msg tapes out :=
    agrees P sel s u msg ∧ ProtocolGame e mode (bytes P 1) first
      (statementFor P sel s v.root u msg.answer) N m tapes out

theorem earlyRate (positive : 0 < N) (room : mode.width (bytes P 1) < 2^30) :
    EarlyRate (Ω:=Ω) (experiment e mode P h first N m)
      (N*2^134) (earlyCost mode P 1 N m) := by
  rintro sel s v u msg tapes out ⟨eq,game⟩ ordinary
  exact Nat.le_of_not_gt fun many => ordinary ⟨checked_of_game positive room game many,eq⟩

theorem scarce (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (bad : ¬ GoldSound.Source e P 1 header (prior e mode P 1 first)) :
    Scarce (Ω:=Ω) (experiment e mode P h first N m) (cap P) := by
  intro qs distinct frequent
  apply Nat.le_of_not_gt
  intro large
  apply bad
  apply ScalarSound.accepted ok header limit room distinct _ large
  intro q hq
  obtain ⟨sel,n,L,us,rfl,sep,many,all⟩ := frequent q hq
  obtain ⟨nz,rest,root⟩ := L.ready
  refine ⟨sel,rfl,L.sched,L.aux.root,rest,L.pairs,us,L.aux.scale,L.mask,L.table,L.aux.table,
    L.valid,root,L.order,?_,?_,nz,sep,?_,?_,?_⟩
  · rw [L.size]; exact L.arity
  · rw [L.size]; exact L.dom
  · rw [L.size]; exact many
  · rw [L.size]; exact fun u hu => (all u hu).1.2
  · intro u hu
    obtain ⟨msg,early,late⟩ := (all u hu).2
    refine ⟨msg.claim,msg.values,msg.answer,?_,early⟩
    rw [L.size]
    exact late

theorem sound (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (positive : 0 < N) (enough : 0 < outsideSize (rows P h) 9)
    (bad : ¬ GoldSound.Source e P 1 header (prior e mode P 1 first))
    (game : Run (experiment e mode P h first N m) (rows P h) out 0 A tapes) :
    2^253*(outsideSize (rows P h) 9*(N*2^134)) *
      Distance.count tapes (fun ω => out ω = true) ≤
    cost A (cap P) (rows P h) (N*2^134) (earlyCost mode P 1 N m) 25 9 * tapes.length :=
  LinkedTrial.sound (scarce ok header limit room bad) (earlyRate positive room)
    (Nat.mul_pos positive (Nat.two_pow_pos _)) enough game

theorem cubic (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (small : rows P h ≤ 2^15) (count : m ≤ 188) (projection : cap P = 0)
    (bad : ¬ GoldSound.Source e P 1 header (prior e mode P 1 first))
    (game : Run (experiment e mode P h first GoldRate.N m) (rows P h) out 0 A tapes) :
    let hits := Distance.count tapes (fun ω => out ω = true)
    2^155 * hits ≤ (2^21+1)*tapes.length ∧
      (EarlyGeometry.depth (mode.width (bytes P 1)) ≤ 18 →
        2^167 * hits ≤ (2^33+1)*tapes.length) := by
  have le := sound ok header limit room (by decide : 0 < GoldRate.N)
    (by unfold outsideSize; omega) bad game
  rw [projection] at le
  have bound := (EarlyGeometry.fits _).mpr room
  have both := GoldRate.rates (cols:=25) (ex:=9) (by decide) (by decide) small
    (Nat.pow_le_pow_right (by decide) bound) count le
  exact ⟨both.1,fun tiny => both.2 (Nat.pow_le_pow_right (by decide) tiny)⟩

-- A canonical uniform element conditioned on passing the geometry
-- checks meets the trial law and avoids both evaluation cosets.
theorem outside {sel : Selection}
    (L : Late (experiment (Ω:=Ω) e mode P h first N m) (rows P h) sel)
    {read : Ω → FieldOf sel} (shift : FieldOf sel)
    (common : ∀ x ∈ Combined.domain L.pairs, x^(4*rows P h) = shift^(4*rows P h))
    (other : L.aux.scale^(4*rows P h) ≠ 1)
    (apart : L.aux.scale^(4*rows P h) * shift^(4*rows P h) ≠ 1)
    (law : FreshDraw.Fresh tapes read sel.field.q) :
    let kept := FieldDraw.keep tapes (fun ω =>
      TwoCoset.eligible (rows P h) shift L.aux.scale (read ω))
    FreshDraw.Fresh kept read (sel.field.q-1-9*rows P h) ∧
      ∀ ω ∈ kept, Eligible L (read ω) := by
  have large : 2^253 < sel.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
  refine ⟨TwoCoset.point _ _ law (by have := L.dom.size; omega) (by omega),?_⟩
  intro ω mem
  have hit : TwoCoset.eligible (rows P h) shift L.aux.scale (read ω) := by
    simpa [FieldDraw.keep] using (List.mem_filter.mp mem).2
  have geo := TwoCoset.separate L.dom common L.ready.1 other apart hit
  exact ⟨hit.1.1,geo.away,geo.outside⟩

#print axioms outside
#print axioms cubic
#print axioms earlyRate
#print axioms scarce
#print axioms sound
end No.ReserveTrial
