import ReserveTrial
import GoldRetry

/- Every attempt using one early pin refers to the same three stored
   scalar coins. Each late commitment has its own auxiliary oracles.
   The scale and these oracles belong to the outside-point request. -/
namespace No.ReserveRetry
open GoldSample LinkedTrial LinkedRetry ReserveTrial PrimeField
open NativeProjection (Selection)
open PaddingMask (Schedule)
open GoldTrial (rows cap)

def params (mode : Mode) (P : Record.Plan) (h N : Nat) : Parameters :=
  ⟨cap P,rows P h,2^EarlyGeometry.depth (mode.width (bytes P 1)),N,9⟩

variable {Ω F : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : Mode} {P : Record.Plan} {h N m : Nat} {first : First F}
  {sel : Selection} {s : Schedule (FieldOf sel)} {b u : FieldOf sel}
  {a : WireOpening.Reply (FieldOf sel)} {log : History (params mode P h N)}

-- Conditioning a fresh canonical element on the four outside tests
-- supplies the retry law. No filter on the final verdict is allowed.
theorem outside (L : Late (experiment (Ω:=Unit) e mode P h first N m) (rows P h) sel)
    {tapes : List Ω} {read : Ω → FieldOf sel}
    (shift : FieldOf sel) (law : FreshDraw.Fresh tapes read sel.field.q) :
    (Query.outside (p:=params mode P h N) L).law
      (FieldDraw.keep tapes (fun ω =>
        TwoCoset.eligible (rows P h) shift L.aux.scale (read ω))) read := by
  have large : 2^253 < sel.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
  have fresh := TwoCoset.point (n:=rows P h) shift L.aux.scale law
    (by have := L.dom.size; omega) (by omega)
  have le : outsideSize (rows P h) 9 ≤ sel.field.q-1-9*rows P h := by unfold outsideSize; omega
  exact fun x => Nat.le_trans (Nat.mul_le_mul_right _ le) (fresh x)

def Early (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan) (h N : Nat)
    (log : History (params mode P h N)) (first : First F)
    (sel : Selection) (s : Schedule (FieldOf sel)) (b u : FieldOf sel)
    (a : WireOpening.Reply (FieldOf sel)) (m : Nat) :=
  GoldRetry.EarlyFor e mode (bytes P 1) log first (statementFor P sel s b u a) m

theorem sampled (safe : Safe log) (game : Early e mode P h N log first sel s b u a m) :
    ScalarSound.Sampled e mode P first sel s b u a :=
  GoldRetry.checked (n:=bytes P 1) rfl safe game

def Accepted (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan) (h N : Nat)
    (log : History (params mode P h N)) (first : First F) :=
  ∃ (m : Nat) (sel : Selection),
    let E := experiment (Ω:=Unit) e mode P h first N m
    ∃ (L : Late E (rows P h) sel) (u : FieldOf sel) (msg : E.Reply sel),
      LinkedRetry.Allowed log E sel ∧ Seen log (.outside L) u ∧ Eligible L u ∧
      agrees P sel L.sched u msg ∧
      LinkedRetry.Checked log .late L.pairs L.mask (Columns L u msg) ∧
      Early e mode P h N log first sel L.sched L.aux.root u msg.answer m

theorem source (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (safe : Safe log) (game : Accepted e mode P h N log first) :
    GoldSound.Source e P 1 header (prior e mode P 1 first) := by
  obtain ⟨m,sel,L,u,msg,chosen,point,eligible,eq,late,early⟩ := game
  apply Classical.byContradiction
  intro bad
  exact safe.excludes_allowed (msg:=msg) (scarce ok header limit room bad) chosen point eligible late
    ⟨sampled safe early,eq⟩

def Agrees (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan) (h N : Nat)
    (log : History (params mode P h N)) (header : Encoding.Bytes) (first : First F) :=
  ∃ bs x, GoldTrace.Reads e bs (prior e mode P 1 first) ∧
    GoldOpening.read (Compare.compile P) (CompareWidths.profile P) 1 header bs = some x ∧
    Record.check P (x.record.inputs.take (P.slots.count none)) = true ∧
    x.record.inputs.drop (P.slots.count none) =
      Compare.witness (Record.values (x.record.words.take P.slots.length)) P.gates ∧
    ∀ (sel : Selection) (s : Schedule (FieldOf sel)), s.Valid → ∀ b ∈ s.reserve,
      ∀ (u : FieldOf sel) a m, u^s.n ≠ 1 → Early e mode P h N log first sel s b u a m →
        let cast := (encoding sel.field).cast
        a = MaskedWire.respond s x.record cast
          (ScalarReserve.seed s b (ScalarOpening.key x cast)) u

theorem coherent (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (safe : Safe log) (game : Accepted e mode P h N log first) :
    Agrees e mode P h N log header first := by
  obtain ⟨bs,x,bits,hit,valid,witness⟩ := source ok header limit room safe game
  refine ⟨bs,x,bits,hit,valid,witness,?_⟩
  intro r s schedule b root u a m away early
  exact ScalarSound.reply limit room hit bits schedule root away (sampled safe early)

variable {z : List Stage} {tapes : List Ω} {result : Ω → History (params mode P h N)}

theorem sound (e : Air.Encoding F Goldilocks.p)
    (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (positive : 0 < N) (enough : 0 < outsideSize (rows P h) 9) (search : Search z tapes result) :
    (params mode P h N).den * Distance.count tapes (fun ω =>
      ∃ first, Accepted e mode P h N (result ω) first ∧
        ¬ Agrees e mode P h N (result ω) header first) ≤
      total (params mode P h N) z * tapes.length := by
  apply Nat.le_trans _ (unsafe_bound positive enough search)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨_,game,bad⟩ safe
  exact bad (coherent ok header limit room safe game)

theorem false_accept (e : Air.Encoding F Goldilocks.p)
    (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (positive : 0 < N) (enough : 0 < outsideSize (rows P h) 9) (search : Search z tapes result) :
    (params mode P h N).den * Distance.count tapes (fun ω =>
      ∃ first, Accepted e mode P h N (result ω) first ∧
        ¬ GoldSound.Source e P 1 header (prior e mode P 1 first)) ≤
      total (params mode P h N) z * tapes.length := by
  apply Nat.le_trans _ (unsafe_bound positive enough search)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨_,game,bad⟩ safe
  exact bad (source ok header limit room safe game)

#print axioms false_accept
#print axioms outside
#print axioms sampled
#print axioms source
#print axioms coherent
#print axioms sound
end No.ReserveRetry
