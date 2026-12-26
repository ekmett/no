import GoldTrial
import LinkedRetry

/- Linked acceptance after adaptive retries. A semantic pin is the
   fixed eight-column early oracle. The cache may include arbitrarily
   many such pins. All replies certified for one pin must agree with a
   single decoded record, even across different primes and schedules. -/
namespace No.GoldRetry
open GoldSample GoldTrial LinkedTrial LinkedRetry PrimeField
open NativeProjection (Selection)
open PaddingMask (Schedule Column)

def params (mode : Mode) (P : Record.Plan) (h N : Nat) : Parameters :=
  ⟨cap P,rows P h,2^EarlyGeometry.depth (mode.width (bytes P h)),N,5⟩

variable {Ω F : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : Mode} {P : Record.Plan} {h N : Nat} {first : First F}
  {sel : Selection} {s : Schedule (FieldOf sel)} {u : FieldOf sel}
  {a : WireOpening.Reply (FieldOf sel)} {log : History (params mode P h N)}

def EarlyFor (e : Air.Encoding F Goldilocks.p) (mode : Mode) (n : Nat)
    {p : Parameters} (log : History p) (first : First F) (st : EarlyRows.Statement Column)
    (m : Nat) :=
  let w := mode.width n
  ∃ late acc M, ∃ (is : List (EarlyRows.Column Column)) (js : List (EarlyRows.Rule Column)),
    (∀ i, i ∈ is) ∧ (∀ j, j ∈ js) ∧ EarlyRun.weightsCount mode.localOnly is js = m ∧
    LinkedRetry.Checked log .early (EarlyGeometry.pairs e w) (mode.start M)
      (EarlyAgreement.columnsFor (2^EarlyGeometry.depth w) (EarlyGeometry.g e w)
        (mode.residual e n st) (columns first late acc) mode.localOnly is js)

set_option exponentiation.threshold 520 in
theorem checked {p : Parameters} {log : History p} {n m : Nat} {st : EarlyRows.Statement Column}
    (size : p.early = 2^EarlyGeometry.depth (mode.width n)) (safe : Safe log)
    (game : EarlyFor e mode n log first st m) :
    GoldSample.Checked e mode n first st := by
  obtain ⟨late,acc,M,is,js,allI,allJ,_,play⟩ := game
  change p.rows .early = _ at size
  obtain ⟨ws,f,ok,cols,rate,reg,clean,checked,many⟩ := safe.heavy (i:=.early)
    (by rw [size]; exact EarlyGeometry.arity ..) (by rw [size]; exact Nat.two_pow_pos _) play
  rw [size] at rate reg
  exact ⟨late,acc,mode.start M,is,js,ws,f,ok,allI,allJ,cols,rate,reg,clean,checked,many⟩

def Early (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan) (h N : Nat)
    (log : History (params mode P h N)) (first : First F)
    (sel : Selection) (s : Schedule (FieldOf sel)) (u : FieldOf sel)
    (a : WireOpening.Reply (FieldOf sel)) (m : Nat) :=
  EarlyFor e mode (bytes P h) log first (statement (Compare.compile P) (CompareWidths.profile P)
    h sel s u a) m

theorem sampled {m : Nat} (safe : Safe log)
    (game : Early e mode P h N log first sel s u a m) :
    Sampled e mode (Compare.compile P) (CompareWidths.profile P) h first sel s u a :=
  checked (n:=bytes P h) rfl safe game

-- The same public reply determines both the early residuals and the
-- late claims. The masks, extension table and schedule precede u.
def AcceptedWith (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan) (h N : Nat)
    (log : History (params mode P h N)) (first : First F)
    (choose : Experiment Unit → Selection → Prop) :=
  ∃ (m : Nat) (sel : Selection),
    let E := experiment (Ω:=Unit) e mode P h first N m
    ∃ (L : Late E (rows P h) sel) (u : FieldOf sel) (msg : E.Reply sel),
      choose E sel ∧ Seen log (.outside L) u ∧ Eligible L u ∧
      msg.1 = Rows.claims (encoding sel.field).cast (MaskedSound.layout P) L.sched.n
        L.sched.active u msg.2 ∧
      LinkedRetry.Checked log .late L.pairs L.mask (Columns L u msg) ∧
      Early e mode P h N log first sel L.sched u msg.2 m

def Accepted (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan) (h N : Nat)
    (log : History (params mode P h N)) (first : First F) :=
  AcceptedWith e mode P h N log first (LinkedRetry.Allowed log)

theorem source (ok : RetainedRecord.Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (room : mode.width (bytes P h) < 2^30) (safe : Safe log)
    (game : Accepted e mode P h N log first) :
    GoldSound.Source e P h header (prior e mode P h first) := by
  obtain ⟨m,sel,L,u,msg,chosen,point,eligible,eq,late,early⟩ := game
  apply Classical.byContradiction
  intro bad
  exact safe.excludes_allowed (msg:=msg) (scarce ok header limit room bad) chosen point eligible late
    ⟨msg.2,sampled safe early,eq⟩

-- One witness answers every passing early check for this pin, even
-- when the late half of that other attempt was never completed.
def Agrees (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Record.Plan) (h N : Nat)
    (log : History (params mode P h N)) (header : Encoding.Bytes) (first : First F) :=
  ∃ b x, GoldTrace.Reads e b (prior e mode P h first) ∧
    GoldOpening.read (Compare.compile P) (CompareWidths.profile P) h header b = some x ∧
    Record.check P (x.record.inputs.take (P.slots.count none)) = true ∧
    x.record.inputs.drop (P.slots.count none) =
      Compare.witness (Record.values (x.record.words.take P.slots.length)) P.gates ∧
    ∀ (sel : Selection) (s : Schedule (FieldOf sel)), s.Valid →
      ∀ (count : s.reserve.length = h) (u : FieldOf sel) a m,
        u^s.n ≠ 1 → Early e mode P h N log first sel s u a m →
        a = MaskedWire.respond s x.record (encoding sel.field).cast
          (PublicMatrix.coins x s (encoding sel.field).cast count) u

theorem coherent (ok : RetainedRecord.Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (room : mode.width (bytes P h) < 2^30) (safe : Safe log)
    (game : Accepted e mode P h N log first) :
    Agrees e mode P h N log header first := by
  obtain ⟨b,x,bits,hit,valid,witness⟩ := source ok header limit room safe game
  refine ⟨b,x,bits,hit,valid,witness,?_⟩
  intro r s schedule count u a m away early
  exact (GoldSound.answers_iff (sel:=r) hit bits (by unfold bytes at limit; omega)
    schedule count away).mp (answers limit room count (sampled safe early))

variable {z : List Stage} {tapes : List Ω} {result : Ω → History (params mode P h N)}

-- Count any inconsistent pin on a tape, regardless of how often its
-- answers are reused. The histories include discarded attempts and need
-- conditional laws at first issue. Authentication and a mapping from
-- transcript bytes to the semantic requests are separate obligations.
theorem sound (e : Air.Encoding F Goldilocks.p)
    (ok : RetainedRecord.Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (room : mode.width (bytes P h) < 2^30) (positive : 0 < N)
    (enough : 0 < outsideSize (rows P h)) (search : Search z tapes result) :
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
    (ok : RetainedRecord.Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (room : mode.width (bytes P h) < 2^30) (positive : 0 < N)
    (enough : 0 < outsideSize (rows P h)) (search : Search z tapes result) :
    (params mode P h N).den * Distance.count tapes (fun ω =>
      ∃ first, Accepted e mode P h N (result ω) first ∧
        ¬ GoldSound.Source e P h header (prior e mode P h first)) ≤
      total (params mode P h N) z * tapes.length := by
  apply Nat.le_trans _ (sound e ok header limit room positive enough search)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨first,game,bad⟩
  refine ⟨first,game,?_⟩
  rintro ⟨b,x,bits,hit,valid,witness,_⟩
  exact bad ⟨b,x,bits,hit,valid,witness⟩

#print axioms false_accept
#print axioms checked
#print axioms sampled
#print axioms source
#print axioms coherent
#print axioms sound
end No.GoldRetry
