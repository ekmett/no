import EarlyMasked
import GoldSound

/- Fix the eight prior oracles on the public early domain.
   Every later characteristic and request uses that same input. The
   running sums and carry columns may depend on the late request. -/
namespace No.GoldSample
open GoldOpening (size)
open PaddingMask (Column Schedule)
open PrimeField Record RetainedRecord
open WireOpening (Reply)

variable {F : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}

abbrev First (F : Type) := Fin 8 → F → F

def columns (first : First F) (late : Column → F → F)
    (acc : Column → Fin 8 → F → F) : EarlyRows.Column Column → F → F
  | .bit i => first i
  | .late a => late a
  | .acc a j => acc a j

-- Masked padding changes both the public geometry and the equations.
-- The mode is fixed with the input oracles before any field selection.
inductive Mode where
  | plain
  | masked (r : Nat)

def Mode.width (mode : Mode) (n : Nat) := match mode with
  | .plain => n
  | .masked r => EarlyMasked.width n r

def Mode.localOnly : Mode → EarlyRows.Rule Column → Bool
  | .plain => fun _ => false
  | .masked _ => EarlyMasked.localOnly

def Mode.residual (mode : Mode) (e : Air.Encoding F Goldilocks.p)
    (n : Nat) (st : EarlyRows.Statement Column) :=
  let k := EarlyGeometry.depth (mode.width n)
  let inv := EarlyGeometry.h e (mode.width n)
  match mode with
  | .plain => EarlyRows.residual e st k inv
  | .masked _ => EarlyMasked.residual e st k inv

def statement (P : Plan) (c : Profile P) (h : Nat)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (u : Residue sel.field) (a : Reply (Residue sel.field)) :=
  EarlyRows.statement (size P c h) sel.field (GoldSound.weights P c h sel s u)
    (fun j => a.get (MaskedAD.slot j))

def Checked (e : Air.Encoding F Goldilocks.p) (mode : Mode) (n : Nat)
    (first : First F) (st : EarlyRows.Statement Column) :=
  let w := mode.width n
  ∃ late acc, EarlyAgreement.HeavyFor (2^EarlyGeometry.depth w) (EarlyGeometry.pairs e w)
    (EarlyGeometry.g e w) (mode.residual e n st)
    (columns first late acc) mode.localOnly

theorem extract {mode : Mode} {n : Nat} {first : First F}
    (sel : NativeProjection.Selection) (cs : Column → List (Residue sel.field))
    (ys : Column → Residue sel.field)
    (limit : n ≤ 2^20) (room : mode.width n < 2^30) (len : ∀ j, (cs j).length = n)
    (proof : Checked e mode n first (EarlyRows.statement n sel.field cs ys)) :
    ∃ b : Encoding.Bytes, b.length = n ∧
      GoldTrace.Reads e b (EarlyRows.prior e (mode.width n) first) ∧
      ∀ j, WireOpening.linear (encoding sel.field).cast (cs j) b = ys j := by
  have short : sel.field.q < 2^254 := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  obtain ⟨late,acc,heavy⟩ := proof
  cases mode with
  | plain =>
    exact EarlyRows.extract e n sel.field cs ys limit short len first
      (columns first late acc) (fun _ _ _ => rfl) heavy
  | masked r =>
    exact EarlyMasked.extract e n r sel.field cs ys limit room short len first
      (columns first late acc) (fun _ _ _ => rfl) heavy

def Sampled (e : Air.Encoding F Goldilocks.p) (mode : Mode)
    (P : Plan) (c : Profile P) (h : Nat) (first : First F)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (u : Residue sel.field) (a : Reply (Residue sel.field)) :=
  Checked e mode (size P c h) first (statement P c h sel s u a)

variable {P : Plan} {c : Profile P} {h : Nat} {first : First F} {mode : Mode}
  {sel : NativeProjection.Selection} {s : Schedule (Residue sel.field)}
  {u : Residue sel.field} {a : Reply (Residue sel.field)}

theorem answers (limit : size P c h ≤ 2^20) (room : mode.width (size P c h) < 2^30)
    (count : s.reserve.length = h)
    (proof : Sampled e mode P c h first sel s u a) :
    GoldSound.Answers e P c h (EarlyRows.prior e (mode.width (size P c h)) first) sel s u a := by
  let n := size P c h
  let cs := GoldSound.weights P c h sel s u
  let ys := fun j => a.get (MaskedAD.slot j)
  have len (j) : (cs j).length = n :=
    (GoldOpening.shape P c count (encoding sel.field).cast u j).1
  have short : sel.field.q < 2^254 := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  apply (EarlyTrace.batch_iff e n _ cs ys short (by unfold n; omega) len).mpr
  exact extract sel cs ys limit room len proof

abbrev bytes (P : Plan) (h : Nat) :=
  size (Compare.compile P) (CompareWidths.profile P) h

noncomputable def prior (e : Air.Encoding F Goldilocks.p) (mode : Mode)
    (P : Plan) (h : Nat) (first : First F) :=
  EarlyRows.prior e (mode.width (bytes P h)) first

def Evidence (e : Air.Encoding F Goldilocks.p) (mode : Mode)
    (P : Plan) (c : Profile P) (h : Nat) (first : First F)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (u : Residue sel.field) (claim : Extraction.Slot → Residue sel.field) :=
  ∃ a, Sampled e mode P c h first sel s u a ∧
    claim = Rows.claims (encoding sel.field).cast (.retained P c) s.n s.active u a

def Trials (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Plan)
    (h : Nat) (first : First F) (sel : NativeProjection.Selection) :=
  MaskedSound.Trials (MaskedSound.layout P) h sel
    (Evidence e mode (Compare.compile P) (CompareWidths.profile P) h first sel)

theorem runs (limit : bytes P h ≤ 2^20) (room : mode.width (bytes P h) < 2^30)
    (trials : Trials e mode P h first sel) :
    GoldSound.Runs e P h (prior e mode P h first) sel := by
  obtain ⟨s,pairs,us,M,t,valid,n,order,arity,dom,sep,many,away,all⟩ := trials
  refine ⟨s,pairs,us,M,t,valid,n,order,arity,dom,sep,many,away,?_⟩
  intro u hu
  obtain ⟨claim,⟨a,proof,eq⟩,heavy⟩ := all u hu
  exact ⟨claim,⟨a,answers limit room n proof,eq⟩,heavy⟩

-- Even one qualifying field determines an interpretation. This is
-- independent of whether the arithmetic projection cap has been met.
theorem coherent (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P h ≤ 2^20) (room : mode.width (bytes P h) < 2^30)
    (trials : Trials e mode P h first sel) :
    ∃ b x, GoldTrace.Reads e b (prior e mode P h first) ∧
      GoldOpening.read (Compare.compile P) (CompareWidths.profile P) h header b = some x ∧
      ∀ (r : NativeProjection.Selection) (s : Schedule (Residue r.field)), s.Valid →
        ∀ (n : s.reserve.length = h) (z : Residue r.field) (a : Reply (Residue r.field)),
        z^s.n ≠ 1 → Sampled e mode (Compare.compile P) (CompareWidths.profile P) h first r s z a →
          a = MaskedWire.respond s x.record (encoding r.field).cast
            (PublicMatrix.coins x s (encoding r.field).cast n) z := by
  obtain ⟨b,len,bits⟩ := (GoldTrace.early_iff ..).mp (GoldSound.early (runs limit room trials))
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp
    ((GoldOpening.exact_length (header:=header)).mpr ⟨ok.compile,len⟩)
  refine ⟨b,x,bits,hit,?_⟩
  intro r s valid n z a away early
  exact (GoldSound.answers_iff (sel:=r) hit bits (by unfold bytes at limit; omega)
    valid n away).mp (answers limit room n early)

-- No selection, schedule, weights or claimed answer enters prior.
-- The witnesses quantified below may vary across distinct fields.
theorem accepted {qs : List Nat} (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P h ≤ 2^20) (room : mode.width (bytes P h) < 2^30) (distinct : qs.Nodup)
    (trials : ∀ q ∈ qs, ∃ sel : NativeProjection.Selection,
      sel.field.q = q ∧ Trials e mode P h first sel)
    (many : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) < qs.length) :
    GoldSound.Source e P h header (prior e mode P h first) := by
  apply GoldSound.accepted ok header (by unfold bytes at limit; omega) distinct _ many
  intro q hq
  obtain ⟨sel,rfl,trial⟩ := trials q hq
  exact ⟨sel,rfl,runs limit room trial⟩

theorem accepted_one (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P h ≤ 2^20) (room : mode.width (bytes P h) < 2^30)
    (zero : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) = 0)
    (trials : Trials e mode P h first sel) :
    GoldSound.Source e P h header (prior e mode P h first) :=
  GoldSound.accepted_one ok header (by unfold bytes at limit; omega) zero (runs limit room trials)


theorem base_one {first : First Goldilocks.F} (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P h ≤ 2^20)
    (zero : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) = 0)
    (trials : Trials GoldSound.encode .plain P h first sel) :
    GoldSound.Source GoldSound.encode P h header (prior GoldSound.encode .plain P h first) :=
  accepted_one ok header limit (by simp only [Mode.width]; omega) zero trials

-- The eight honest columns are determined before choosing the late
-- field. The masked case also fixes their off-payload values here.
def inputs (e : Air.Encoding F Goldilocks.p) (mode : Mode) (b : Encoding.Bytes)
    (pad : Nat → Fin 8 → F) : First F :=
  let w := mode.width b.length
  let k := EarlyGeometry.depth w
  let inv := EarlyGeometry.h e w
  match mode with
  | .plain => EarlyRows.byteColumns e k inv b
  | .masked _ => EarlyMasked.first e k inv b pad

def Mode.Padding (mode : Mode) (e : Air.Encoding F Goldilocks.p) (n : Nat)
    (pad : Nat → EarlyRows.Column Column → F) (t : EarlyRows.Column Column → F → F) :=
  match mode with
  | .plain => True
  | .masked r =>
    let w := EarlyMasked.width n r
    ∀ i < 2^EarlyGeometry.depth w, ∀ c, EarlyMasked.count n c ≤ i →
      t c (EarlyGeometry.g e w ^ i) = pad i c

theorem honest (e : Air.Encoding F Goldilocks.p) {header b}
    {x : PublicMatrix.Witness (.retained P c) h}
    (hit : GoldOpening.read P c h header b = some x) (pad : Nat → EarlyRows.Column Column → F)
    (limit : size P c h ≤ 2^20) (room : mode.width (size P c h) < 2^30)
    (valid : s.Valid) (count : s.reserve.length = h) (away : u^s.n ≠ 1) :
    let n := size P c h
    let w := mode.width n
    let k := EarlyGeometry.depth w
    let cast := (encoding sel.field).cast
    let a := MaskedWire.respond s x.record cast (PublicMatrix.coins x s cast count) u
    ∃ t, (∀ j, t (EarlyRows.Column.bit j) = inputs e mode b (fun i l => pad i (.bit l)) j) ∧
      (∀ i, Polynomial.Degree (2^k-1) (t i)) ∧
      EarlyAgreement.Valid (2^k) (EarlyGeometry.g e w)
        (mode.residual e n (statement P c h sel s u a)) t ∧ mode.Padding e n pad t := by
  intro n w k cast a
  let cs := GoldSound.weights P c h sel s u
  let ys := fun j => a.get (MaskedAD.slot j)
  have len (j) : (cs j).length = n := (GoldOpening.shape P c count cast u j).1
  have short : sel.field.q < 2^254 := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  have ok : ∀ j, WireOpening.linear cast (cs j) b = ys j :=
    GoldOpening.reply hit (encoding sel.field) valid count away
  have actual := GoldOpening.length hit
  simp only [inputs,actual]
  cases mode with
  | plain =>
    obtain ⟨t,ordered,degree,good⟩ := EarlyRows.honest e n sel.field cs ys limit short len b actual ok
    exact ⟨t,ordered,degree,good,trivial⟩
  | masked r =>
    obtain ⟨t,ordered,degree,good,inactive⟩ :=
      EarlyMasked.honest e n r sel.field cs ys limit room short len b actual ok pad
    exact ⟨t,ordered,degree,good,inactive⟩

#print axioms answers
#print axioms runs
#print axioms coherent
#print axioms accepted
#print axioms accepted_one
#print axioms base_one
#print axioms honest
end No.GoldSample
