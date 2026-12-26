import ScaledMix
import ScalarOpening
import GoldSample

/- One input table before all field choices, with exactly three scalar
   coins. In each late field one mask, trace, scale and three auxiliary
   oracles serve all outside points. The two batch checks use the same
   masked openings. Authentication of the oracles remains external. -/
namespace No.ScalarSound
open GoldSample (Mode First bytes prior)
open MaskedSound (layout)
open WireOpening (Reply)
open PaddingMask (Schedule Column)
open PrimeField Record RetainedRecord

variable {F : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : Mode} {P : Plan} {first : First F}
  {sel : NativeProjection.Selection} {s : Schedule (Residue sel.field)}
  {b u : Residue sel.field} {a : Reply (Residue sel.field)}

def weights (P : Plan) (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (b u : Residue sel.field) :=
  ScalarOpening.request (Compare.compile P) (CompareWidths.profile P) s b (encoding sel.field).cast u

def Sampled (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Plan) (first : First F)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (b u : Residue sel.field) (a : Reply (Residue sel.field)) :=
  GoldSample.Checked e mode (bytes P 1) first
    (EarlyRows.statement (bytes P 1) sel.field (weights P sel s b u)
      (fun j => a.get (MaskedAD.slot j)))

theorem extract (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (proof : Sampled e mode P first sel s b u a) :
    ∃ bs : Encoding.Bytes, bs.length = bytes P 1 ∧ GoldTrace.Reads e bs (prior e mode P 1 first) ∧
      ∀ j, WireOpening.linear (encoding sel.field).cast (weights P sel s b u j) bs =
        a.get (MaskedAD.slot j) :=
  GoldSample.extract sel _ _ limit room
    (fun j => ScalarOpening.length _ _ s b (encoding sel.field).cast u j) proof

variable {header bs : Encoding.Bytes} {x : PublicMatrix.Witness (layout P) 1}

theorem reply (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (read : GoldOpening.read (Compare.compile P) (CompareWidths.profile P) 1 header bs = some x)
    (bits : GoldTrace.Reads e bs (prior e mode P 1 first))
    (valid : s.Valid) (root : b ∈ s.reserve) (away : u^s.n ≠ 1)
    (proof : Sampled e mode P first sel s b u a) :
    let cast := (encoding sel.field).cast
    a = MaskedWire.respond s x.record cast (ScalarReserve.seed s b (ScalarOpening.key x cast)) u := by
  obtain ⟨other,len,agree,cols⟩ := extract limit room proof
  obtain rfl := agree.unique bits (len.trans (GoldOpening.length read).symm)
  have eq (j) := (cols j).symm.trans
    (ScalarOpening.reply read (encoding sel.field) valid root away j)
  exact congr (congr (congrArg Reply.mk (eq .x)) (eq .y)) (eq .z)

def Trials (e : Air.Encoding F Goldilocks.p) (mode : Mode) (P : Plan) (first : First F)
    (sel : NativeProjection.Selection) :=
  let L := Residue sel.field
  ∃ (s : Schedule L) (b : L) (rest pairs us : List L) (scale : L)
      (M : Batch.Col L) (t : L → Air.Row L) (U : Column → Batch.Col L),
    s.Valid ∧ s.reserve = b::rest ∧
    s.active.map s.selectors = MaskedWire.selectors (layout P) ∧
    pairs.length = 2*s.n ∧ Extraction.Domain s.n (Combined.domain pairs) ∧ scale ≠ 0 ∧
    us.Nodup ∧ s.n ≤ us.length ∧
    (∀ u ∈ us, u^s.n ≠ 1 ∧ ∀ z ∈ Combined.domain pairs, z ≠ u ∧ z ≠ u/scale) ∧
    ∀ u ∈ us, ∃ claim r a,
      ScaledMix.Heavy M s.n s.reserve.length pairs u scale t U claim r ∧
      Sampled e mode P first sel s b u a ∧
      ScaledMix.reduced s u claim r =
        Rows.claims (encoding sel.field).cast (layout P) s.n s.active u a

theorem pass (ok : Valid P)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (read : GoldOpening.read (Compare.compile P) (CompareWidths.profile P) 1 header bs = some x)
    (bits : GoldTrace.Reads e bs (prior e mode P 1 first))
    (trials : Trials e mode P first sel) :
    Bridge.Pass (Compare.compile P).gates (values x.record.words)
      (fun i => values x.record.words i % sel.field.q) sel.field.q := by
  obtain ⟨s,b,rest,pairs,us,scale,M,t,U,valid,firstRoot,order,arity,dom,_,sep,many,away,all⟩ := trials
  have pos : 0 < s.reserve.length := by simp [firstRoot]
  have root : b ∈ s.reserve := by simp [firstRoot]
  let enc := encoding sel.field
  let seed := ScalarReserve.seed s b (ScalarOpening.key x enc.cast)
  obtain ⟨data,bridge⟩ := MaskedWire.bridge s valid order x.record enc
  obtain ⟨rows,_,_,answer⟩ := bridge seed
  apply MaskedSound.pass_of_active (w:=x) (sel:=sel) ok (GoldOpening.retained read)
  rw [← rows,← show s.active.map (s.extend data seed) = s.active.map (s.table data seed) from
    List.map_congr_left fun y hy => s.interpolates valid data seed (by simp [Schedule.roots,hy])]
  apply ScaledMix.constraints (M:=M) (t:=t) (U:=U) valid pos arity (checked_odd sel.passed)
    dom _ (s.degree data seed) sep many (fun u hu => (away u hu).2)
  intro u hu
  obtain ⟨claim,r,a,heavy,proof,eq⟩ := all u hu
  refine ⟨claim,r,heavy,?_⟩
  rw [eq,reply limit room read bits valid root (away u hu).1 proof]
  exact funext (answer u (away u hu).1)

theorem coherent (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (trials : Trials e mode P first sel) :
    ∃ bs x, GoldTrace.Reads e bs (prior e mode P 1 first) ∧
      GoldOpening.read (Compare.compile P) (CompareWidths.profile P) 1 header bs = some x := by
  obtain ⟨s,_,_,_,us,_,_,_,_,_,_,_,_,_,_,_,many,_,all⟩ := trials
  have pos : 2 ≤ s.n := Nat.le_max_left ..
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil us (by intro eq; simp [eq] at many; omega)
  obtain ⟨_,_,_,_,sample,_⟩ := all u hu
  obtain ⟨bs,len,bits,_⟩ := extract limit room sample
  obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp
    ((GoldOpening.exact_length (header:=header)).mpr ⟨ok.compile,len⟩)
  exact ⟨bs,x,bits,read⟩

theorem count {qs : List Nat} (ok : Valid P)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (read : GoldOpening.read (Compare.compile P) (CompareWidths.profile P) 1 header bs = some x)
    (bits : GoldTrace.Reads e bs (prior e mode P 1 first))
    (bad : ¬MaskedSound.Correct x) (distinct : qs.Nodup)
    (runs : ∀ q ∈ qs, ∃ sel : NativeProjection.Selection, sel.field.q = q ∧ Trials e mode P first sel) :
    qs.length ≤ RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) := by
  apply RetainedSound.count_of_pass ok (GoldOpening.retained read) bad distinct
  · intro q hq
    obtain ⟨sel,rfl,_⟩ := runs q hq
    exact MaskedSound.selection sel
  · intro q hq
    obtain ⟨sel,rfl,trial⟩ := runs q hq
    exact ⟨_,pass ok limit room read bits trial⟩

theorem accepted {qs : List Nat} (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (distinct : qs.Nodup)
    (trials : ∀ q ∈ qs, ∃ sel : NativeProjection.Selection, sel.field.q = q ∧ Trials e mode P first sel)
    (many : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) < qs.length) :
    GoldSound.Source e P 1 header (prior e mode P 1 first) := by
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil qs (by intro eq; simp [eq] at many)
  obtain ⟨sel,_,trial⟩ := trials q hq
  obtain ⟨bs,x,bits,read⟩ := coherent ok header limit room trial
  exact ⟨bs,x,bits,read,Classical.byContradiction
    fun bad => Nat.not_le.mpr many (count ok limit room read bits bad distinct trials)⟩

theorem accepted_one (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P 1 ≤ 2^20) (room : mode.width (bytes P 1) < 2^30)
    (zero : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) = 0)
    (trial : Trials e mode P first sel) :
    GoldSound.Source e P 1 header (prior e mode P 1 first) :=
  accepted (qs:=[sel.field.q]) ok header limit room (by simp)
    (by simp; exact ⟨sel,rfl,trial⟩) (by simp [zero])

-- The 192 reserve bytes are separate from the ten arithmetic bytes.
#guard
  let P := Lowering.compile (Triangle.program 256)
  let ring := Compare.compile P
  let c := CompareWidths.profile P
  bytes P 1 == 202 && RetainedBound.cap ring c == 0 &&
    (Residual.active (layout P).residuals).length == 7

#print axioms extract
#print axioms reply
#print axioms pass
#print axioms count
#print axioms accepted
#print axioms accepted_one
end No.ScalarSound
