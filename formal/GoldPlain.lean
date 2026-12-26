import GoldComplete
import GoldRequest
import CompareText

/- One honest retained payload before any field selection. The plain
   profile uses the masked early equations with zero reserve and
   deterministically zero padding. Every CRT member uses this payload. -/
namespace No.GoldPlain
open Encoding GoldRequest LinkedComplete NativeProjection
open PrimeField (encoding)
open Goldilocks (F)
noncomputable section

structure Source (P : Record.Plan) where
  text : String
  parsed : TextRecord.decodePlan text = some P
  supported : Compare.supported P = true
  lim : active P ≤ 16384
  small : payload P < 2^18

structure Data (P : Record.Plan) where
  lim : active P ≤ 16384
  small : payload P < 2^18
  bytes : Bytes
  x : PublicMatrix.Witness (.retained (Compare.compile P) (CompareWidths.profile P)) 0
  hit : GoldOpening.read (Compare.compile P) (CompareWidths.profile P) 0 [] bytes = some x
  passed : Record.check (Compare.compile P) x.record.inputs = true

def rows (P : Record.Plan) := size (active P + 0)
def height (P : Record.Plan) := (rows P).log2
def gen (sel : Selection) (P : Record.Plan) := generator sel (active P + 0)
def shift (P : Record.Plan) (sel : Selection) :=
  (NativeFri.cosetShift sel.field (4*rows P)).getD 0

variable {P : Record.Plan}

theorem prepare (src : Source P) (xs : List Nat) (yes : Record.check P xs = true) :
    ∃ d : Data P, Compare.expand P xs = some d.x.record.inputs ∧
      d.bytes = GoldOpening.pack P d.x.record.words [] := by
  have small : 255*GoldSample.bytes P 0 < 2^28 := by
    change 255*payload P < _
    have := src.small
    omega
  obtain ⟨full,words,x,_,expanded,_,hit,inputs,rows,_⟩ :=
    GoldSound.honest Goldilocks.encoding (P:=P) (h:=0) (reserve:=[])
      (RetainedRecord.valid src.parsed) yes [] rfl small
  have passed : Record.check (Compare.compile P) x.record.inputs = true := by
    obtain ⟨_,source,pos,_,eq⟩ := Compare.expand_iff.mp expanded
    rw [inputs,eq]
    exact (Compare.compile_iff source pos _).mpr ⟨yes,rfl⟩
  exact ⟨⟨src.lim,src.small,_,x,hit,passed⟩,by dsimp; rwa [inputs],by dsimp; rw [rows]⟩

namespace Data
variable (d : Data P) (sel : Selection)

theorem length : d.bytes.length = payload P := GoldOpening.length d.hit

include d in
theorem cap : rows P ≤ 2^15 :=
  (FriSize.padded_to (k:=15) (by decide) (active P+0) (by have := d.lim; omega)).2

include d in
theorem room : active P + 0 ≤ rows P :=
  (FriSize.padded_to (k:=15) (by decide) (active P+0) (by have := d.lim; omega)).1

include d in
theorem layout :
    let s := schedule P 0 sel
    s.Valid ∧ s.active.map s.selectors = MaskedWire.selectors (MaskedSound.layout P) ∧
      s.n = rows P ∧ s.roots = NativeProjection.roots sel (active P + 0) := by
  have small := (LinkedComplete.dimensions _ d.cap).2.1
  exact schedule_spec P 0 sel d.room (by unfold rounds at small; omega)

include d in
theorem sized : (schedule P 0 sel).n = rows P := (d.layout sel).2.2.1

include d in
theorem count : (schedule P 0 sel).reserve.length = 0 := (lengths P 0 sel d.room).2

def coins := PublicMatrix.coins d.x (schedule P 0 sel) (encoding sel.field).cast (d.count sel)

def data := (MaskedWire.bridge _ (d.layout sel).1 (d.layout sel).2.1
  d.x.record (encoding sel.field)).choose

def trace := (schedule P 0 sel).extend (d.data sel) (d.coins sel)
def claim (u : Field sel) := d.trace sel u

def weights (_ : Data P) (sel : Selection) (u : Field sel) :=
  GoldSound.weights (ring P) (CompareWidths.profile P) 0 sel (schedule P 0 sel) u

def reply (u : Field sel) := MaskedWire.respond (schedule P 0 sel) d.x.record
  (encoding sel.field).cast (d.coins sel) u

def spec (u : Field sel) := GoldSample.statement (ring P) (CompareWidths.profile P) 0
  sel (schedule P 0 sel) u (d.reply sel u)

theorem spec_bytes (u : Field sel) : (d.spec sel u).bytes = payload P := rfl

theorem trace_degree : Air.TraceDegree (d.trace sel) (rows P) := by
  rw [← d.sized sel]
  have h := (schedule P 0 sel).degree (d.data sel) (d.coins sel)
  exact ⟨h .x,h .y,h .z,h .add,h .mul⟩

-- Interpolation at the original roots recovers the ordered primal
-- rows followed only by the required inactive alignment rows.
theorem trace_rows :
    (NativeProjection.roots sel (active P + 0)).map (d.trace sel) =
      (Residual.active (MaskedSound.layout P).residuals).map
        (Wiring.gather ((encoding sel.field).cast ∘ Record.values d.x.record.words)) ++
        List.replicate (rows P - active P) (Air.idle 0 0 0) := by
  let s := schedule P 0 sel
  have valid := (d.layout sel).1
  have good := (MaskedWire.bridge _ valid (d.layout sel).2.1 d.x.record
    (encoding sel.field)).choose_spec (d.coins sel)
  have len : s.alignment.length = rows P - active P := by
    change ((NativeProjection.roots sel (active P + 0)).drop (active P + 0)).length = _
    rw [List.length_drop]
    simp [NativeProjection.roots,Coset.length,rows]
  rw [← (d.layout sel).2.2.2]
  change s.roots.map (s.extend _ _) = _
  rw [List.map_congr_left (fun x hit => s.interpolates valid (d.data sel) (d.coins sel) hit)]
  rw [PaddingMask.Schedule.roots,List.length_eq_zero_iff.mp (d.count sel),List.append_nil,
    List.map_append]
  refine congr (congrArg List.append good.1) ?_
  refine (List.map_congr_left good.2.2.1).trans ?_
  rw [List.map_const',len]

theorem trace_valid :
    Air.Valid ((NativeProjection.roots sel (active P + 0)).map (d.trace sel)) := by
  rw [d.trace_rows,Air.padding]
  · exact d.x.record.active (encoding sel.field) d.passed
  · intro row hit
    rw [(List.mem_replicate.mp hit).2]
    exact ⟨rfl,rfl⟩

theorem linear (u : Field sel) (away : u^(rows P) ≠ 1) (j : PaddingMask.Column) :
    WireOpening.linear (encoding sel.field).cast (d.weights sel u j) d.bytes =
      (d.reply sel u).get (MaskedAD.slot j) :=
  GoldOpening.reply d.hit (encoding sel.field) (d.layout sel).1 (d.count sel)
    (by rwa [d.sized sel]) j

theorem derive (t : NativeFri.Transcript sel.field) (away : t.outside^(rows P) ≠ 1)
    (same : t.claim = d.trace sel t.outside) :
    GoldRequest.derive P 0 sel t = some (d.spec sel t.outside) := by
  refine (derive_iff ..).mpr ⟨d.room,d.reply sel t.outside,?_,rfl⟩
  have good := (MaskedWire.bridge _ (d.layout sel).1 (d.layout sel).2.1 d.x.record
    (encoding sel.field)).choose_spec (d.coins sel)
  funext j
  rw [NativeFri.Transcript.claimAt,same,reply]
  have link := good.2.2.2 t.outside (by rwa [d.sized sel]) j
  exact (by cases j <;> exact link.symm)

include d in
theorem geometry :
    NativeFri.cosetShift sel.field (4*rows P) = some (shift P sel) ∧
    Extraction.Domain (rows P) (Combined.domain (GoldComplete.pairs sel (active P+0) (shift P sel))) ∧
    ∀ u : Field sel, u^(4*rows P) ≠ (shift P sel)^(4*rows P) →
      ∀ x ∈ Combined.domain (GoldComplete.pairs sel (active P+0) (shift P sel)), x ≠ u := by
  obtain ⟨z,hit,dom,outside⟩ := GoldComplete.geometry sel
    (show active P+0 ≤ 2^15 by have := d.lim; omega)
  unfold shift rows
  rw [hit]
  exact ⟨rfl,dom,outside⟩

include d in
theorem shift_eq : NativeFri.cosetShift sel.field (4*rows P) = some (shift P sel) :=
  (d.geometry sel).1

include d in
theorem domain : Extraction.Domain (rows P)
    (Combined.domain (GoldComplete.pairs sel (active P+0) (shift P sel))) :=
  (d.geometry sel).2.1

def first : GoldSample.First F :=
  GoldSample.inputs Goldilocks.encoding (.masked 0) d.bytes (fun _ _ => 0)

theorem first_value (j : Fin 8) :
    let w := EarlyMasked.width (payload P) 0
    ∀ i < 2^EarlyGeometry.depth w, d.first j (EarlyGeometry.g Goldilocks.encoding w ^ i) =
      if i < payload P then Goldilocks.encoding.cast (PayloadBits.bits d.bytes (8*i+j)) else 0 := by
  intro w i hi
  have fit : EarlyGeometry.depth w ≤ 30 :=
    (EarlyGeometry.fits _).mpr (by have := d.small; unfold w EarlyMasked.width; omega)
  simp only [first,GoldSample.inputs,GoldSample.Mode.width,EarlyMasked.first,d.length]
  exact FFT.original (EarlyGeometry.root Goldilocks.encoding w fit)
    (EarlyGeometry.inv Goldilocks.encoding w fit) (EarlyGeometry.odd Goldilocks.encoding) _ hi

theorem early (u : Field sel) (away : u^(rows P) ≠ 1) :
    let mode := GoldSample.Mode.masked 0
    let w := mode.width (payload P)
    let k := EarlyGeometry.depth w
    ∃ t, (∀ j, t (EarlyRows.Column.bit j) = d.first j) ∧
      (∀ i, Polynomial.Degree (2^k-1) (t i)) ∧
      EarlyAgreement.Valid (2^k) (EarlyGeometry.g Goldilocks.encoding w)
        (mode.residual Goldilocks.encoding (payload P) (d.spec sel u)) t ∧
      mode.Padding Goldilocks.encoding (payload P) (fun _ _ => 0) t := by
  have small := d.small
  exact GoldSample.honest (mode:=.masked 0) (sel:=sel) (u:=u) Goldilocks.encoding d.hit
    (fun _ _ => 0) (show payload P ≤ 2^20 by omega)
    (show max (payload P) 231 + 0 < 2^30 by omega)
    (d.layout sel).1 (d.count sel) (by rwa [d.sized sel])

#print axioms prepare
#print axioms layout
#print axioms shift_eq
#print axioms domain
#print axioms trace_rows
#print axioms trace_valid
#print axioms linear
#print axioms derive
#print axioms first_value
#print axioms early
end Data
end
end No.GoldPlain
