import GoldSample
import EarlyRun

/- A sufficient ideal-draw threshold for the three actual requests.
   N bounds inverse challenge mass and is independent of the late q.
   Witness columns and their ordering are fixed before these draws. -/
namespace No.GoldSample
open PaddingMask (Column Schedule)
open PrimeField Record RetainedRecord
open WireOpening (Reply)
open GoldOpening (size)

variable {F Ω : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : Mode} {P : Plan} {c : Profile P} {h N m : Nat} {first : First F}
  {sel : NativeProjection.Selection} {s : Schedule (Residue sel.field)}
  {u : Residue sel.field} {a : Reply (Residue sel.field)}
  {tapes : List Ω} {out : Ω → Bool}

def Game (e : Air.Encoding F Goldilocks.p) (mode : Mode)
    (P : Plan) (c : Profile P) (h : Nat) (first : First F)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (u : Residue sel.field) (a : Reply (Residue sel.field))
    (N m : Nat) (tapes : List Ω) (out : Ω → Bool) :=
  let n := size P c h
  let w := mode.width n
  let k := EarlyGeometry.depth w
  ∃ late acc, ∃ (is : List (EarlyRows.Column Column)) (js : List (EarlyRows.Rule Column)),
    EarlyRun.weightsCount mode.localOnly is js = m ∧
    EarlyRun.Run N (2^k) (k+1) (EarlyGeometry.pairs e w) (EarlyGeometry.g e w)
      (mode.residual e n (statement P c h sel s u a)) (columns first late acc)
      mode.localOnly is js tapes out

theorem heavy_of_game (positive : 0 < N) (room : mode.width (size P c h) < 2^30)
    (game : Game e mode P c h first sel s u a N m tapes out)
    (many : EarlyRun.cost N (2^EarlyGeometry.depth (mode.width (size P c h))) m * tapes.length <
      N * 2^134 * Distance.count tapes (fun ω => out ω = true)) :
    Sampled e mode P c h first sel s u a := by
  let w := mode.width (size P c h)
  have fit := (EarlyGeometry.fits w).mpr room
  have arity := EarlyGeometry.arity e w
  obtain ⟨late,acc,is,js,rfl,play⟩ := game
  exact ⟨late,acc,EarlyRun.heavy positive arity (by rwa [Nat.pow_succ'])
    (EarlyGeometry.odd e) (EarlyGeometry.domain e w fit) play many⟩

-- The early tapes are conditional on this field, outside point and
-- public reply. The batch size is counted from the supplied lists,
-- including any repetitions. The late Heavy condition is unchanged.
def Ideal (e : Air.Encoding F Goldilocks.p) (mode : Mode) (N : Nat)
    (P : Plan) (h : Nat) (first : First F) (sel : NativeProjection.Selection) :=
  let ring := Compare.compile P
  let c := CompareWidths.profile P
  let n := 2^EarlyGeometry.depth (mode.width (bytes P h))
  MaskedSound.Trials (MaskedSound.layout P) h sel (fun s u claim =>
    ∃ a, claim = Rows.claims (encoding sel.field).cast (MaskedSound.layout P) s.n s.active u a ∧
      ∃ (Ω : Type) (m : Nat) (tapes : List Ω) (out : Ω → Bool),
        Game e mode ring c h first sel s u a N m tapes out ∧
        EarlyRun.cost N n m * tapes.length < N * 2^134 * Distance.count tapes (fun ω => out ω = true))

theorem trials_of_ideal (positive : 0 < N) (room : mode.width (bytes P h) < 2^30)
    (ideal : Ideal e mode N P h first sel) : Trials e mode P h first sel := by
  obtain ⟨s,pairs,us,M,t,valid,n,order,arity,dom,sep,many,away,all⟩ := ideal
  refine ⟨s,pairs,us,M,t,valid,n,order,arity,dom,sep,many,away,?_⟩
  intro u hu
  obtain ⟨claim,⟨a,eq,Ω,m,tapes,out,game,threshold⟩,heavy⟩ := all u hu
  exact ⟨claim,⟨a,heavy_of_game positive room game threshold,eq⟩,heavy⟩

theorem accepted_ideal {qs : List Nat} (positive : 0 < N) (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P h ≤ 2^20) (room : mode.width (bytes P h) < 2^30) (distinct : qs.Nodup)
    (games : ∀ q ∈ qs, ∃ sel : NativeProjection.Selection,
      sel.field.q = q ∧ Ideal e mode N P h first sel)
    (many : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) < qs.length) :
    GoldSound.Source e P h header (prior e mode P h first) := by
  apply accepted ok header limit room distinct _ many
  intro q hq
  obtain ⟨sel,rfl,play⟩ := games q hq
  exact ⟨sel,rfl,trials_of_ideal positive room play⟩

theorem accepted_ideal_one (positive : 0 < N) (ok : Valid P) (header : Encoding.Bytes)
    (limit : bytes P h ≤ 2^20) (room : mode.width (bytes P h) < 2^30)
    (zero : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) = 0)
    (game : Ideal e mode N P h first sel) :
    GoldSound.Source e P h header (prior e mode P h first) :=
  accepted_one ok header limit room zero (trials_of_ideal positive room game)

#print axioms heavy_of_game
#print axioms trials_of_ideal
#print axioms accepted_ideal
#print axioms accepted_ideal_one
end No.GoldSample
