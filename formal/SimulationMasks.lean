import FastMask
import FastReserve
import GoldExtend
import SimulationDrive

/- The public simulator needs each mixed mask in two forms. The
   commitment consumes the complete vector in coset order. Adaptive
   openings consult the same vector by field point, with zero outside. -/
namespace No.SimulationMasks
open ProtectedPrefix ProtectedSetup
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open GoldCubic (E)
open Goldilocks (F)
open MaskSampler (Coeff eval)
open ProtectedDraws

variable {P : Record.Plan} (p : Prefix) (lim : Limits P)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

private abbrev nativeGen (P : Record.Plan) (sel : Selection) :=
  generator sel (GoldRequest.active P+2049)

def native (P : Record.Plan) (sel : Selection) (cs : List (Field sel)) :=
  let h := height P
  let s := (layout P).shift sel
  FastExtend.transform (h+2) (nativeGen P sel) (FastMask.twisted h s cs).read

def cubic (k : Nat) (cs : List E) :=
  GoldExtend.forward (k+2) (Goldilocks.radix (k+1)) (FastMask.twisted k GoldFri.shift cs).read

theorem native_eq (cs : Coeff (Field sel) (script lim ok).late.s.n) :
    ∀ i < 2^(height P+2), (native P sel cs.val)[i]?.getD 0 =
      eval cs.val ((layout P).shift sel * nativeGen P sel ^ i) := by
  intro i hi
  have size : (script lim ok).late.s.n = 2^height P :=
    (ProtectedSetup.count P sel).trans (GoldLateAccept.rows_eq lim.native).symm
  rw [native,FastExtend.transform_eq _ _ _ hi]
  exact FastMask.exact (Profile.cert P sel lim.native) _ cs size hi

theorem cubic_eq {k : Nat} (fit : k ≤ 30) (cs : Coeff E (2^k)) :
    ∀ i < 2^(k+2), (cubic k cs.val)[i]?.getD 0 =
      eval cs.val (GoldFri.shift * GoldFri.generator (k+1) ^ i) := by
  intro i hi
  rw [cubic,GoldExtend.forward_eq _ _ _ hi]
  exact FastMask.exact (GoldCubic.radix_ok (j:=k+1) (by omega)) _ cs rfl hi

theorem early_domain :
    (EarlyRows.points (script lim ok).base (script lim ok).w).map (script lim ok).inclusion.up =
      Coset.points (2^(EarlyGeometry.depth (script lim ok).w+2))
        (GoldFri.generator (EarlyGeometry.depth (script lim ok).w+1)) GoldFri.shift := by
  let a := script lim ok
  have h := GoldEnvelope.gold_domain a.w ((EarlyGeometry.fits _).mpr a.room)
  rw [GoldFriBuild.domain,Nat.log2_two_pow,
    show 4*2^EarlyGeometry.depth a.w = 2^(EarlyGeometry.depth a.w+2) by
      rw [Nat.pow_succ,Nat.pow_succ]; omega] at h
  exact h.symm

private def key (x : E) : Nat × Nat × Nat := (x.c0.val,x.c1.val,x.c2.val)

private theorem key_injective (x y : E) (eq : key x = key y) : x = y := by
  obtain ⟨a,b,c⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  cases x; cases y
  exact E.mk.injEq _ _ _ _ _ _ |>.mpr ⟨Fin.ext a,Fin.ext b,Fin.ext c⟩

private theorem native_key (sel : Selection) (x y : Field sel)
    (eq : PrimeField.val sel.field x = PrimeField.val sel.field y) : x = y :=
  Fin.ext eq

def prepare (t : SimulationTape.Tape (script lim ok)) :
    AdaptiveMerkle.Reference (script lim ok) × FriEnvelope.Input sel :=
  let a := script lim ok
  let (free,cs) := ProtectedTape.inputs a t.early
  let k := EarlyGeometry.depth a.w
  let late := native P sel t.native.val
  let early := cubic k cs.val
  let V := FastMask.sample a.late.cosets.domain t.native late
    (Profile.domain (ProtectedPrivacy.run p lim ok) lim.native)
    (native_eq lim ok t.native) (native_key sel)
  let M := FastMask.sample (ProtectedRandom.domain a) cs early (early_domain lim ok)
    (cubic_eq ((EarlyGeometry.fits _).mpr a.room) cs) key_injective
  let keys := ReserveView.triple t.keys
  let reserve := (FastReserve.reserve a.late.s a.late.s.reserve.length t.reserve).read
  let claims := SimulationLate.claims lim ok keys reserve
  ((V,keys,reserve,M,free),⟨AdaptiveScaled.head claims,late,early⟩)

theorem prepare_eq (t : SimulationTape.Tape (script lim ok)) :
    let x := SimulationTape.decode (script lim ok) t
    prepare p lim ok t = (x,SimulationDrive.inputs lim ok x) := by
  let a := script lim ok
  have v := FastMask.vector a.late.cosets.domain t.native (native P sel t.native.val)
    (Profile.domain (ProtectedPrivacy.run p lim ok) lim.native)
    (native_eq lim ok t.native) (by rw [native,FastExtend.transform,Array.size_ofFn])
  let cs := ProtectedTape.coefficients a t.early
  have e := FastMask.vector (ProtectedRandom.domain a) cs (cubic (EarlyGeometry.depth a.w) cs.val)
    (early_domain lim ok) (cubic_eq ((EarlyGeometry.fits _).mpr a.room) cs)
    (GoldExtend.forward_size ..)
  dsimp only
  simp only [prepare,ProtectedTape.inputs_eq,FastMask.sample_eq,FastReserve.reserve_eq]
  apply Prod.ext
  · rfl
  · dsimp only [SimulationDrive.inputs]
    rw [FriVector.earlyTable,Nat.log2_two_pow,Profile.depth (ProtectedPrivacy.run p lim ok)]
    rw [FriEnvelope.Input.mk.injEq]
    exact ⟨rfl,v,e⟩

#print axioms native_eq
#print axioms cubic_eq
#print axioms prepare_eq
end No.SimulationMasks
