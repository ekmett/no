import ProtectedWeights

/- Recover the request and commitment from a low-degree view
   with the correct reduced scalar claims. -/
namespace No.GoldEnvelope
open Encoding ProtectedPrefix
open ProtectedDraws (table)
open SaltedBatch.Schedule (Roots)
open ScalarView.Script (Observation)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open Goldilocks (F)
open GoldCubic (E)
noncomputable section

structure Fits (P : Record.Plan) (sel : Selection) (u : Field sel) (o : Observation sel F E) : Prop where
  late : Composition.Fits (CausalFri.extension (2^height P)
    (generator sel (GoldRequest.active P+2049)) ((layout P).shift sel))
    (2^(height P+1)-1) o.1.2.1
  early : Composition.Fits (GoldFriBuild.domain (2^gold P)) (2*2^gold P-1) o.2.2.2.1
  scalar :
    let s := GoldRequest.schedule P (GoldRequest.spares P) sel
    ScaledMix.reduced s u (fun j => Extraction.column (fun _ => o.1.1.outside) j u)
      o.1.1.atOutside =
      Rows.claims (PrimeField.encoding sel.field).cast (MaskedSound.layout P)
        s.n s.active u o.2.1

variable {p : Prefix} {P : Record.Plan} {sel : Selection} {u : Field sel}
  {roots : Roots} {o : Observation sel F E}

private def short (p : Prefix) (msg : Bytes) : Option Bytes := do
  let d := p.hash.b3 msg 32
  guard (d.length = 32)
  return d

private theorem hashed (size : NativeMerkle.Proper p.hash) (msg : Bytes) :
    ∃ d, short p msg = some d := by
  simp [short,size,guard]

private theorem bind_live {A B : Type} {x : Option A} {f : A → Option B}
    (live : ∃ a, x = some a) (next : ∀ a, ∃ b, f a = some b) :
    ∃ b, x >>= f = some b := by
  obtain ⟨a,rfl⟩ := live
  exact next a

theorem bound_live (size : NativeMerkle.Proper p.hash) (P : Record.Plan)
    (pin trace aux : Bytes) : ∃ d, binding p P pin trace aux = some d := by
  unfold binding GoldRotatedLate.binding
  refine bind_live (hashed size _) fun _ => ?_
  exact bind_live (hashed size _) (fun _ => hashed size _)

theorem table_live (size : NativeMerkle.Proper p.hash) (P : Record.Plan) (sel : Selection)
    (u : Field sel) (roots : Roots) (a : AdaptiveScaled.Head (Field sel)) :
    ∃ d, table p P sel u roots a = some d := by
  unfold table
  refine bind_live (bound_live size _ _ _ _) (fun _ => ?_)
  simp [size,guard]

theorem scalar (fit : Fits P sel u o) {n : Native sel}
    (hit : native p P sel u roots o.1 = some n) :
    ∃ req, GoldRequest.deriveScalar P (GoldRequest.spares P) sel n.transcript
      o.1.1.atOutside = some req := by
  unfold native at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact ⟨_,(GoldRequest.deriveScalar_iff ..).mpr ⟨rfl,o.2.1,fit.scalar,rfl⟩⟩

theorem commitment_live (width : NativeMerkle.Proper p.hash) (fit : Fits P sel u o)
    {n : Native sel} (hit : native p P sel u roots o.1 = some n) :
    ∃ c, commitment p P sel u roots o.1 = some c := by
  rw [commitment,hit]
  simp only [Option.bind_eq_bind,Option.bind_some,GoldRotatedLate.context]
  apply bind_live (scalar fit hit)
  intro req
  exact bind_live (hashed width _) (fun _ => hashed width _)

theorem depth_bounds (limit : ProtectedSetup.Limits P) : 8 ≤ gold P ∧ gold P ≤ 18 := by
  have bound := limit.early
  change 8 ≤ (max (GoldRequest.scalarBytes P) 231 + 2048).log2 + 1 ∧
    (max (GoldRequest.scalarBytes P) 231 + 2048).log2 + 1 ≤ 18
  have lo : 7 ≤ (max (GoldRequest.scalarBytes P) 231 + 2048).log2 :=
    (Nat.le_log2 (by omega)).mpr (by omega)
  have hi : (max (GoldRequest.scalarBytes P) 231 + 2048).log2 < 18 :=
    (Nat.log2_lt (by omega)).mpr (by omega)
  omega

def geometry (p : Prefix) (sel : Selection) (nonce : p.nonce.length = 32) (bounds : ProtectedSetup.Limits P) :
    ProtectedWire.Shape where
  nonce := p.nonce
  freshSize := nonce
  sel := sel
  l := height P
  g := gold P
  native := by
    have pos : 2 ≤ rows P := Nat.le_max_left ..
    have bound : (rows P).log2 < 16 :=
      (Nat.log2_lt (by omega)).mpr (Nat.lt_of_le_of_lt bounds.native (by decide))
    unfold height; omega
  gold := Nat.le_trans (Nat.add_le_add_right (depth_bounds bounds).2 2) (by decide)

#print axioms geometry
#print axioms table_live
#print axioms commitment_live
#print axioms depth_bounds
end
end No.GoldEnvelope
