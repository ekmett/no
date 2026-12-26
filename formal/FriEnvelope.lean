import FriVector
import GoldAvailable

/- Assemble the ideal padded frame directly from the protected
   openings, public roots, outside claims and two mixed arrays. -/
namespace No.FriEnvelope
open Encoding ProtectedPrefix
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open ScalarView.Script (Observation)
open SaltedBatch.Schedule (Roots)
open ProtectedDraws (start table)
open ProtectedWire.Shape (Parts)
open Goldilocks (F)
open GoldCubic (E)

structure Input (sel : Selection) where
  claim : AdaptiveScaled.Head (Field sel)
  late : Array (Field sel)
  early : Array E

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
  (roots : Roots) (o : Observation sel F E)

def input : Input sel where
  claim := AdaptiveScaled.head o.1.1
  late := FriVector.tabulate (height P+1) (generator sel (GoldRequest.active P+2049))
    ((layout P).shift sel) o.1.2.1
  early := FriVector.earlyTable (2^gold P) o.2.2.2.1

def native (i : Input sel) : Option (GoldEnvelope.Native sel) := do
  let pin := start p P roots
  let digest ← table p P sel u roots i.claim
  let g := generator sel (GoldRequest.active P+2049)
  let shift := (layout P).shift sel
  let l := height P
  let tape ← FriVector.late p.hash p.fuel sel pin digest l g shift i.claim.1 i.late
  let weights ← (NativeFri.mix p.hash p.fuel sel.field pin
    (GoldLateHonest.header digest l) shift i.claim.1).toOption
  let (t,b) := FriVector.native (sel:=sel) p.hash pin digest i.claim.1 tape u weights g shift i.late
  let bytes := GoldRotatedLate.nativePrefix t i.claim.2 ++ b
  return ⟨⟨word (roots[1]?.getD 0),word (roots[2]?.getD 0),t.header.initial,bytes⟩,t⟩

private theorem native_eq (cap : rows P ≤ 2^15) (nz : (layout P).shift sel ≠ 0)
    (fit : GoldEnvelope.Fits P sel u o) :
    native p P sel u roots (input P sel o) = GoldEnvelope.native p P sel u roots o.1 := by
  have cert := ProtectedDraws.Profile.cert P sel cap
  rw [Nat.pow_succ'] at cert
  unfold native GoldEnvelope.native ProtectedDraws.nativeDraw
  simp only [input]
  cases t : table p P sel u roots (AdaptiveScaled.head o.1.1) with
  | none => rfl
  | some digest =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [FriVector.late_eq _ _ _ _ _ cert nz fit.late]
    simp only [FriVector.native_eq _ _ _ _ _ _ _ cert nz fit.late]

-- Reuse the native transcript for the next public context. The
-- protected native bytes enter the envelope only after this step.
def context (a : AdaptiveScaled.Head (Field sel)) (n : GoldEnvelope.Native sel) :
    Option Bytes := do
  let c ← GoldRotatedLate.context p.hash (start p P roots) (GoldRequest.active P)
    (GoldRequest.spares P) (GoldRequest.scalarBytes P) (2^gold P)
    n.packet P sel n.transcript a.2
  return GoldMix.context p.hash.b3 c (GoldEnvelope.keys p roots)

def frame (v : Parts) (n : GoldEnvelope.Native sel) (y : FriVector.Early) :
    GoldProtocol.Frame where
  nonce := p.nonce
  early := word (roots[0]?.getD 0)
  late := GoldEnvelope.extend sel n v.native
  helper := word (roots[3]?.getD 0)
  mask := some (word (roots[4]?.getD 0))
  opening := FriVector.earlyBytes p.hash.b3 y ++ v.gold

local instance (f : GoldProtocol.Frame) (b : Bytes) :
    Decidable (f.Fits .padded b) := by
  unfold GoldProtocol.Frame.Fits
  infer_instance

def render (i : Input sel) (protectedRows : Option Parts) : Option Bytes := do
  let parts ← protectedRows
  guard (roots.length = 5 ∧ parts.roots = roots.map word)
  let n ← native p P sel u roots i
  let b ← context p P sel roots i.claim n
  let y ← FriVector.early p.hash.b3 (2^gold P) b i.early
  let f := frame p sel roots parts n y
  guard (f.Fits .padded (raw p))
  return GoldProtocol.emit .padded (raw p) f

private theorem frame_eq (v : Parts) (n : GoldEnvelope.Native sel) (out : GoldFriBuild.Output) :
    frame p sel roots v n (FriVector.ofOutput (2^gold P) out) =
      GoldEnvelope.assemble p P sel roots v n out := by
  unfold frame GoldEnvelope.assemble
  rw [FriVector.bytes_eq]

private theorem guard_eq (f : GoldProtocol.Frame) (raw : Bytes) :
    @guard Option _ (f.Fits .padded raw) (Classical.propDecidable _) =
      guard (f.Fits .padded raw) := by
  exact congrArg (@guard Option _ (f.Fits .padded raw)) (Subsingleton.elim ..)

theorem render_eq (cap : rows P ≤ 2^15) (nz : (layout P).shift sel ≠ 0)
    (fit : GoldEnvelope.Fits P sel u o) (v : Option Parts) :
    render p P sel u roots (input P sel o) v = GoldEnvelope.render p P sel u roots o v := by
  unfold render GoldEnvelope.render GoldEnvelope.context GoldEnvelope.commitment
  simp only [native_eq p P sel u roots o cap nz fit]
  cases n : GoldEnvelope.native p P sel u roots o.1 with
  | none => rfl
  | some packet =>
    simp only [context,input,Option.bind_eq_bind,Option.bind_some,
      FriVector.early_eq _ _ fit.early,Option.bind_map,Function.comp_def,
      frame_eq,AdaptiveScaled.head]
    apply congrArg (Option.bind _)
    funext parts
    apply congrArg (Option.bind _)
    funext _
    apply congrArg (Option.bind _)
    funext ctx
    apply congrArg (Option.bind _)
    funext out
    let f := GoldEnvelope.assemble p P sel roots parts packet out
    exact congrArg (fun m : Option Unit => m.bind fun _ =>
      some (GoldProtocol.emit .padded (raw p) f)) (guard_eq f (raw p)).symm

def earlyDraw (hash : GoldFri.Hash) (k : Nat) (ctx : Bytes) (a : Array E) :
    Option (ProtectedDraws.Stream E (k+1)) := do
  let out ← FriVector.early hash (2^k) ctx a
  if count : out.ids.length = 512 then
    if size : out.layers.challenges.length = k+1 then
      return ⟨out.layers.challenges,out.ids,size,count⟩
    else failure
  else failure

theorem earlyDraw_eq {k : Nat} {v : E → E} (hash : GoldFri.Hash) (ctx : Bytes)
    (fit : Composition.Fits (GoldFriBuild.domain (2^k)) (2*2^k-1) v) :
    earlyDraw hash k ctx (FriVector.earlyTable (2^k) v) =
      ProtectedDraws.goldDraw hash k ctx v := by
  unfold earlyDraw ProtectedDraws.goldDraw
  rw [FriVector.early_eq hash ctx fit]
  split
  · rename_i fail; rw [fail]; rfl
  · rename_i out ok
    have ⟨length,count⟩ := GoldFriBuild.dimensions ok
    simp only [Nat.log2_two_pow] at length
    simp [ok,FriVector.ofOutput,FriVector.challenges,length,count]

theorem lateDraw_eq (cap : rows P ≤ 2^15) (nz : (layout P).shift sel ≠ 0)
    (fit : GoldEnvelope.Fits P sel u o) :
    let i := input P sel o
    (do
      let d ← table p P sel u roots i.claim
      FriVector.late p.hash p.fuel sel (start p P roots) d (height P)
        (generator sel (GoldRequest.active P+2049)) ((layout P).shift sel) i.claim.1 i.late) =
      ProtectedDraws.nativeDraw p P sel u roots (AdaptiveScaled.head o.1.1) o.1.2.1 := by
  have cert := ProtectedDraws.Profile.cert P sel cap
  rw [Nat.pow_succ'] at cert
  simp only [input,ProtectedDraws.nativeDraw,FriVector.late_eq _ _ _ _ _ cert nz fit.late]

#print axioms earlyDraw_eq
#print axioms lateDraw_eq
#print axioms render_eq
end No.FriEnvelope
