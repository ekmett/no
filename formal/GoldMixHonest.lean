import GoldHonestBatch
import GoldFriRead
import ProtectedSetup
import GoldMix

/- The honest prover interpolates each column in the base field. The
   verifier checks the sampled equations in the cubic field. Relate
   these operations before using either authentication or FRI. -/
namespace No.GoldMixHonest
open Encoding
open GoldCubic (E embed)
open Goldilocks (F encoding)
open EarlyGeometry (depth)
open GoldMix (Spec)
open GoldMerkle (point enc)
open ProtectedBatch (goldPoint)
open GoldRate (Axis)

abbrev Trace := F → EarlyRows.Column Axis → F
def planAt (reserve : Nat) (s : Spec) (ws : List E) : EarlyMixedView.Plan F E Axis :=
  ⟨encoding,ProtectedSetup.inclusion,s,reserve,GoldRate.columns,GoldRate.rules,ws⟩

def vectorAt (reserve : Nat) (s : Spec) (ws : List E) (t : Trace) (M : E → E) :=
  let p := planAt reserve s ws
  MaskedView.mix p.xs M (p.weighted t)

abbrev plan := planAt 2048
abbrev vector := vectorAt 2048

def bits (w : Nat) (t : Trace) (i : Nat) : GoldTables.First :=
  fun b => t (goldPoint w i) (.bit b)

def helpers (w : Nat) (t : Trace) (i : Nat) : GoldTables.Last :=
  let u := t (goldPoint w i)
  ProtectedBatch.helpers (fun a => u (.late a)) (fun a j => u (.acc a j))

def mask (w : Nat) (M : E → E) (i : Nat) := M (point w i)

private theorem sub (a b : F) : embed (a-b) = embed a - embed b := by
  have aux := GoldCubic.embed_add (a-b) b
  rw [show a-b+b=a by grind] at aux
  grind

private theorem div (a b : F) : embed (a/b) = embed a / embed b := by
  rw [Lean.Grind.Field.div_eq_mul_inv,← GoldCubic.embed_mul,GoldExtend.embed_inv,
    Lean.Grind.Field.div_eq_mul_inv]

private theorem fft (k : Nat) (h : F) (v : Nat → F) (i : Nat) :
    embed (FFT.fft k h v i) = FFT.fft k (embed h) (fun j => embed (v j)) i := by
  induction k generalizing h v i with
  | zero => rfl
  | succ k ih =>
    rw [FFT.fft,FFT.fft]
    split <;> simp only [sub,← GoldCubic.embed_add,← GoldCubic.embed_mul,GoldCubic.embed_pow,ih]

private theorem count (n : Nat) : embed (Opening.count n) = Opening.count n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Opening.count,← GoldCubic.embed_add,ih]; rfl

private theorem horner_eq (n : Nat) (v : Nat → F) (x : F) :
    embed (horner n v x) = horner n (fun i => embed (v i)) (embed x) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [horner,horner,← GoldCubic.embed_add,← GoldCubic.embed_mul,ih]

private theorem poly (k : Nat) (h : F) (v : Nat → F) (x : F) :
    embed (FFT.polynomial k h v x) =
      FFT.polynomial k (embed h) (fun i => embed (v i)) (embed x) := by
  simp only [FFT.polynomial,horner_eq,FFT.coefficients,div,count,fft]
  rfl

private theorem group (u : Nat → F) (i n : Nat) :
    embed (PayloadBits.group u i n) = PayloadBits.group (fun j => embed (u j)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [PayloadBits.group,← GoldCubic.embed_add,ih]

private theorem residual (s : Spec) (w k : Nat) (x : F) (u v : EarlyRows.Column Axis → F)
    (r : EarlyRows.Rule Axis) :
    embed (EarlyMasked.residual encoding s k (EarlyGeometry.h encoding w) r x u v) =
      EarlyMasked.residual enc s k (EarlyGeometry.h enc w) r (embed x)
        (fun i => embed (u i)) (fun i => embed (v i)) := by
  have zero : embed 0 = 0 := rfl
  have one : embed 1 = 1 := rfl
  have cast (n : Nat) : embed (encoding.cast n) = enc.cast n := rfl
  cases r <;> simp only [EarlyMasked.residual,EarlyRows.active,EarlyRows.weight,
    EarlyRows.adjust,EarlyRows.chunk,CarryBits.correction,CarryBits.bias,
    CarryBits.endpoint,CarryBits.internal,CarryBits.weight,sub,← GoldCubic.embed_add,
    ← GoldCubic.embed_mul,poly,group,apply_ite embed,zero,one,cast,GoldExtend.embed_h] <;> rfl

-- Preserve the order of the 35 pairs of column values and the 59
-- residuals. Local bit equations contribute only their plain quotient.
private theorem payload (reserve : Nat) (s : Spec) (ws : List E) (x : F)
    (u v : EarlyRows.Column Axis → F) :
    let w := GoldMix.width reserve s
    let k := depth w
    let r := EarlyMasked.residual enc s k (EarlyGeometry.h enc w)
    let a := fun i => embed (u i)
    let b := fun i => embed (v i)
    (planAt reserve s ws).payload x u v =
      ((GoldMix.values ((embed x)^(2^k : Nat)) a (fun j => r j (embed x) a b)).zip ws).foldl
        (fun z pair => z + pair.2*pair.1) 0 := by
  intro w k r a b
  unfold EarlyMixedView.Plan.payload GoldMix.values
  dsimp only [planAt,ProtectedSetup.inclusion]
  apply congrArg (fun xs : List E => (xs.zip ws).foldl (fun z pair => z+pair.2*pair.1) (0:E))
  rw [List.map_append,List.map_flatMap,List.map_flatMap]
  have app {a b c d : List E} (x : a = b) (y : c = d) : a ++ c = b ++ d := by rw [x,y]
  refine app ?_ ?_
  · apply congrArg (fun f => GoldRate.columns.flatMap f)
    funext j
    simp only [List.map_cons,List.map_nil,← GoldCubic.embed_mul,GoldCubic.embed_pow]
    rfl
  · apply congrArg (fun f => GoldRate.rules.flatMap f)
    funext j
    dsimp only
    split <;> simp only [List.map_cons,List.map_nil,Lean.Grind.Field.div_eq_mul_inv,
      ← GoldCubic.embed_mul,GoldCubic.embed_pow,GoldExtend.embed_inv,sub,
      EarlyMixedView.Plan.R,residual] <;> rfl

private theorem joined (w : Nat) (t : Trace) (i : Nat) :
    GoldMix.join (bits w t i) (helpers w t i) = fun c => embed (t (goldPoint w i) c) := by
  funext c
  rw [helpers,ProtectedBatch.helpers_eq]
  cases c <;> rfl

private theorem add_mask (xs : List (E × E)) (m : E) :
    xs.foldl (fun z pair => z + pair.2 * pair.1) m =
      m + xs.foldl (fun z pair => z + pair.2 * pair.1) 0 := by
  induction xs generalizing m with
  | nil => simp; grind
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,ih (0 + x.2*x.1)]
    grind

private theorem next (w : Nat) (fit : depth w ≤ 30) (i : Nat) :
    goldPoint w (GoldMerkle.rotate (depth w) i) =
      EarlyGeometry.g encoding w * goldPoint w i := by
  have inj {a b : F} (eq : embed a = embed b) : a = b := congrArg GoldCubic.E.c0 eq
  apply inj
  rw [ProtectedBatch.embedded,GoldMerkle.next w fit,← GoldCubic.embed_mul,ProtectedBatch.embedded]
  simp only [EarlyGeometry.g,EarlyGeometry.outer,enc,GoldCubic.encoding,GoldCubic.embed_pow]

private theorem on_grid {w : Nat} (fit : depth w ≤ 30) (i : Nat)
    (hi : i < 2^(depth w+2)) : goldPoint w i ∈ EarlyRows.points encoding w := by
  have total : 2*(2*2^depth w) = 2^(depth w+2) := by rw [Nat.pow_succ',Nat.pow_succ']
  rw [EarlyRows.points,EarlyGeometry.pairs,← Coset.opposite _ (EarlyGeometry.half encoding w fit),total]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

-- One step of the actual composition check, including the cyclic
-- successor row and the additive cubic mask at the unrotated point.
theorem equationAt (reserve : Nat) (s : Spec) (ws : List E) (t : Trace) (M : E → E)
    (i : Nat) (fit : depth (GoldMix.width reserve s) ≤ 30)
    (hi : i < 2^(depth (GoldMix.width reserve s)+2)) :
    let w := GoldMix.width reserve s
    let j := GoldMerkle.rotate (depth w) i
    GoldMix.mix w s ws i (point w i) (bits w t i) (helpers w t i)
      (bits w t j) (helpers w t j) (mask w M i) = vectorAt reserve s ws t M (point w i) := by
  intro w j
  let x := goldPoint w i
  let a := planAt reserve s ws
  have room : max s.bytes 231 ≤ 2^depth w := by
    have := EarlyGeometry.padded w
    unfold w GoldMix.width EarlyMasked.width at *
    omega
  have mem : point w i ∈ a.xs := List.mem_map.mpr
    ⟨goldPoint w i,on_grid fit i hi,ProtectedBatch.embedded w i⟩
  have same := a.payload_eq t x
  change _ = Batch.sum (fun _ => 0) (a.weighted t) (embed x) at same
  rw [show embed x = point w i from ProtectedBatch.embedded w i] at same
  rw [GoldMix.agree fit s ws room i hi]
  change _ = MaskedView.mix a.xs M (a.weighted t) (point w i)
  rw [MaskedView.mix,if_pos mem,MaskedMix.sum_eq]
  dsimp only
  rw [← same]
  unfold GoldMix.direct GoldMix.mixAt
  dsimp only
  rw [joined,joined,show j = GoldMerkle.rotate (depth w) i from rfl,next w fit,
    GoldMix.evaluate_eq,add_mask]
  rw [show a = planAt reserve s ws from rfl,payload]
  simp only [mask,x,ProtectedBatch.embedded]
  rfl

theorem equation (s : Spec) (ws : List E) (t : Trace) (M : E → E)
    (i : Nat) (fit : depth (GoldMix.width 2048 s) ≤ 30)
    (hi : i < 2^(depth (GoldMix.width 2048 s)+2)) :
    let w := GoldMix.width 2048 s
    let j := GoldMerkle.rotate (depth w) i
    GoldMix.mix w s ws i (point w i) (bits w t i) (helpers w t i)
      (bits w t j) (helpers w t j) (mask w M i) = vector s ws t M (point w i) :=
  equationAt 2048 s ws t M i fit hi

open Merkle.Batch (paired paired_range)
open GoldFriBuild (build Output)

variable {w : Nat} {out : Output} {ctx body tail : Bytes} {hash : NativeFri.Suite}

private theorem signed {V : E → E} {pkt : GoldFri.Packet}
    (built : build hash.b3 (2^depth w) ctx V = some out)
    (read : GoldFri.readChecked hash.b3 (2^depth w) ctx body = some (pkt,tail))
    (auth : CheckedPaths.Auth out.ids (GoldFri.generator ((2^depth w).log2+1))
      GoldFri.shift out.t pkt.opened) :
    ∀ i ∈ paired (depth w+1) out.ids, pkt.mixed.lookup i = some (V (point w i)) := by
  obtain ⟨_,_,_,_,_,_,checked⟩ := GoldFri.extracted read
  have dep := (GoldFri.replayed checked).2.2.2.2.2.1
  rw [Nat.log2_two_pow] at dep auth
  intro i hi
  have inside : point w i ∈ GoldFriBuild.domain (2^depth w) := by
    rw [GoldFriBuild.domain,Nat.log2_two_pow,GoldFri.generator_eq]
    apply List.mem_map.mpr
    refine ⟨i,List.mem_range.mpr ?_,rfl⟩
    have lt := paired_range _ _ _ hi
    rw [Nat.pow_succ',Nat.pow_succ'] at lt
    omega
  have value := auth.read (i:=i) (by rwa [dep])
  rw [GoldFri.generator_eq] at value
  change CheckedPaths.cell i pkt.opened = some (Sampling.values out.t (point w i)) at value
  rw [(GoldFriBuild.honest built).1 _ inside] at value
  unfold GoldFri.Packet.mixed
  cases h : pkt.opened with
  | last => simp [h,CheckedPaths.depth] at dep
  | step => rw [h] at value; exact value

variable {roots : GoldTables.Roots} {s : Spec} {ws : List E} {t : Trace}
    {M : E → E} {late : Bytes}

-- Successful weight and fold samplers determine all 177 weights and
-- the ordered queries. The remaining batches consume the suffix.
theorem acceptedAt (reserve : Nat) (proper : NativeMerkle.Proper hash) (length : late.length = 32)
    (room : GoldMix.width reserve s < 2^18) (has : roots.mask.isSome = decide (0 < reserve))
    (salt : roots.saltNonce.isSome = decide (0 < reserve))
    (weights : GoldMix.weights hash.b3 late roots = some ws)
    (built : build hash.b3 (2^depth (GoldMix.width reserve s))
      (GoldMix.context hash.b3 late roots) (vectorAt reserve s ws t M) = some out)
    (rows : let w := GoldMix.width reserve s
      GoldHonestBatch.Gold hash roots (depth w) out.ids body (bits w t) (helpers w t) (mask w M)) :
    ∃ pkt, GoldMix.readChecked hash.b3 reserve s late roots
      (GoldFriRead.stream hash.b3 (2^depth (GoldMix.width reserve s)) out ++ body) = some pkt := by
  let w := GoldMix.width reserve s
  let ctx := GoldMix.context hash.b3 late roots
  have fit : depth w ≤ 30 := (EarlyGeometry.fits w).mpr (by unfold w; omega)
  obtain ⟨fri,read,header,auth⟩ := GoldFriRead.decode (by rw [Nat.log2_two_pow]; exact fit) built body
  have mixed := signed (w:=w) (hash:=hash) built read auth
  have draws : fri.draws = out.ids := congrArg GoldFri.Header.draws header
  obtain ⟨first,last,blind,b,c,hr,hs,ht,hf,hl,hm⟩ := rows
  let pkt : GoldTables.Packet := ⟨fri,first,last,blind⟩
  have opened : GoldTables.readChecked hash.b3 (2^depth w) ctx roots
      (GoldFriRead.stream hash.b3 (2^depth w) out ++ body) = some pkt := by
    simp only [GoldTables.readChecked,ctx,w,read,Nat.log2_two_pow,draws,
      hr,hs,ht,Option.bind_eq_bind,Option.bind_some,has,salt]
    simp [guard,pkt]
  have check : pkt.check w roots (GoldMix.mix w s ws) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    change i ∈ paired (depth w+1) fri.draws at hi
    rw [draws] at hi
    have low : i ∈ GoldMerkle.indices (depth w) out.ids := List.mem_append_left _ hi
    have high : GoldMerkle.rotate (depth w) i ∈ GoldMerkle.indices (depth w) out.ids :=
      List.mem_append_right _ (List.mem_map_of_mem hi)
    have eq := equationAt reserve s ws t M i fit (paired_range _ _ _ hi)
    simp only [pkt,GoldTables.Packet.atRow,GoldTables.Packet.cell,hf _ low,hl _ low,
      hf _ high,hl _ high,hm _ hi,Option.bind_eq_bind,Option.bind_some]
    simp [mixed i hi]
    exact eq.symm
  have prepared : GoldMix.prepare hash.b3 reserve s late roots =
      some (ctx,GoldMix.mix w s ws) := by
    simp only [GoldMix.prepare,guard,length,room,has,ctx,GoldMix.context,
      proper,weights]
    simp [GoldMix.mix,w]
  exact ⟨pkt,by simp [GoldMix.readChecked,guard,prepared,opened,check,w,ctx]⟩

theorem accepted (proper : NativeMerkle.Proper hash) (length : late.length = 32)
    (room : GoldMix.width 2048 s < 2^18) (has : roots.mask.isSome = true)
    (salt : roots.saltNonce.isSome = true)
    (weights : GoldMix.weights hash.b3 late roots = some ws)
    (built : build hash.b3 (2^depth (GoldMix.width 2048 s))
      (GoldMix.context hash.b3 late roots) (vector s ws t M) = some out)
    (rows : let w := GoldMix.width 2048 s
      GoldHonestBatch.Gold hash roots (depth w) out.ids body (bits w t) (helpers w t) (mask w M)) :
    ∃ pkt, GoldMix.readChecked hash.b3 2048 s late roots
      (GoldFriRead.stream hash.b3 (2^depth (GoldMix.width 2048 s)) out ++ body) = some pkt :=
  acceptedAt 2048 proper length room has salt weights built rows

#print axioms equationAt
#print axioms acceptedAt
#print axioms equation
#print axioms accepted
end No.GoldMixHonest
