import GoldPlainPrior
import GoldPlainHelpers

/- Compute the helper commitment once and use it for both XOF inputs.
   The scalar and two base tables share exactly the same ordered draws. -/
namespace No.GoldPlainEarlyWriter
open Encoding (Bytes)
open GoldCubic (E)
open GoldPlain (Data)
open GoldPlainPrior (Prior Valid)
open GoldPlainEarly (width trace Produced)
open GoldPlainMix (batch keys)
open GoldMixHonest (Trace bits helpers vectorAt)
open EarlyGeometry (depth)
open NativeProjection (Selection)
open LinkedComplete (Field)
open NativeFri (Suite)
open MerklePrefix (Pin)

private def finish (hash : Suite) (w : Nat) (late : Bytes) (first : Pin)
    (left : Nat → GoldTables.First) (right : Nat → GoldTables.Last)
    (mixed : List E → Array E) : Option (Pin × Bytes) := do
  let helper := GoldPlainMix.last hash w right
  let roots : GoldTables.Roots := ⟨first,helper,none,none⟩
  let ws ← GoldMix.weights hash.b3 late roots
  let ctx := GoldMix.context hash.b3 late roots
  let out ← FriVector.early hash.b3 (2^depth w) ctx (mixed ws)
  return (helper,FriVector.earlyBytes hash.b3 out ++
    (batch hash w GoldMerkle.early left out.ids ++ batch hash w GoldMerkle.late right out.ids))

variable {hash : Suite} {s : GoldMix.Spec} {late : Bytes} {t : Trace}

private theorem finish_eq (room : GoldMix.width 0 s < 2^18) (good : GoldPlainEarly.Valid s t)
    {first : Pin} {left : Nat → GoldTables.First} {right : Nat → GoldTables.Last}
    {mixed : List E → Array E}
    (root : (keys hash (GoldMix.width 0 s) t).first = first)
    (one : ∀ i, i < 2^(depth (GoldMix.width 0 s)+2) → left i = bits (GoldMix.width 0 s) t i)
    (two : ∀ i, i < 2^(depth (GoldMix.width 0 s)+2) → right i = helpers (GoldMix.width 0 s) t i)
    (mix : ∀ ws, mixed ws = FriVector.earlyTable (2^depth (GoldMix.width 0 s))
        (vectorAt 0 s ws t (fun _ => 0))) :
    let w := GoldMix.width 0 s
    let k := keys hash w t
    finish hash w late first left right mixed =
      ((GoldMix.weights hash.b3 late k).bind fun ws =>
        (GoldFriBuild.build hash.b3 (2^depth w) (GoldMix.context hash.b3 late k)
          (vectorAt 0 s ws t (fun _ => 0))).map fun out =>
            (k.last,GoldPlainMix.opening hash w t out)) := by
  intro w k
  have helper : GoldPlainMix.last hash w right = k.last :=
    GoldPlainPrior.pin_eq hash w GoldMerkle.late two
  have roots : GoldTables.Roots.mk first k.last none none = k := by
    rw [← root]; rfl
  unfold finish
  simp only [helper,roots]
  apply Option.bind_congr
  intro ws _
  rw [mix,FriVector.early_eq _ _ (GoldPlainEarly.fits room good ws)]
  generalize GoldFriBuild.build _ _ _ _ = r
  cases r with
  | none => rfl
  | some out =>
    have left_eq := GoldPlainPrior.opened_eq (depth w+2)
      (GoldPlainMix.digests hash w GoldMerkle.early) one (GoldMerkle.range _ out.ids)
    have right_eq := GoldPlainPrior.opened_eq (depth w+2)
      (GoldPlainMix.digests hash w GoldMerkle.late) two (GoldMerkle.range _ out.ids)
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,FriVector.bytes_eq,
      GoldPlainMix.opening,batch,show ∀ n, (FriVector.ofOutput n out).ids = out.ids from fun _ => rfl,
      left_eq,right_eq]
    rfl

def early (hash : Suite) (z : Prior) (spec : GoldMix.Spec) (late : Bytes) :
    Option (Pin × Bytes) := do
  let w := GoldMix.width 0 spec
  guard (w < 2^18)
  let right := GoldPlainHelpers.make z.bytes spec
  finish hash w late z.first z.bits right fun ws => GoldPlainHelpers.mixed spec ws z.bits right

variable {P : Record.Plan} {d : Data P} {z : Prior} {sel : Selection} {u : Field sel}
    {helper : Pin} {opening : Bytes}

theorem early_iff (valid : Valid hash d z) (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1) :
    early hash z (d.spec sel u) late = some (helper,opening) ↔
      Produced hash d sel u late helper.val opening := by
  let t := trace d sel u away
  let s := d.spec sel u
  have room := GoldPlainEarly.room d sel u
  obtain ⟨good,committed⟩ := GoldPlainEarly.columns hash d sel u away
  have root : (keys hash (GoldMix.width 0 s) t).first = z.first :=
    (congrArg GoldTables.Roots.first committed).trans valid.first.symm
  have one : ∀ i, i < 2^(depth (GoldMix.width 0 s)+2) →
      z.bits i = bits (GoldMix.width 0 s) t i := by
    change ∀ i, i < 2^(depth (width P)+2) → z.bits i = bits (width P) (trace d sel u away) i
    rw [GoldPlainEarly.trace_bits]
    exact valid.bits
  have two := GoldPlainHelpers.make_eq d sel u away
  have mix := fun ws => GoldPlainHelpers.mixed_eq ws room one two
  simp only [early,guard,if_pos room,Option.bind_eq_bind,Option.bind_some,pure,valid.bytes]
  rw [finish_eq room good root one two mix]
  constructor
  · intro hit
    obtain ⟨ws,weight,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨out,built,same⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨away,ws,out,weight,built,rfl,rfl⟩
  · rintro ⟨_,ws,out,weight,built,h,b⟩
    exact Option.bind_eq_some_iff.mpr ⟨ws,weight,Option.map_eq_some_iff.mpr
      ⟨out,built,Prod.ext (Subtype.ext h.symm) b.symm⟩⟩

theorem early_ok (hash : Suite) (d : Data P) (z : Prior) (sel : Selection)
    (u : Field sel) (late : Bytes) (valid : Valid hash d z)
    (issued : Produced hash d sel u late helper.val opening) :
    early hash z (d.spec sel u) late = some (helper,opening) :=
  (early_iff valid issued.choose).mpr issued

#print axioms early_iff
#print axioms early_ok
end No.GoldPlainEarlyWriter
