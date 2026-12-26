import GoldPaddedStable

/- A later native fold or early sampler can change its own reply
   without changing the pre-FRI weights. The three earlier roots
   and all hash inputs used to sample the 25 weights are preserved. -/
namespace No.GoldPaddedNativeStable
open GoldPaddedScope
open NativeWorld (Tape hashes)
open LinkedComplete (Field)
open NativeProjection (Selection)
open SingleRelease (Source)
open GoldPaddedTape (Prior)
open ProtectedPrefix (height rows layout)
open GoldRoleSeparation (tag tags Issued)
open Encoding (Bytes)

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
  (f : (s : Selection) → List (Field s)) (sel : Selection) (u : Field sel)

def roots (x : Tape) : SaltedBatch.Schedule.Roots :=
  let n := late src words prior f sel x
  [(first src words prior x).root,n.trace,n.aux]

def claim (x : Tape) := (late src words prior f sel x).table.claim u

def digest (x : Tape) :=
  ProtectedDraws.table (ctx src prior x) P sel u (roots src words prior f sel x)
    (claim src words prior f sel u x)

def weights (x : Tape) :=
  ProtectedWeights.native (ctx src prior x) P sel u (roots src words prior f sel x)
    (claim src words prior f sel u x)

abbrev Later (m : Bytes) := Issued .early m ∨ tag "No/fri/radix2/half/v4" <+: m

variable {x y : Tape} {m : Bytes}
    (role : GoldPlainStable.Sampler m)
    (later : Later m)
    (same : NativeRaw.Agree (hashes x) (hashes y) .blake m 0)

private def safe (s : String) :=
  ∀ a ∈ tag "No/fri/radix2/half/v4" :: tags .early, ¬ tag s <+: a ∧ ¬ a <+: tag s

include later same in
private theorem fixed (s : String) (valid : safe s) {msg : Bytes}
    (starts : tag s <+: msg) (n : Nat) : (hashes x).b3 msg n = (hashes y).b3 msg n := by
  have startsWith : ∃ a ∈ tag "No/fri/radix2/half/v4" :: tags .early, a <+: m := by
    rcases later with early | fold
    · obtain ⟨a,mem,pre⟩ := early.starts
      exact ⟨a,List.mem_cons_of_mem _ mem,pre⟩
    · exact ⟨_,List.mem_cons_self,fold⟩
  obtain ⟨a,mem,pre⟩ := startsWith
  apply same .blake msg n
  left
  intro eq
  obtain rfl := (Prod.mk.inj eq).2
  exact (List.prefix_or_prefix_of_prefix starts pre).elim (valid a mem).1 (valid a mem).2

include later same in
private theorem mix (fuel : Nat) (pin : Bytes) (head : NativeFri.Public)
    (z : Field sel) (a : Air.Row (Field sel)) :
    NativeFri.mix (hashes x) fuel sel.field pin head z a =
      NativeFri.mix (hashes y) fuel sel.field pin head z a := by
  unfold NativeFri.mix
  dsimp only
  apply congrArg (fun f => (List.range 15).mapM f)
  funext i
  apply NativeFri.challenge_eq
  apply fixed later same "No/quotient/mix/v2" (by unfold safe tags; decide)
  simp only [List.append_assoc]
  exact List.prefix_append ..

include later same in
private theorem extra (fuel : Nat) (msg : Bytes)
    (starts : tag "No/gold/rotated-columns/v3" <+: msg) :
    GoldRotatedLate.extraWeights (hashes x) fuel sel.field msg =
      GoldRotatedLate.extraWeights (hashes y) fuel sel.field msg := by
  have eq (i j : UInt8) :
      NativeFri.challenge (hashes x) fuel sel.field (msg ++ [i,j]) =
        NativeFri.challenge (hashes y) fuel sel.field (msg ++ [i,j]) :=
    NativeFri.challenge_eq (fixed later same "No/gold/rotated-columns/v3"
      (by unfold safe tags; decide) (starts.trans (List.prefix_append ..))) _ _
  simp only [GoldRotatedLate.extraWeights,eq]

include later same in
private theorem quotient (a : AdaptiveScaled.Head (Field sel)) (d : Bytes) :
    ProtectedWeights.quotient (ctx src prior x) P sel u a d =
      ProtectedWeights.quotient (ctx src prior y) P sel u a d := by
  unfold ProtectedWeights.quotient GoldLate.quotientWeight
  apply congrArg Except.toOption
  apply NativeFri.challenge_eq
  apply fixed later same "No/audit/masked-quotient/v1" (by unfold safe tags; decide)
  simp only [List.append_assoc]
  exact List.prefix_append ..

theorem rotated (b : Bytes) (r : Field sel) (a : AdaptiveScaled.Head (Field sel)) :
    tag "No/gold/rotated-columns/v3" <+: GoldRotatedLate.message b u r a.1 a.2 := by
  simp only [GoldRotatedLate.message,List.append_assoc]
  exact List.prefix_append ..

theorem message_size (b : Bytes) (r : Field sel) (a : AdaptiveScaled.Head (Field sel))
    (len : b.length = 32) : (GoldRotatedLate.message b u r a.1 a.2).length = 378 := by
  let c := @NativeAddress.cell sel.field
  change (tag "No/gold/rotated-columns/v3" ++ b ++ c u ++ c r ++ NativeAddress.row a.1 ++
    (c (a.2 .x) ++ (c (a.2 .y) ++ (c (a.2 .z) ++ [])))).length = 378
  simp only [c,NativeAddress.cell,NativeAddress.row_length,List.length_append,len,Encoding.little_length]
  rfl

include role same in
theorem digest_eq : digest src words prior f sel u x = digest src words prior f sel u y := by
  let a := claim src words prior f sel u x
  let r := GoldRotatedLate.rotation sel (4*rows P) ((layout P).shift sel)
  let msg := fun b => GoldRotatedLate.message b u r a.1 a.2
  let test (z : Tape) (b : Bytes) : Option Bytes := do
    let d := (hashes z).b3 (msg b) 32
    guard (d.length = 32)
    pure d
  change (table src words prior f sel x).bind (test x) = (table src words prior f sel y).bind (test y)
  rw [← GoldPaddedStable.table_eq src words prior f sel role same]
  cases hit : table src words prior f sel x with
  | none => rfl
  | some b =>
    have len := GoldPaddedStable.table_length src words prior f sel x hit
    have o : Issued .outer (msg b) := by
      refine ⟨tag "No/gold/rotated-columns/v3",by decide,rotated sel u b r a,?_⟩
      exact message_size sel u b r a len
    simp only [Option.bind_some,test,GoldPlainStable.outer role same o]

include role later same in
theorem stable : weights src words prior f sel u x = weights src words prior f sel u y := by
  let a := claim src words prior f sel u x
  let z := (layout P).shift sel
  let r := GoldRotatedLate.rotation sel (4*rows P) z
  let msg := fun b => GoldRotatedLate.message b u r a.1 a.2
  let pick (w : Tape) := do
    let b ← table src words prior f sel w
    let d ← digest src words prior f sel u w
    let ws ← (NativeFri.mix (hashes w) src.fuel sel.field (key src words prior w)
      (GoldLateHonest.header d (height P)) z a.1).toOption
    let more ← GoldRotatedLate.extraWeights (hashes w) src.fuel sel.field (msg b)
    let c ← ProtectedWeights.quotient (ctx src prior w) P sel u a d
    let all := c :: (ws ++ GoldRotatedLate.coefficients more)
    if h : all.length = 25 then some (⟨all,h⟩ : ProtectedWeights.Native sel) else none
  change pick x = pick y
  have further (b : Bytes) : GoldRotatedLate.extraWeights (hashes x) src.fuel sel.field (msg b) =
      GoldRotatedLate.extraWeights (hashes y) src.fuel sel.field (msg b) :=
    extra sel later same src.fuel _ (rotated sel u b r a)
  simp only [pick,GoldPaddedStable.table_eq src words prior f sel role same,
    GoldPaddedStable.key_eq src words prior role same,digest_eq src words prior f sel u role same,
    mix sel later same,further,
    quotient src prior sel u later same]

theorem weights_eq (early : Issued .early m)
    (eq : NativeRaw.Agree (hashes x) (hashes y) .blake m 0) :
    weights src words prior f sel u x = weights src words prior f sel u y :=
  stable src words prior f sel u (.inr early) (.inl early) eq

#print axioms digest_eq
#print axioms stable
#print axioms weights_eq
end No.GoldPaddedNativeStable
