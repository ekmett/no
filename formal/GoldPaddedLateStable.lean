import GoldPaddedNativeStable
import GoldPaddedStable
import GoldPlainLateStable
import GoldPaddedScope

/- A change to one cubic input cannot alter the prefix from the
   selector through the native FRI path and its context. The two
   helper roots also use the same columns and fixed private draws. -/
namespace No.GoldPaddedLateStable
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open NativeProjection (Selection)
open GoldPaddedTape (Prior)
open SingleRelease (Source)
open LinkedComplete (Field)
open GoldPaddedScope (ctx first key late selected point)
open GoldRoleSeparation (Issued tag tags)

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
    (f : (s : Selection) → List (Field s)) (tail : List Goldilocks.F)
    (sel : Selection) (u : Field sel) (spec : GoldMix.Spec)

def stage (x : Tape) :=
  let n := late src words prior f sel x
  GoldPaddedWriter.fold (ctx src prior x) P (first src words prior x) n u (n.table.claim u)

def early (x : Tape) :=
  GoldPaddedWriter.early (ctx src prior x) P sel prior (first src words prior x) spec tail

def roots (x : Tape) :=
  GoldPaddedWriter.roots (first src words prior x) (late src words prior f sel x)
    (early src words prior tail sel spec x)

def keys (x : Tape) := GoldEnvelope.keys (ctx src prior x) (roots src words prior f tail sel spec x)

def Reached (x : Tape) (digest : Bytes) : Prop :=
  selected src words prior sel x ∧ point src words prior f sel x = some u ∧
  (stage src words prior f sel u x).ok = true ∧
  GoldPaddedMix.spec P sel u ((late src words prior f sel x).table.claim u) = some spec ∧
  (stage src words prior f sel u x).context = some digest

variable {x y : Tape} {m digest : Bytes}

theorem length (hit : Reached src words prior f sel u spec x digest) : digest.length = 32 := by
  obtain ⟨_,_,_,_,read⟩ := hit
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  change GoldPlainStable.checked32 _ _ = some digest at read
  unfold GoldPlainStable.checked32 at read
  obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp read
  cases done
  simpa [guard] using valid

variable (role : Issued .early m) (same : NativeRaw.Agree (hashes x) (hashes y) .blake m 0)
include role same

open PrimeField (Residue Modulus)
open ProtectedSuite.Agrees (fri)
open GoldPlainLateStable (preserve fixed mix query)
open FriVector (play)

private theorem played (M : Modulus) (fuel : Nat) (h : HonestFri.Hashes (Residue M))
    (k : Nat) (g s : Residue M) (msg : Bytes) (a : Array (Residue M)) (prior : fri msg) :
    let go := fun t => play h (fun z => (NativeFri.challenge (hashes t) fuel M z).toOption)
      (CausalFri.emit M) k g s msg a
    go x = go y ∧ ∀ v seed, go y = some (v,seed) → fri seed := by
  induction k generalizing g s msg a with
  | zero => exact ⟨rfl,fun _ _ eq => by cases eq; exact prior⟩
  | succ k ih =>
    let root := HonestFri.root (h.scalar (k+2)) (FriVector.lookup a) (k+2)
    have kept : fri (msg ++ root) := prior.trans (List.prefix_append ..)
    have eq := NativeFri.challenge_eq (fixed role same _ kept) fuel M
    dsimp only
    rw [play,play,eq]
    cases pick : NativeFri.challenge (hashes y) fuel M (msg ++ root) with
    | error => exact ⟨rfl,fun _ _ hit => by contradiction⟩
    | ok b =>
      have extended : fri (msg ++ root ++ CausalFri.emit M b) := kept.trans (List.prefix_append ..)
      obtain ⟨rest,tagged⟩ := ih (g*g) (s*s) _ (FriVector.next (k+1) g s b a) extended
      simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some] at rest ⊢
      rw [rest]
      refine ⟨rfl,?_⟩
      intro v seed hit
      obtain ⟨⟨_,_⟩,run,done⟩ := Option.bind_eq_some_iff.mp hit
      cases done
      exact tagged _ _ run

private theorem tape_eq (fuel : Nat) (pin table : Bytes) (l : Nat)
    (g s : Field sel) (claim : Air.Row (Field sel)) (a : Array (Field sel)) :
    FriVector.late (hashes x) fuel sel pin table l g s claim a =
      FriVector.late (hashes y) fuel sel pin table l g s claim a := by
  let msg := NativeFri.start sel.field pin (GoldLateHonest.header table l) s claim
  have starts : fri msg := by
    unfold msg NativeFri.start
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  unfold FriVector.late
  let h := GoldLateHonest.scheme (hashes y) sel.field pin table l
  obtain ⟨eq,tagged⟩ := played role same sel.field fuel h (l+1) g s msg a starts
  dsimp only at eq ⊢
  rw [GoldPlainStable.scheme _ _ _ _ (.inr role) same,eq]
  apply Option.bind_congr
  rintro ⟨v,seed⟩ hit
  have tail : fri (seed ++ CausalFri.emit sel.field v.final) :=
    (tagged _ _ hit).trans (List.prefix_append ..)
  dsimp only
  rw [fixed role same _ tail]

open GoldPaddedStable (first_eq late_eq)

theorem early_eq :
    early src words prior tail sel spec x = early src words prior tail sel spec y := by
  simp only [early,GoldPaddedWriter.early,first_eq src words prior (.inr role) same,
    GoldPaddedStable.root src prior sel _ _ (.inr role) same]

theorem roots_eq :
    roots src words prior f tail sel spec x = roots src words prior f tail sel spec y := by
  rw [roots,roots,first_eq src words prior (.inr role) same,
    late_eq src words prior f sel (.inr role) same,early_eq src words prior tail sel spec role same]

theorem keys_eq :
    keys src words prior f tail sel spec x = keys src words prior f tail sel spec y := by
  rw [keys,keys,roots_eq src words prior f tail sel spec role same]
  rfl

theorem point_eq :
    point src words prior f sel x = point src words prior f sel y := by
  let draw := fun t =>
    (GoldPaddedScope.table src words prior f sel t).bind
      (ProtectedPrefix.draw (ctx src prior t) P sel (key src words prior t))
  change draw x = draw y
  unfold draw
  rw [GoldPaddedStable.key_eq src words prior (.inr role) same,
    GoldPaddedStable.table_eq src words prior f sel (.inr role) same]
  apply Option.bind_congr
  intro base _
  simp only [ProtectedPrefix.draw,ctx,GoldPaddedWriter.context,GoldPlainLateStable.outside role same]

private theorem phase (rs : SaltedBatch.Schedule.Roots)
    (pin : ProtectedDraws.start (ctx src prior x) P rs =
      ProtectedDraws.start (ctx src prior y) P rs)
    (a : FriEnvelope.Input sel) (d : Bytes) :
    GoldPaddedFolds.phase (ctx src prior x) P sel u rs a d =
      GoldPaddedFolds.phase (ctx src prior y) P sel u rs a d := by
  rw [GoldPaddedFolds.phase_eq,GoldPaddedFolds.phase_eq]
  simp only [FriEnvelope.lateTape,FriEnvelope.nativeAfter,pin]
  simp only [ctx,GoldPaddedWriter.context,FriVector.native,FriVector.nativeBody,
    GoldPlainStable.scheme _ _ _ _ (.inr role) same,query role same,mix role same,
    tape_eq sel role same]

-- The path digest uses the entire native FRI message. The second
-- digest binds the outside claims, public shape and corrected replies.
private theorem late_context (pin : Bytes) (n : GoldEnvelope.Native sel)
    (a : AdaptiveScaled.Head (Field sel)) :
    let use := fun t => GoldRotatedLate.context (hashes t) pin (GoldRequest.active P)
      (GoldRequest.spares P) (GoldRequest.scalarBytes P) (2^ProtectedPrefix.gold P)
      n.packet P sel n.transcript a.2
    use x = use y := by
  dsimp only
  unfold GoldRotatedLate.context
  apply Option.bind_congr
  intro req _
  dsimp only
  have same_d :
      GoldPlainStable.checked32 (hashes x) (GoldRotatedLate.drawMessage pin n.transcript ++
        tag "No/gold/late-draw/v3") =
      GoldPlainStable.checked32 (hashes y) (GoldRotatedLate.drawMessage pin n.transcript ++
        tag "No/gold/late-draw/v3") := by
    rw [GoldPlainStable.checked32,GoldPlainStable.checked32,
      ProtectedSuite.Agrees.draw_message_of (fixed role same)]
  apply congr (congrArg Option.bind same_d)
  funext d
  change GoldPlainStable.checked32 (hashes x) _ = GoldPlainStable.checked32 (hashes y) _
  unfold GoldPlainStable.checked32
  apply congrArg (fun z : Bytes => (do guard (z.length = 32); return z : Option Bytes))
  apply preserve role same "No/gold/late-commitment/v3" (by unfold tags; decide)
  simp only [List.append_assoc]
  exact List.prefix_append _ _

theorem stage_eq : stage src words prior f sel u x = stage src words prior f sel u y := by
  let rs := GoldPaddedNativeStable.roots src words prior f sel
  let a := GoldPaddedNativeStable.claim src words prior f sel u
  let ws := GoldPaddedNativeStable.weights src words prior f sel u
  let d := GoldPaddedNativeStable.digest src words prior f sel u
  let i (t : Tape) : FriEnvelope.Input sel :=
    let n := late src words prior f sel t
    let weights := (ws t).getD ⟨List.replicate 25 0,List.length_replicate⟩
    ⟨a t,GoldPaddedMix.vectorAt P sel u n.table (a t) weights.val,#[]⟩
  let part (t : Tape) :=
    (d t).bind (GoldPaddedFolds.phase (ctx src prior t) P sel u (rs t) (i t))
  let commit (t : Tape) := FriEnvelope.commitment (ctx src prior t) P sel (rs t) (a t)
  let result (t : Tape) : GoldPaddedVector.Start P sel :=
    let packet := (part t).bind Prod.snd
    ⟨ProtectedDraws.Stream.ofOption ((part t).map Prod.fst),ws t,packet,packet.bind (commit t)⟩
  change result x = result y
  have h := late_eq src words prior f sel (.inr role) same
  have hr : rs x = rs y := by
    simp only [rs,GoldPaddedNativeStable.roots,h,first_eq src words prior (.inr role) same]
  have ha : a x = a y := by simp only [a,GoldPaddedNativeStable.claim,h]
  have hw : ws x = ws y := GoldPaddedNativeStable.weights_eq src words prior f sel u role same
  have hd : d x = d y := GoldPaddedNativeStable.digest_eq src words prior f sel u (.inr role) same
  have hi : i x = i y := by simp only [i,h,ha,hw]
  have pin : ProtectedDraws.start (ctx src prior x) P (rs x) =
      ProtectedDraws.start (ctx src prior y) P (rs y) :=
    GoldPaddedStable.key_eq src words prior (.inr role) same
  have hc : commit x = commit y := by
    funext n
    unfold commit FriEnvelope.commitment
    rw [pin,ha]
    exact late_context (P:=P) sel role same _ _ _
  rw [hr] at pin
  have hp : part x = part y := by
    unfold part
    rw [hd,hr,hi]
    apply Option.bind_congr
    exact fun b _ => phase src prior sel u role same _ pin _ b
  simp only [result,hp,hw,hc]

theorem transfer (hit : Reached src words prior f sel u spec x digest) :
    Reached src words prior f sel u spec y digest := by
  unfold Reached at hit
  rw [GoldPaddedStable.selected src words prior sel (.inr role) same,
    point_eq src words prior f sel role same,stage_eq src words prior f sel u role same,
    late_eq src words prior f sel (.inr role) same] at hit
  exact hit

#print axioms length
#print axioms keys_eq
#print axioms stage_eq
#print axioms transfer
end No.GoldPaddedLateStable
