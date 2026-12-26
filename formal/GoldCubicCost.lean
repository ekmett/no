import GoldPlainLateStable
import GoldPlainStable
import GoldLocal
import GoldPlainComplete
import GoldMerkleRoles

/- A plain member reaches one weight vector and at most nineteen
   folds. At each fold, fixing every other stream suffices to fix
   its input, even when that particular draw exhausts the sampler. -/
namespace No.GoldCubicCost
open Encoding (Bytes)
open NativeFri (Suite)
open NativeRaw (Agree Support)
open NativeWorld (Tape pool)
open GoldRoleSeparation (Issued Starts tag)
open GoldPlain (Source Data)
open NativeProjection (Selection)
open LinkedComplete (Field)
open MerklePrefix (Pin)
open GoldCubic (E)
open GoldFriBuild (requests inputs)
open CausalFri (Strategy)
open Distance (count)
noncomputable section

variable {X Y : Suite} {m : Bytes}

private theorem digest {A : Type} (role : Issued .early m) (same : Agree X Y .blake m 0)
    (c : GoldMerkle.Code A) (k : Nat) (le : k ≤ 32) :
    (c.format k le).hashes (GoldFriBuild.digest X.b3) =
      (c.format k le).hashes (GoldFriBuild.digest Y.b3) := by
  have eq (b) (h : Issued .merkle b) : X.b3 b 32 = Y.b3 b 32 :=
    same .blake b 32 (.inl (by simp [GoldRoleSeparation.distinct h role (by decide)]))
  have framed := GoldMerkleRoles.gold c k le
  unfold MerklePrefix.Format.hashes MerklePrefix.Schema.hashes
  rw [Merkle.Hash.mk.injEq]
  constructor
  · funext pair
    unfold GoldFriBuild.digest
    rw [eq _ (framed.leaf ..)]
  · funext x y
    unfold GoldFriBuild.digest
    rw [eq _ (framed.node ..)]

private theorem root_eq (role : Issued .early m) (same : Agree X Y .blake m 0) (k : Nat) :
    (GoldFriBuild.hashes X.b3).scalar k = (GoldFriBuild.hashes Y.b3).scalar k :=
  digest role same _ _ _

private theorem root_size (hash : GoldFri.Hash) (k : Nat) (v : Nat → E) :
    (HonestFri.root ((GoldFriBuild.hashes hash).scalar k) v k).length = 32 :=
  FriSize.node_width (GoldFriBuild.sized hash k) v _ _

private theorem cell (b : E) : (GoldMerkle.cubic.emit b).length = 24 := by
  simp [GoldMerkle.cubic_bytes,Encoding.little_length]

variable {r i : Nat} {V : E → E} {g z : E} {msg : Bytes}

private theorem position (hash : GoldFri.Hash) (a : Strategy E r V)
    (hit : (requests hash g z msg a)[i]? = some m) :
    msg <+: m ∧ m.length = msg.length + 56*i + 32 := by
  induction a generalizing i g z msg with
  | last => simp [requests] at hit
  | @step r v next fold more ih =>
    rw [requests] at hit
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst m
      exact ⟨List.prefix_append ..,by rw [List.length_append,root_size]⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      split at hit
      · contradiction
      · rename_i b _
        obtain ⟨pref,len⟩ := ih b hit
        simp only [List.length_append,root_size,cell] at len
        exact ⟨(List.prefix_append _ _).trans ((List.prefix_append _ _).trans pref),by omega⟩

private theorem replay (a : Strategy E r V) (role : Issued .early m)
    (same : Agree X Y .blake m 0) (hit : (requests X.b3 g z msg a)[i]? = some m) :
    (requests Y.b3 g z msg a)[i]? = some m := by
  induction a generalizing i g z msg with
  | last => simp [requests] at hit
  | @step r v next fold more ih =>
    have len := (position _ _ hit).2
    rw [requests] at hit ⊢
    rw [← root_eq role same]
    cases i with
    | zero => exact hit
    | succ i =>
      let head := msg ++ HonestFri.root ((GoldFriBuild.hashes X.b3).scalar (r+2))
        (HonestFri.atIndex g z v) (r+2)
      have ne : head ≠ m := by
        intro eq
        have size : head.length = msg.length + 32 := by unfold head; rw [List.length_append,root_size]
        rw [eq] at size
        omega
      have prior : X.b3 head (8*256) = Y.b3 head (8*256) :=
        same .blake head _ (.inl (by simp [ne]))
      unfold head at prior
      rw [List.getElem?_cons_succ] at hit ⊢
      rw [← prior]
      split at hit
      · contradiction
      · rename_i b _
        exact ih b hit

private abbrev fri := tag "No/gold/fri/radix2/half/v1"
private abbrev agreement := tag "No/gold/agreement/v1"

private theorem address {n : Nat} {ctx : Bytes} (size : ctx.length = 32)
    (short : n.log2+1 ≤ 19)
    (hit : (inputs X.b3 n ctx V)[i]? = some m) :
    fri <+: m ∧ m.length ≤ 8192 := by
  have less : i < 19 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose
    (Nat.le_trans (GoldFriBuild.bounded ..) short)
  unfold inputs at hit
  dsimp only at hit
  split at hit
  · obtain ⟨pref,len⟩ := position _ _ hit
    have tagSize : "No/gold/fri/radix2/half/v1".toUTF8.data.toList.length = 26 := by decide
    simp only [GoldFri.start,List.length_append,Encoding.little_length,size,tagSize] at len
    refine ⟨List.IsPrefix.trans ?_ pref,by omega⟩
    simp only [GoldFri.start,List.append_assoc]
    exact List.prefix_append ..
  · contradiction

private theorem inputs_eq {n : Nat} {ctx : Bytes} (role : Issued .early m)
    (same : Agree X Y .blake m 0) (hit : (inputs X.b3 n ctx V)[i]? = some m) :
    (inputs Y.b3 n ctx V)[i]? = some m := by
  unfold inputs at hit ⊢
  dsimp only at hit ⊢
  split at hit
  · rename_i fit
    rw [dif_pos fit]
    exact replay _ role same hit
  · contradiction

open NativeWorld (hashes)
variable {P : Record.Plan} {src : Source P} {d : Data P} {b : Pin} {x y : Tape}

-- Carry only the information preceding the weight draw. In particular
-- this record contains neither a weight nor a later fold result.
private abbrev Before (P : Record.Plan) :=
  (sel : Selection) × (u : Field sel) ×
    { _ctx : Bytes // u^(GoldRequest.schedule P 0 sel).n ≠ 1 }

namespace Before
variable (a : Before P)

private def ready (src : Source P) (d : Data P) (b : Pin) (x : Tape) :=
  NativeProjection.select (hashes x) (GoldPlainPins.value src d b x) = some a.1 ∧
  GoldPlainLate.Reached (hashes x) 256 (GoldPlainPins.value src d b x)
    (GoldPlain.raw (hashes x) src) (GoldPlain.compiled (hashes x) P) d a.1 a.2.1 a.2.2.val

private theorem same {a c : Before P} (left : a.ready src d b x) (right : c.ready src d b x) :
    a = c := by
  obtain ⟨s,u,ctx,away⟩ := a
  obtain ⟨t,v,next,off⟩ := c
  have sel : s = t := Option.some.inj (left.1.symm.trans right.1)
  subst t
  have eq := GoldPlain.reached_unique _ _ _ left.2 right.2
  obtain ⟨rfl,rfl⟩ : u = v ∧ ctx = next := eq
  rfl

private theorem transfer (ran : a.ready src d b x) (role : Issued .early m)
    (agree : Agree (hashes x) (hashes y) .blake m 0) : a.ready src d b y :=
  ⟨(GoldPlainStable.selection src d b (.inr role) agree).symm.trans ran.1,
    GoldPlainLateStable.transfer role agree ran.2⟩

private def trace (d : Data P) := GoldPlainEarly.trace d a.1 a.2.1 a.2.2.property
private def keys (d : Data P) (x : Tape) :=
  GoldPlainMix.keys (hashes x) (GoldPlainEarly.width P) (a.trace d)
private def weight (d : Data P) (x : Tape) :=
  GoldMix.seed a.2.2.val (a.keys d x) ++ "weights".toUTF8.data.toList
private def state (d : Data P) (x : Tape) :=
  GoldMix.context (hashes x).b3 a.2.2.val (a.keys d x)
private def draw (d : Data P) (x : Tape) :=
  GoldSampler.challenges 177 ((hashes x).b3 (a.weight d x) (8*1024))
private def vector (d : Data P) (ws : List E) :=
  GoldMixHonest.vectorAt 0 (d.spec a.1 a.2.1) ws (a.trace d) (fun _ => 0)
private def folds (d : Data P) (x : Tape) (ws : List E) :=
  inputs (hashes x).b3 (2^EarlyGeometry.depth (GoldPlainEarly.width P))
    (a.state d x) (a.vector d ws)

private theorem size (d : Data P) (x : Tape) : (a.state d x).length = 32 :=
  (NativeWorld.xof x).size .blake _ _

private theorem limit (d : Data P) :
    (2^EarlyGeometry.depth (GoldPlainEarly.width P) : Nat).log2 + 1 ≤ 19 := by
  rw [Nat.log2_two_pow]
  unfold GoldPlainEarly.width EarlyMasked.width EarlyGeometry.depth
  have hi : (max (max (GoldRequest.payload P) 231 + 0) 231).log2 < 18 :=
    (Nat.log2_lt (by omega)).mpr (by have := d.small; omega)
  omega

private theorem frame (d : Data P) (x : Tape) : agreement <+: GoldMix.seed a.2.2.val (a.keys d x) := by
  simp only [GoldMix.seed,keys,GoldPlainMix.keys,Option.isSome_none,Bool.false_eq_true,
    if_false,List.append_assoc]
  exact List.prefix_append ..

private theorem disjoint (f : fri <+: m) {n : Bytes} (a : agreement <+: n) : n ≠ m := by
  rintro rfl
  exact (by decide : ¬(agreement <+: fri ∨ fri <+: agreement))
    (List.prefix_or_prefix_of_prefix a f)

private theorem weight_size (ran : a.ready src d b x) : (a.weight d x).length ≤ 8192 := by
  have ctx := GoldPlainLateStable.length ran.2
  have mask : (a.keys d x).mask = none := rfl
  simp [weight,GoldMix.seed,mask,ctx,(a.keys d x).last.property]
  decide

private theorem weight_tag (d : Data P) (x : Tape) : agreement <+: a.weight d x :=
  (a.frame d x).trans (List.prefix_append ..)

private theorem location {ws : List E} (hit : (a.folds d x ws)[i]? = some m) :
    fri <+: m ∧ m.length ≤ 8192 :=
  address (a.size d x) (limit d) hit

private theorem move_keys (d : Data P) (role : Issued .early m)
    (agree : Agree (hashes x) (hashes y) .blake m 0) : a.keys d y = a.keys d x :=
  (GoldPlainStable.keys (GoldPlainEarly.width P) (a.trace d) (.inr role) agree).symm

private theorem move_folds {ws : List E}
    (good : a.draw d x = some ws) (hit : (a.folds d x ws)[i]? = some m)
    (agree : Agree (hashes x) (hashes y) .blake m 0) :
    a.draw d y = some ws ∧ (a.folds d y ws)[i]? = some m := by
  have tag := (a.location hit).1
  have role : Issued .early m := Starts.early ⟨fri,by decide,tag⟩
  have eq := a.move_keys d role agree
  have prev (n) (prefixTag : agreement <+: n) (k) : (hashes y).b3 n k = (hashes x).b3 n k :=
    (agree .blake n k (.inl (by simp [disjoint tag prefixTag]))).symm
  have context : a.state d y = a.state d x := by
    unfold state GoldMix.context
    rw [eq]
    exact prev _ ((a.frame d x).trans (List.prefix_append ..)) _
  constructor
  · have weighted : a.weight d y = a.weight d x := by rw [weight,eq]; rfl
    rw [draw,weighted,prev _ (a.weight_tag d x)]
    exact good
  · rw [folds,context]
    exact inputs_eq role agree hit
end Before

variable {support : Support} {horizon : Nat}
    (space : GoldLocal.Space support horizon) (src : Source P) (d : Data P) (b : Pin)

private def WeightAt (x : Tape) (m : Bytes) :=
  ∃ a : Before P, a.ready src d b x ∧ a.weight d x = m

private def FoldAt (i : Nat) (x : Tape) (m : Bytes) :=
  ∃ a : Before P, a.ready src d b x ∧
    ∃ ws, a.draw d x = some ws ∧ (a.folds d x ws)[i]? = some m

private def failed (i : Nat) (x : Tape) :=
  ∃ msg, FoldAt src d b i x msg ∧ GoldSampler.challenge ((hashes x).b3 msg (8*256)) = none

include space in
private theorem weights :
    2^256 * count (pool support horizon) (fun x => ∃ msg, WeightAt src d b x msg ∧
      GoldSampler.challenges 177 ((hashes x).b3 msg (8*1024)) = none) ≤
    (pool support horizon).length := by
  apply GoldLocal.weight space
  · rintro x _ _ ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩
    rw [Before.same ha hc]
  · rintro x y msg ⟨a,ha,rfl⟩ agree
    have role : Issued .early (a.weight d x) :=
      Starts.early ⟨agreement,by decide,a.weight_tag _ _⟩
    exact ⟨a,a.transfer ha role agree,by rw [Before.weight,a.move_keys d role agree]; rfl⟩
  · rintro x msg ⟨a,ha,rfl⟩
    exact a.weight_size ha

include space in
private theorem fold (i : Nat) :
    2^256 * count (pool support horizon) (failed src d b i) ≤
    (pool support horizon).length := by
  apply GoldLocal.fold space
  · rintro x m n ⟨a,ha,us,first,left⟩ ⟨c,hc,vs,other,right⟩
    cases Before.same ha hc
    cases Option.some.inj (first.symm.trans other)
    exact Option.some.inj (left.symm.trans right)
  · rintro x y msg ⟨a,ha,ws,first,hit⟩ agree
    have role : Issued .early msg := Starts.early ⟨fri,by decide,(a.location hit).1⟩
    exact ⟨a,a.transfer ha role agree,ws,a.move_folds first hit agree⟩
  · rintro x msg ⟨a,_,ws,_,hit⟩
    exact (a.location hit).2

include space in
private theorem folds (k : Nat) :
    2^256 * count (pool support horizon) (fun x => ∃ i < k, failed src d b i x) ≤
    k * (pool support horizon).length := by
  induction k with
  | zero => simp [Distance.count_zero]
  | succ k ih =>
    rw [Nat.succ_mul k]
    apply Nat.le_trans _ (Nat.add_le_add ih (fold space src d b k))
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Distance.union _)
    apply Distance.mono
    rintro x _ ⟨i,le,hit⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with prior | rfl
    · exact .inl ⟨i,prior,hit⟩
    · exact .inr hit

-- Each of the twenty events costs at most 1/2^256 on its own
-- first-use history. No success of a subsequent call is assumed.
include space in
theorem bound :
    2^256 * count (pool support horizon) (GoldLocal.Cubic src d b) ≤
      20 * (pool support horizon).length := by
  rw [show 20 = 19 + 1 from rfl,Nat.succ_mul 19,Nat.add_comm (19 * _)]
  apply Nat.le_trans _ (Nat.add_le_add (weights space src d b) (folds space src d b 19))
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (Distance.union _)
  apply Distance.mono
  rintro x _ ⟨sel,picked,u,ctx,prior,away,hit⟩
  let a : Before P := ⟨sel,u,ctx,away⟩
  have staged : a.ready src d b x := ⟨picked,prior⟩
  rcases hit with stop | ⟨ws,seen,msg,member,stop⟩
  · exact .inl ⟨_,⟨a,staged,rfl⟩,stop⟩
  · obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp member
    have depth : (a.folds d x ws).length ≤ 19 :=
      Nat.le_trans (GoldFriBuild.bounded ..) (Before.limit d)
    have prior : i < (a.folds d x ws).length := (List.getElem?_eq_some_iff.mp atIndex).choose
    exact .inr ⟨i,Nat.lt_of_lt_of_le prior depth,msg,⟨a,staged,ws,seen,atIndex⟩,stop⟩

#print axioms bound
end
end No.GoldCubicCost
