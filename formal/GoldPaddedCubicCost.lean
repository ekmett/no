import GoldPaddedLateStable
import GoldCubicCost

/- Padded writer exhaustion on each actual public stream. All private
   draws are fixed functions of the selection before the oracle tape
   is chosen. No low degree claim is needed for the vector execution. -/
namespace No.GoldPaddedCubicCost
open Encoding (Bytes)
open NativeWorld (Tape hashes pool)
open NativeRaw (Agree Support)
open NativeProjection (Selection)
open GoldPaddedTape (Prior)
open SingleRelease (Source)
open LinkedComplete (Field)
open GoldPaddedScope (first)
open GoldPaddedLateStable (Reached early keys)
open GoldRoleSeparation (Issued Starts tag)
open GoldCubic (E)
open Distance (count)
noncomputable section

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
  (f : (s : Selection) → List (Field s)) (tail : Selection → List Goldilocks.F)

def mixed (sel : Selection) (s : GoldMix.Spec) (x : Tape) (ws : List E) :=
  let e := early src words prior (tail sel) sel s x
  GoldPaddedHelpers.mixed s ws (first src words prior x).bits e.helpers e.mask

def Cubic (x : Tape) :=
  ∃ sel, ∃ u : Field sel, ∃ spec ctx,
    Reached src words prior f sel u spec x ctx ∧
    let k := keys src words prior f (tail sel) sel spec x
    let draw := GoldMix.weights (hashes x).b3 ctx k
    draw = none ∨ ∃ ws, draw = some ws ∧
      FriVector.early (hashes x).b3 (2^ProtectedPrefix.gold P)
        (GoldMix.context (hashes x).b3 ctx k) (mixed src words prior tail sel spec x ws) = none

open GoldCubicCost (root_eq root_size cell fri)
open GoldMerkle (cubic)
open FriVector (play earlyChallenge)
open NativeFri (Suite)
variable {x y : Tape} {m state : Bytes} {i k : Nat} {g z : E} {a : Array E}

-- The vector prover has no polynomial-extension precondition. Log
-- each requested stream until the first sampling refusal, inclusive.
private def inputs (H : Suite) : Nat → E → E → Bytes → Array E → List Bytes
  | 0,_,_,_,_ => []
  | k+1,g,z,state,a =>
    let root := HonestFri.root ((GoldFriBuild.hashes H.b3).scalar (k+2))
      (FriVector.lookup a) (k+2)
    let m := state ++ root
    m :: match GoldSampler.challenge (H.b3 m (8*256)) with
      | none => []
      | some b => inputs H k (g*g) (z*z) (m ++ cubic.emit b) (FriVector.next (k+1) g z b a)

private theorem refuses (k : Nat) (g z : E) (state : Bytes) (a : Array E)
    (stop : play (GoldFriBuild.hashes (hashes x).b3) (earlyChallenge (hashes x).b3)
      cubic.emit k g z state a = none) :
    ∃ msg ∈ inputs (hashes x) k g z state a,
      GoldSampler.challenge ((hashes x).b3 msg (8*256)) = none := by
  induction k generalizing g z state a with
  | zero => contradiction
  | succ k ih =>
    let msg := state ++ HonestFri.root ((GoldFriBuild.hashes (hashes x).b3).scalar (k+2))
      (FriVector.lookup a) (k+2)
    cases draw : GoldSampler.challenge ((hashes x).b3 msg (8*256)) with
    | none => exact ⟨msg,by rw [inputs]; exact List.mem_cons_self,draw⟩
    | some b =>
      have first : earlyChallenge (hashes x).b3 msg = some b := by
        have width : ((hashes x).b3 msg (8*256)).length = 8*256 :=
          (NativeWorld.xof x).size .blake _ _
        simp [earlyChallenge,width,guard,draw]
      rw [play,first] at stop
      simp only [Option.bind_eq_bind,Option.bind_some] at stop
      cases later : play (GoldFriBuild.hashes (hashes x).b3) (earlyChallenge (hashes x).b3)
          cubic.emit k (g*g) (z*z) (msg ++ cubic.emit b) (FriVector.next (k+1) g z b a) with
      | some t => cases t; rw [later] at stop; exact Option.noConfusion stop
      | none =>
        obtain ⟨q,mem,err⟩ := ih _ _ _ _ later
        exact ⟨q,by rw [inputs,draw]; exact List.mem_cons_of_mem _ mem,err⟩

private theorem address {H : Suite}
    (hit : (inputs H k g z state a)[i]? = some m) :
    i < k ∧ state <+: m ∧ m.length = state.length + 56*i + 32 := by
  induction k generalizing i g z state a with
  | zero => simp [inputs] at hit
  | succ k ih =>
    rw [inputs] at hit
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst m
      exact ⟨Nat.zero_lt_succ _,List.prefix_append ..,by rw [List.length_append,root_size]⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      split at hit
      · contradiction
      · obtain ⟨le,pref,len⟩ := ih hit
        simp only [List.length_append,root_size,cell] at len
        exact ⟨Nat.succ_lt_succ le,
          (List.prefix_append _ _).trans ((List.prefix_append _ _).trans pref),by omega⟩

private theorem again (role : Issued .early m)
    (same : Agree (hashes x) (hashes y) .blake m 0)
    (hit : (inputs (hashes x) k g z state a)[i]? = some m) :
    (inputs (hashes y) k g z state a)[i]? = some m := by
  induction k generalizing i g z state a with
  | zero => simp [inputs] at hit
  | succ k ih =>
    have len := (address hit).2.2
    rw [inputs] at hit ⊢
    rw [← root_eq role same]
    cases i with
    | zero => rw [List.getElem?_cons_zero] at hit ⊢; exact hit
    | succ i =>
      let head := state ++ HonestFri.root ((GoldFriBuild.hashes (hashes x).b3).scalar (k+2))
        (FriVector.lookup a) (k+2)
      have ne : head ≠ m := by
        intro eq
        have size : head.length = state.length + 32 := by
          unfold head; rw [List.length_append,root_size]
        rw [eq] at size
        omega
      have old : (hashes x).b3 head (8*256) = (hashes y).b3 head (8*256) :=
        same .blake head _ (.inl (by simp [ne]))
      unfold head at old
      rw [List.getElem?_cons_succ] at hit ⊢
      rw [← old]
      split at hit
      · contradiction
      · exact ih hit

private def calls (H : Suite) (n : Nat) (ctx : Bytes) (a : Array E) :=
  let d := n.log2+1
  inputs H d (GoldFri.generator d) GoldFri.shift (GoldFri.start ctx n d) a

private theorem early_stop {n : Nat} {ctx : Bytes}
    (bounds : ctx.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
    (stop : FriVector.early (hashes x).b3 n ctx a = none) :
    ∃ msg ∈ calls (hashes x) n ctx a, GoldSampler.challenge ((hashes x).b3 msg (8*256)) = none := by
  let d := n.log2+1
  cases hit : play (GoldFriBuild.hashes (hashes x).b3) (earlyChallenge (hashes x).b3)
      cubic.emit d (GoldFri.generator d) GoldFri.shift (GoldFri.start ctx n d) a with
  | none => exact refuses _ _ _ _ _ hit
  | some pair =>
    obtain ⟨layers,last⟩ := pair
    obtain ⟨words,read,_⟩ := CausalFri.query_words (m:=512)
      (show ((hashes x).b3 (last ++ cubic.emit layers.final) (512*4)).length = 512*4 from
        (NativeWorld.xof x).size .blake _ _)
    unfold d at hit
    simp only [FriVector.early,guard,if_pos bounds,hit,BatchBytes.exact_iff.mpr read,
      Option.bind_eq_bind,Option.bind_some,pure] at stop
    exact Option.noConfusion stop

private abbrev agreement := tag "No/gold/agreement/v3"

private theorem disjoint (f : fri <+: m) {n : Bytes} (a : agreement <+: n) : n ≠ m := by
  rintro rfl
  exact (by decide : ¬(agreement <+: fri ∨ fri <+: agreement))
    (List.prefix_or_prefix_of_prefix a f)

private theorem stopped_weights {k : GoldTables.Roots} {ctx : Bytes}
    (stop : GoldMix.weights (hashes x).b3 ctx k = none) :
    GoldSampler.challenges 177
      ((hashes x).b3 (GoldMix.seed ctx k ++ "weights".toUTF8.data.toList) (8*1024)) = none := by
  let m := GoldMix.seed ctx k ++ "weights".toUTF8.data.toList
  have size : ((hashes x).b3 m (8*1024)).length = 8*1024 := (NativeWorld.xof x).size .blake _ _
  cases result : GoldSampler.challenges 177 ((hashes x).b3 m (8*1024)) with
  | none => rfl
  | some ws =>
    have len : ws.length = 177 := by
      unfold GoldSampler.challenges at result
      dsimp only at result
      split at result
      · rename_i enough
        cases result
        rw [List.length_take,Nat.min_eq_left enough]
      · exact Option.noConfusion result
    unfold m at result size
    simp [GoldMix.weights,size,guard,result,len] at stop

private abbrev Before := (s : Selection) × Field s × GoldMix.Spec × Bytes

namespace Before
variable (b : Before)
private def ready (x : Tape) :=
  Reached src words prior f b.1 b.2.1 b.2.2.1 x b.2.2.2

private theorem unique {b c : Before} (one : b.ready src words prior f x)
    (two : c.ready src words prior f x) : b = c := by
  obtain ⟨s,u,y,d⟩ := b
  obtain ⟨t,v,z,e⟩ := c
  obtain ⟨a,b,_,c,d₁⟩ := one
  obtain ⟨j,k,_,l,e₁⟩ := two
  dsimp only [GoldPaddedScope.selected] at a j
  cases Option.some.inj (a.symm.trans j)
  cases Option.some.inj (b.symm.trans k)
  cases Option.some.inj (c.symm.trans l)
  cases Option.some.inj (d₁.symm.trans e₁)
  rfl

private def key (x : Tape) :=
  keys src words prior f (tail b.1) b.1 b.2.2.1 x

private def weight (x : Tape) :=
  GoldMix.seed b.2.2.2 (b.key src words prior f tail x) ++ "weights".toUTF8.data.toList

private def draw (x : Tape) := GoldMix.weights (hashes x).b3 b.2.2.2 (b.key src words prior f tail x)

private def context (x : Tape) :=
  GoldMix.context (hashes x).b3 b.2.2.2 (b.key src words prior f tail x)

private def folds (x : Tape) (ws : List E) :=
  calls (hashes x) (2^ProtectedPrefix.gold P) (b.context src words prior f tail x)
    (mixed src words prior tail b.1 b.2.2.1 x ws)

private theorem frame (x : Tape) :
    agreement <+: GoldMix.seed b.2.2.2 (b.key src words prior f tail x) := by
  have mask : (b.key src words prior f tail x).mask.isSome = true := rfl
  simp only [GoldMix.seed,mask,if_true,List.append_assoc]
  exact List.prefix_append ..

private theorem size (x : Tape) : (b.context src words prior f tail x).length = 32 :=
  (NativeWorld.xof x).size .blake _ _

private theorem path {ws : List E} (hit : (b.folds src words prior f tail x ws)[i]? = some m) :
    i < 19 ∧ fri <+: m ∧ m.length ≤ 8192 := by
  obtain ⟨le,tag,len⟩ := address hit
  have cap := (GoldEnvelope.depth_bounds src.limits).2
  rw [Nat.log2_two_pow] at le
  have tagSize : "No/gold/fri/radix2/half/v1".toUTF8.data.toList.length = 26 := by decide
  simp only [GoldFri.start,List.length_append,Encoding.little_length,size,tagSize] at len
  refine ⟨by omega,List.IsPrefix.trans ?_ tag,by omega⟩
  simp only [GoldFri.start,List.append_assoc]
  exact List.prefix_append ..

private theorem small (ran : b.ready src words prior f x) :
    (b.weight src words prior f tail x).length ≤ 8192 := by
  have size := GoldPaddedLateStable.length src words prior f b.1 b.2.1 b.2.2.1 ran
  rw [weight,List.length_append]
  generalize b.key src words prior f tail x = roots
  cases e : roots.mask with
  | none => simp [GoldMix.seed,size,e,roots.last.property]; decide
  | some d => simp [GoldMix.seed,size,e,roots.last.property,d.property]; decide

private theorem tag_weight (x : Tape) : agreement <+: b.weight src words prior f tail x :=
  (b.frame src words prior f tail x).trans (List.prefix_append ..)

private theorem changed (role : Issued .early m) (same : Agree (hashes x) (hashes y) .blake m 0) :
    b.key src words prior f tail y = b.key src words prior f tail x :=
  (GoldPaddedLateStable.keys_eq src words prior f (tail b.1) b.1 b.2.2.1 role same).symm

private theorem unchanged {ws : List E} (paid : b.draw src words prior f tail x = some ws)
    (hit : (b.folds src words prior f tail x ws)[i]? = some m)
    (same : Agree (hashes x) (hashes y) .blake m 0) :
    b.draw src words prior f tail y = some ws ∧ (b.folds src words prior f tail y ws)[i]? = some m := by
  have prefixTag := (b.path src words prior f tail hit).2.1
  have role : Issued .early m := Starts.early ⟨fri,by decide,prefixTag⟩
  have fixed := b.changed src words prior f tail role same
  have prev (n) (pre : agreement <+: n) (k) : (hashes y).b3 n k = (hashes x).b3 n k :=
    (same .blake n k (.inl (by simp [disjoint prefixTag pre]))).symm
  have ctx : b.context src words prior f tail y = b.context src words prior f tail x := by
    unfold context GoldMix.context
    rw [fixed]
    exact prev _ ((b.frame src words prior f tail x).trans (List.prefix_append ..)) _
  have vec : mixed src words prior tail b.1 b.2.2.1 y ws = mixed src words prior tail b.1 b.2.2.1 x ws := by
    simp only [mixed,GoldPaddedStable.first_eq src words prior (.inr role) same,
      GoldPaddedLateStable.early_eq src words prior (tail b.1) b.1 b.2.2.1 role same]
  constructor
  · unfold draw GoldMix.weights at paid ⊢
    have eq := prev _ (b.tag_weight src words prior f tail x) (8*1024)
    unfold weight at eq
    rw [fixed,eq]
    exact paid
  · rw [folds,ctx,vec]
    exact again role same hit
end Before

private def WeightAt (x : Tape) (m : Bytes) :=
  ∃ b : Before, b.ready src words prior f x ∧ b.weight src words prior f tail x = m

private def FoldAt (i : Nat) (x : Tape) (m : Bytes) :=
  ∃ b : Before, b.ready src words prior f x ∧
    ∃ ws, b.draw src words prior f tail x = some ws ∧
      (b.folds src words prior f tail x ws)[i]? = some m

private def failed (i : Nat) (x : Tape) :=
  ∃ msg, FoldAt src words prior f tail i x msg ∧
    GoldSampler.challenge ((hashes x).b3 msg (8*256)) = none

variable {support : Support} {horizon : Nat} (space : GoldLocal.Space support horizon)

include space in
private theorem weights :
    2^256 * count (pool support horizon) (fun x => ∃ msg, WeightAt src words prior f tail x msg ∧
      GoldSampler.challenges 177 ((hashes x).b3 msg (8*1024)) = none) ≤
    (pool support horizon).length := by
  apply GoldLocal.weight space
  · rintro x _ _ ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩
    rw [Before.unique src words prior f ha hc]
  · rintro x y msg ⟨a,ha,rfl⟩ agree
    have role : Issued .early (a.weight src words prior f tail x) :=
      Starts.early ⟨agreement,by decide,a.tag_weight ..⟩
    refine ⟨a,GoldPaddedLateStable.transfer src words prior f _ _ _ role agree ha,?_⟩
    rw [Before.weight,a.changed src words prior f tail role agree]; rfl
  · rintro x msg ⟨a,ha,rfl⟩
    exact a.small src words prior f tail ha

include space in
private theorem fold (i : Nat) :
    2^256 * count (pool support horizon) (failed src words prior f tail i) ≤
    (pool support horizon).length := by
  apply GoldLocal.fold space
  · rintro x m n ⟨a,ha,us,first,left⟩ ⟨c,hc,vs,other,right⟩
    cases Before.unique src words prior f ha hc
    cases Option.some.inj (first.symm.trans other)
    exact Option.some.inj (left.symm.trans right)
  · rintro x y msg ⟨a,ha,ws,first,hit⟩ agree
    have role : Issued .early msg :=
      Starts.early ⟨fri,by decide,(a.path src words prior f tail hit).2.1⟩
    exact ⟨a,GoldPaddedLateStable.transfer src words prior f _ _ _ role agree ha,ws,
      a.unchanged src words prior f tail first hit agree⟩
  · rintro x msg ⟨a,_,ws,_,hit⟩
    exact (a.path src words prior f tail hit).2.2

-- At most nineteen public fold requests plus the one 177-weight
-- request. The bound does not depend on the private tape lengths.
theorem bound {support : Support} {horizon : Nat} (space : GoldLocal.Space support horizon)
    {P : Record.Plan} (src : Source P) (_fuel : src.fuel = 256) (words : List Nat) (prior : Prior)
    (f : (s : Selection) → List (Field s)) (tail : Selection → List Goldilocks.F) :
    2^256 * count (pool support horizon) (Cubic src words prior f tail) ≤
      20 * (pool support horizon).length := by
  have total := GoldSelection.union (bad:=failed src words prior f tail) (List.range 19)
    (fun i _ => fold src words prior f tail space i)
  rw [List.length_range] at total
  rw [show 20 = 19 + 1 from rfl,Nat.succ_mul 19,Nat.add_comm (19 * _)]
  apply Nat.le_trans _ (Nat.add_le_add (weights src words prior f tail space) total)
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (Distance.union _)
  apply Distance.mono
  rintro x _ ⟨sel,u,spec,ctx,priorOK,stop⟩
  let b : Before := ⟨sel,u,spec,ctx⟩
  have ready : b.ready src words prior f x := priorOK
  rcases stop with miss | ⟨ws,seen,late⟩
  · exact .inl ⟨_,⟨b,ready,rfl⟩,stopped_weights miss⟩
  · obtain ⟨lo,hi⟩ := GoldEnvelope.depth_bounds src.limits
    have bounds : 256 ≤ 2^ProtectedPrefix.gold P ∧ 2^ProtectedPrefix.gold P ≤ 2^30 :=
      ⟨Nat.pow_le_pow_right (by decide : 0 < 2) lo,
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)⟩
    obtain ⟨msg,member,bad⟩ := early_stop
      ⟨b.size src words prior f tail x,bounds.1,bounds.2,by rw [Nat.log2_two_pow]⟩ late
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
    have pos := (b.path src words prior f tail hit).1
    exact .inr ⟨i,List.mem_range.mpr pos,msg,⟨b,ready,ws,seen,hit⟩,bad⟩

#print axioms bound
end
end No.GoldPaddedCubicCost
