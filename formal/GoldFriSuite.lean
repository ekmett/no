import GoldFriRead
import GoldChallenges
import ProtectedSuite

/- The protected row domain can be programmed independently of the
   mixed scalar trees, challenge streams and canonical FRI openings.
   Roots, vectors and other public inputs are held fixed here. -/
namespace No.ProtectedSuite
open Encoding
open GoldCubic (E)
open GoldFriBuild (hashes play build Output)

variable {base full : NativeFri.Suite} (eq : Agrees base full)
include eq

private theorem seed (late : Bytes) (roots : GoldTables.Roots) (suffix : Bytes) (count : Nat) :
    full.b3 (GoldMix.seed late roots ++ suffix) count =
      base.b3 (GoldMix.seed late roots ++ suffix) count := by
  unfold GoldMix.seed
  split
  · apply eq.preserve "No/gold/agreement/v3" (by unfold Reserved; decide)
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  · apply eq.preserve "No/gold/agreement/v1" (by unfold Reserved; decide)
    simp only [List.append_assoc]
    exact List.prefix_append _ _

theorem Agrees.gold_context (late : Bytes) (roots : GoldTables.Roots) :
    GoldMix.context full.b3 late roots = GoldMix.context base.b3 late roots :=
  seed eq _ _ _ _

theorem Agrees.gold_weights (late : Bytes) (roots : GoldTables.Roots) :
    GoldMix.weights full.b3 late roots = GoldMix.weights base.b3 late roots := by
  unfold GoldMix.weights
  rw [seed eq]

theorem Agrees.gold_hashes : hashes full.b3 = hashes base.b3 := by
  unfold hashes
  rw [HonestFri.Hashes.mk.injEq]
  refine ⟨?_,rfl,rfl⟩
  funext k
  unfold MerklePrefix.Format.hashes MerklePrefix.Schema.hashes
  rw [Merkle.Hash.mk.injEq]
  constructor
  · funext row
    have same := eq.preserve "No/gold/merkle/row/v1" (by unfold Reserved; decide)
      (m:=((GoldMerkle.cubic.format (min k 32) (Nat.min_le_right ..)).leaf row.1 row.2))
      (by rw [GoldMerkle.Code.leaf]; simp only [List.append_assoc]; exact List.prefix_append _ _) 32
    simp only [MerklePrefix.Format.schema,GoldFriBuild.digest,same]
  · funext x y
    have same := eq.tagged "No/merkle/node/v1" (by unfold Reserved; decide) (x ++ y) 32
    unfold tag at same
    simp only [MerklePrefix.Format.schema,GoldFriBuild.digest,MerklePrefix.node,same]

theorem Agrees.gold_prefix (n : Nat) (out : Output) :
    GoldFriBuild.prefixBytes full.b3 n out = GoldFriBuild.prefixBytes base.b3 n out := by
  rw [GoldFriBuild.prefixBytes,GoldFriBuild.prefixBytes,eq.gold_hashes]

theorem Agrees.gold_stream (n : Nat) (out : Output) :
    GoldFriRead.stream full.b3 n out = GoldFriRead.stream base.b3 n out := by
  simp only [GoldFriRead.stream,GoldFriRead.body,eq.gold_prefix,eq.gold_hashes]

private def Fri (m : Bytes) := tag "No/gold/fri/radix2/half/v1" <+: m

omit eq in
private theorem Fri.extend {m : Bytes} (start : Fri m) (suffix : Bytes) : Fri (m ++ suffix) :=
  List.IsPrefix.trans start (List.prefix_append ..)

omit eq in
private theorem first (ctx : Bytes) (n d : Nat) : Fri (GoldFri.start ctx n d) := by
  unfold GoldFri.start
  simp only [List.append_assoc]
  exact List.prefix_append _ _

private theorem read {m : Bytes} (start : Fri m) (n : Nat) : full.b3 m n = base.b3 m n :=
  eq.preserve "No/gold/fri/radix2/half/v1" (by unfold Reserved; decide) start n

private theorem played {d : Nat} {v : E → E} (a : CausalFri.Strategy E d v)
    (g s : E) {m : Bytes} (start : Fri m) :
    play full.b3 g s m a = play base.b3 g s m a := by
  induction a generalizing g s m with
  | last => rfl
  | @step r v next fold more ih =>
    rw [play,play,eq.gold_hashes]
    dsimp only
    rw [read eq (start.extend _) _]
    apply Option.bind_congr
    intro _ _
    apply Option.bind_congr
    intro b _
    rw [ih b (g*g) (s*s) ((start.extend _).extend _)]

omit eq in
private theorem play_end {d : Nat} {v : E → E} {a : CausalFri.Strategy E d v}
    {g s : E} {m final : Bytes} {t : Sampling.Transcript E} (start : Fri m)
    (ok : play base.b3 g s m a = some (t,final)) : Fri final := by
  induction a generalizing t final g s m with
  | last =>
    rw [play] at ok
    cases ok
    exact start
  | step _ _ _ _ ih =>
    rw [play] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,more,done⟩ := Option.bind_eq_some_iff.mp ok
    cases done
    exact ih b ((start.extend _).extend _) more

-- This also preserves which inputs are visited before a failed draw.
private theorem visited {d : Nat} {v : E → E} (a : CausalFri.Strategy E d v)
    (g s : E) {m : Bytes} (start : Fri m) :
    GoldFriBuild.requests full.b3 g s m a = GoldFriBuild.requests base.b3 g s m a := by
  induction a generalizing g s m with
  | last => rfl
  | step _ _ _ _ ih =>
    rw [GoldFriBuild.requests,GoldFriBuild.requests,eq.gold_hashes]
    rw [read eq (start.extend _) _]
    split
    · rfl
    · exact congrArg (_ :: ·) (ih _ _ _ ((start.extend _).extend _))

theorem Agrees.gold_inputs (n : Nat) (ctx : Bytes) (v : E → E) :
    GoldFriBuild.inputs full.b3 n ctx v = GoldFriBuild.inputs base.b3 n ctx v := by
  unfold GoldFriBuild.inputs
  dsimp only
  split
  · exact visited eq _ _ _ (first ctx n _)
  · rfl

theorem Agrees.gold_build (n : Nat) (ctx : Bytes) (v : E → E) :
    build full.b3 n ctx v = build base.b3 n ctx v := by
  unfold build
  apply Option.bind_congr
  intro _ _
  split
  · dsimp only
    rw [played eq _ _ _ (first ctx n _)]
    apply Option.bind_congr
    rintro ⟨t,last⟩ ok
    have final := play_end (first ctx n _) ok
    dsimp only
    rw [read eq (final.extend _) _]
  · rfl

#print axioms Agrees.gold_context
#print axioms Agrees.gold_weights
#print axioms Agrees.gold_hashes
#print axioms Agrees.gold_prefix
#print axioms Agrees.gold_stream
#print axioms Agrees.gold_inputs
#print axioms Agrees.gold_build
end No.ProtectedSuite
