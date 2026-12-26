import GoldFriSuite
import FriSize
import PublicSupport

/- Uniform finite support for all early scalar commitments, openings and
   draws. The 8192-byte weight stream is longer than any FRI input, even
   after 31 pairs of a digest and a cubic challenge. -/
namespace No.PublicSupport
open Encoding
open GoldCubic (E)
open GoldFriBuild (hashes play requests build Output)
open GoldMerkle (cubic)

private theorem cubic_size (x : E) : (cubic.emit x).length = 24 := by
  rw [GoldMerkle.cubic_bytes]
  simp [little_length]

private theorem seed_size {late : Bytes} (size : late.length = 32) (roots : GoldTables.Roots) :
    (GoldMix.seed late roots).length ≤ 117 := by
  cases h : roots.mask with
  | none =>
    simp [GoldMix.seed,h,size,roots.last.property]
    decide
  | some m =>
    simp [GoldMix.seed,h,size,roots.last.property,m.property]
    decide

variable {L : Nat} {base full : NativeFri.Suite} (eq : Agree L base full) (room : 8192 ≤ L)
include eq room

theorem Agree.gold_context (late : Bytes) (roots : GoldTables.Roots) (size : late.length = 32) :
    GoldMix.context full.b3 late roots = GoldMix.context base.b3 late roots := by
  apply eq.b3 _ _ _ (by omega)
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add (seed_size size roots) (Nat.le_refl _))
    (Nat.le_trans (by decide) room)

theorem Agree.gold_weights (late : Bytes) (roots : GoldTables.Roots) (size : late.length = 32) :
    GoldMix.weights full.b3 late roots = GoldMix.weights base.b3 late roots := by
  unfold GoldMix.weights
  rw [eq.b3 _ _ _ room]
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add (seed_size size roots) (Nat.le_refl _))
    (Nat.le_trans (by decide) room)

theorem Agree.gold_hashes : hashes full.b3 = hashes base.b3 := by
  unfold hashes
  rw [HonestFri.Hashes.mk.injEq]
  refine ⟨?_,rfl,rfl⟩
  funext k
  unfold MerklePrefix.Format.hashes MerklePrefix.Schema.hashes
  rw [Merkle.Hash.mk.injEq]
  constructor
  · funext row
    simp only [MerklePrefix.Format.schema,GoldFriBuild.digest]
    rw [eq.b3 _ _ _ (by omega)]
    apply Nat.le_trans _ room
    simp only [GoldMerkle.Code.leaf,List.length_append,little_length,cubic_size]
    decide
  · funext x y
    simp only [MerklePrefix.Format.schema,GoldFriBuild.digest]
    split
    · next h =>
      rw [eq.b3 _ _ _ (by omega)]
      apply Nat.le_trans _ room
      simp only [MerklePrefix.node,List.length_append,h.1,h.2]
      decide
    · rfl

theorem Agree.gold_prefix (n : Nat) (out : Output) :
    GoldFriBuild.prefixBytes full.b3 n out = GoldFriBuild.prefixBytes base.b3 n out := by
  rw [GoldFriBuild.prefixBytes,GoldFriBuild.prefixBytes,eq.gold_hashes room]

theorem Agree.gold_stream (n : Nat) (out : Output) :
    GoldFriRead.stream full.b3 n out = GoldFriRead.stream base.b3 n out := by
  simp only [GoldFriRead.stream,GoldFriRead.body,eq.gold_prefix room,eq.gold_hashes room]

omit eq room in
private theorem initial {ctx : Bytes} {n : Nat} (size : ctx.length = 32) (small : n ≤ 2^30) :
    (GoldFri.start ctx n (n.log2+1)).length + (n.log2+1)*56 + 24 ≤ 8192 := by
  have depth : n.log2 < 31 := by
    by_cases nz : n = 0
    · subst n; decide
    · exact (Nat.log2_lt nz).mpr (by omega)
  have header : (GoldFri.start ctx n (n.log2+1)).length ≤ 96 := by
    simp only [GoldFri.start,List.length_append,size,little_length]
    decide
  omega

-- Reserve one final 24-byte terminal, including on branches that stop
-- before all challenges have been sampled.
private theorem played {d : Nat} {v : E → E} (a : CausalFri.Strategy E d v)
    (g s : E) (msg : Bytes) (fit : msg.length + d*56 + 24 ≤ 8192) :
    play full.b3 g s msg a = play base.b3 g s msg a ∧
    requests full.b3 g s msg a = requests base.b3 g s msg a ∧
    ∀ t last, play base.b3 g s msg a = some (t,last) → last.length + 24 ≤ 8192 := by
  induction a generalizing g s msg with
  | last =>
    refine ⟨rfl,rfl,?_⟩
    intro t last h
    rw [play] at h
    cases h
    exact fit
  | @step r v next fold more ih =>
    let root := HonestFri.root ((hashes base.b3).scalar (r+2)) (HonestFri.atIndex g s v) (r+2)
    have width : root.length = 32 :=
      FriSize.node_width (GoldFriBuild.sized base.b3 (r+2)) _ _ _
    have step (b : E) := ih b (g*g) (s*s) (msg ++ root ++ cubic.emit b)
      (by rw [List.length_append,List.length_append,width,cubic_size]; omega)
    have same := eq.b3 (msg ++ root) (8*256) (by rw [List.length_append,width]; omega) (by omega)
    unfold root at same
    refine ⟨?_,?_,?_⟩
    · rw [play,play,eq.gold_hashes room]
      dsimp only
      rw [same]
      apply Option.bind_congr
      intro _ _
      apply Option.bind_congr
      intro b _
      rw [(step b).1]
    · rw [requests,requests,eq.gold_hashes room,same]
      split
      · rfl
      · exact congrArg (_ :: ·) (step _).2.1
    · intro t last ok
      rw [play] at ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨b,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨_,_⟩,more,done⟩ := Option.bind_eq_some_iff.mp ok
      cases done
      exact (step b).2.2 _ _ more

theorem Agree.gold_inputs (n : Nat) (ctx : Bytes) (v : E → E)
    (size : ctx.length = 32) (small : n ≤ 2^30) :
    GoldFriBuild.inputs full.b3 n ctx v = GoldFriBuild.inputs base.b3 n ctx v := by
  unfold GoldFriBuild.inputs
  dsimp only
  split
  · exact (played eq room _ _ _ _ (initial size small)).2.1
  · rfl

theorem Agree.gold_build (n : Nat) (ctx : Bytes) (v : E → E) :
    build full.b3 n ctx v = build base.b3 n ctx v := by
  unfold build
  apply Option.bind_congr
  intro _ shape
  have bounds : ctx.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n := by
    simpa [guard] using shape
  split
  · dsimp only
    rw [(played eq room _ _ _ _ (initial bounds.1 bounds.2.2.1)).1]
    apply Option.bind_congr
    rintro ⟨t,last⟩ ok
    have final := (played eq room _ _ _ _ (initial bounds.1 bounds.2.2.1)).2.2 _ _ ok
    dsimp only
    rw [eq.b3 _ _ _ (by omega)]
    rw [List.length_append,cubic_size]
    exact Nat.le_trans final room
  · rfl

#print axioms Agree.gold_context
#print axioms Agree.gold_weights
#print axioms Agree.gold_hashes
#print axioms Agree.gold_prefix
#print axioms Agree.gold_stream
#print axioms Agree.gold_inputs
#print axioms Agree.gold_build
end No.PublicSupport
