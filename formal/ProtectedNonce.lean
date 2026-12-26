import ProtectedOrdinary
import ProtectedBytes
import NativeCalls

/- Fix the entire prior transcript before drawing the next nonce.
   A raw address can reserve at most one nonce. The row and node tags
   are disjoint, and no assumption is made about the rest of the bytes. -/
namespace No.ProtectedNonce
open Encoding NativeCalls
open SaltedMerkle (Tree leaf parent)
open ProtectedOverlay (Names install)
open ProtectedSuite (tag)
open FreshDraw (Fresh)
open Distance (count)
open Classical
noncomputable section

abbrev rowTag := tag "No/gold/salted-row/v3"
abbrev nodeTag := tag "No/gold/salted-node/v3"

private def takeNonce (t m : Bytes) : Option Bytes :=
  let n := (m.drop t.length).take 32
  if n.length = 32 then some n else none

def target (e : Entry) : Option Bytes :=
  match e.query.engine with
  | .shake => none
  | .blake =>
    let m := e.query.input
    if rowTag <+: m then takeNonce rowTag m
    else if nodeTag <+: m then takeNonce nodeTag m
    else none

def targets (es : List Entry) (old : List Bytes) :=
  es.filterMap target ++ old

def Safe (nonce : Bytes) (es : List Entry) (old : List Bytes) :=
  nonce.length = 32 ∧ nonce ∉ targets es old

variable {nonce : Bytes} {es : List Entry} {old : List Bytes} {e : Entry}

private theorem take (tag tail : Bytes) (width : nonce.length = 32) :
    takeNonce tag (tag ++ (nonce ++ tail)) = some nonce := by
  have same : (nonce ++ tail).take 32 = nonce := by rw [← width,List.take_left]
  simp only [takeNonce,List.drop_left,same,width,if_true]

theorem Safe.unused (safe : Safe nonce es old) : nonce ∉ old :=
  fun h => safe.2 (List.mem_append_right _ h)

private theorem Safe.miss (safe : Safe nonce es old) (seen : e ∈ es) :
    target e ≠ some nonce :=
  fun hit => safe.2 (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,seen,hit⟩))

theorem Safe.row (safe : Safe nonce es old) (seen : e ∈ es) (blake : e.query.engine = .blake)
    (t : Tree) (header : Bytes) (i : Nat) (salt row : Bytes) :
    e.query.input ≠ leaf nonce t header i salt row := by
  intro eq
  apply safe.miss seen
  simp only [target,blake,eq,leaf,SaltedMerkle.id,List.append_assoc]
  exact (if_pos (List.prefix_append rowTag _)).trans (take _ _ safe.1)

theorem Safe.node (safe : Safe nonce es old) (seen : e ∈ es) (blake : e.query.engine = .blake)
    (t : Tree) (left right : Bytes) :
    e.query.input ≠ parent nonce t left right := by
  intro eq
  apply safe.miss seen
  have separate (tail : Bytes) : ¬ rowTag <+: nodeTag ++ tail := by
    intro h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append nodeTag tail) with x | x
    · exact (by decide : ¬ rowTag <+: nodeTag) x
    · exact (by decide : ¬ nodeTag <+: rowTag) x
  simp only [target,blake,eq,parent,MerklePrefix.node,SaltedMerkle.nodeTag,
    SaltedMerkle.id,List.append_assoc]
  exact (if_neg (separate _)).trans ((if_pos (List.prefix_append nodeTag _)).trans (take _ _ safe.1))

theorem Safe.disjoint (safe : Safe nonce es old) (seen : e ∈ es) (blake : e.query.engine = .blake)
    (l g : Nat) : ¬ ∃ k, Names nonce l g e.query.input k := by
  rintro ⟨_,p,rfl,_,_,t,i,_,x,row,eq,_⟩
  exact safe.row seen blake t (p.header t) i (ProtectedWire.Shape.word x) row eq

-- This includes malformed byte strings, zero-length reads, and longer
-- prefixes of a stream that was queried only once before issuance.
theorem Safe.preserve (safe : Safe nonce es old) (seen : e ∈ es)
    (base : NativeFri.Suite) (l g : Nat) (oracle : SaltedOracle.Oracle) (n : Nat) :
    NativeJoint.stream (install base nonce l g oracle) e.query.engine e.query.input n =
      NativeJoint.stream base e.query.engine e.query.input n := by
  cases alg : e.query.engine with
  | shake => rfl
  | blake => exact ProtectedOverlay.outside _ _ (safe.disjoint seen alg _ _) _

theorem Safe.replay {A : Type} {base : NativeFri.Suite} {prog : Program A}
    (safe : Safe nonce (prog.run base).1 old) (l g : Nat) (oracle : SaltedOracle.Oracle) :
    prog.run (install base nonce l g oracle) = prog.run base := by
  apply Program.replay
  intro e seen
  exact (safe.preserve seen base l g oracle e.query.width).trans (prog.agrees e seen)

variable {Ω : Type} {s : List Ω} {draw : Ω → Bytes}

-- The pool is a single pre-release history fiber. The premise is a
-- conditional point-mass bound that also covers an empty fiber.
theorem bound (width : ∀ ω ∈ s, (draw ω).length = 32) (fresh : Fresh s draw (2^256))
    (es : List Entry) (old : List Bytes) :
    2^256 * count s (fun ω => ¬Safe (draw ω) es old) ≤ (targets es old).length * s.length := by
  have law : Fresh s (NativeMerkle.pin ∘ draw) (2^256) := by
    intro a
    apply Nat.le_trans _ (fresh a.val)
    apply Nat.mul_le_mul_left
    apply Distance.mono
    intro ω mem seen
    have eq := congrArg Subtype.val seen
    simpa only [Function.comp_apply,NativeMerkle.pin,dif_pos (width ω mem)] using eq
  have cover := PriorFixation.targetsCost law ((targets es old).map NativeMerkle.pin)
  rw [List.length_map] at cover
  apply Nat.le_trans _ cover
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro ω mem bad
  exact List.mem_map_of_mem (Classical.byContradiction (fun miss => bad ⟨width ω mem,miss⟩))

theorem coarse (width : ∀ ω ∈ s, (draw ω).length = 32) (fresh : Fresh s draw (2^256))
    (es : List Entry) (old : List Bytes) :
    2^256 * count s (fun ω => ¬Safe (draw ω) es old) ≤ (es.length + old.length) * s.length := by
  apply Nat.le_trans (bound width fresh es old)
  rw [targets,List.length_append]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (List.length_filterMap_le ..) _)

-- The nonce consists of exactly 32 independent bytes. The exhaustive
-- byte population is symbolic and is never constructed by the verifier.
theorem uniform : Fresh (ProverBytes.tape 32) id (2^256) := by
  have nd : (ProverBytes.tape 32).Nodup := by
    have decoded := (ProverBytes.words 32).nodup_iff.mpr List.nodup_range
    exact (List.pairwise_map.mp decoded).imp (fun ne eq => ne (congrArg decode eq))
  intro v
  have le : count (ProverBytes.tape 32) (fun b => id b = v) ≤ 1 :=
    Distance.unique nd (fun _ _ _ _ x y => x.trans y.symm)
  rw [ProverBytes.size]
  exact Nat.le_trans (Nat.mul_le_mul_left _ le) (by rw [Nat.mul_one]; exact Nat.le_refl _)

-- The history can itself be random and adaptive. Draw the nonce on
-- the full product with each completed pre-release branch, before
-- deciding whether this attempt will produce a proof.
theorem product {H : Type} (before : List H) (history : H → List Entry)
    (previous : H → List Bytes) {G : Nat}
    (budget : ∀ x ∈ before, (targets (history x) (previous x)).length ≤ G) :
    let all := before.flatMap fun x => (ProverBytes.tape 32).map (x,·)
    2^256 * count all (fun z => ¬Safe z.2 (history z.1) (previous z.1)) ≤ G * all.length := by
  induction before with
  | nil => simp [Distance.count,Distance.total]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp budget
    have here := bound (fun _ mem => LateMask.draw_length mem) uniform (history x) (previous x)
    dsimp only
    rw [List.flatMap_cons,Proximity.count_append,Proximity.count_map,List.length_append,List.length_map,
      Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans here (Nat.mul_le_mul_right _ first)) (ih rest)

-- On the same installed suite as ordinary issuance, every earlier
-- lookup retains its entire stream, including malformed requests.
theorem Safe.issue {p : ProtectedPrefix.Prefix} {P : Record.Plan} {A : Type}
    (i : ProtectedOracle.Instance p P) (prog : Program A)
    (safe : Safe p.nonce (prog.run p.hash).1 old) (oracle : SaltedOracle.Oracle) :
    let q := ProtectedOracle.Instance.install p P oracle
    p.nonce ∉ old ∧ prog.run q.hash = prog.run p.hash ∧
    (∀ e ∈ (prog.run p.hash).1, ∀ n,
      NativeJoint.stream q.hash e.query.engine e.query.input n =
        NativeJoint.stream p.hash e.query.engine e.query.input n) ∧
    (∀ prior ∈ old, ∀ l g m k, Names prior l g m k →
      ∀ n, q.hash.b3 m n = p.hash.b3 m n) ∧
    ∀ b, i.ordinary oracle = some b →
      GoldVerifier.verify q.hash q.fuel .padded q.source b = true := by
  exact ⟨safe.unused,safe.replay _ _ _,
    fun _ seen => safe.preserve seen _ _ _ _,
    fun _ prev _ _ _ _ named => ProtectedOracle.Instance.previous _ safe.unused prev named,
    fun _ => i.verifies oracle⟩

-- Even the 192 bytes from the same randomness handle may be fixed
-- first. They encode the three 64-byte keys, followed by the nonce.
set_option exponentiation.threshold 520 in
theorem keys_nonce (history : Bytes → List Entry) (previous : Bytes → List Bytes) {G : Nat}
    (budget : ∀ ks ∈ LateMask.raw 3,
      (targets (history (ProtectedBytes.encode 64 ks)) (previous (ProtectedBytes.encode 64 ks))).length ≤ G) :
    let all := ProverBytes.tape (3*64+32)
    2^256 * count all (fun b =>
      ¬Safe (b.drop (3*64)) (history (b.take (3*64))) (previous (b.take (3*64)))) ≤
      G * all.length := by
  let us := (LateMask.raw 3).flatMap fun k => (ProverBytes.tape 32).map (k,·)
  let join := fun z : List LateMask.Coin × Bytes => ProtectedBytes.encode 64 z.1 ++ z.2
  have eq : (us.map join).Perm (ProverBytes.tape (3*64+32)) := by
    simpa only [us,join,List.map_flatMap,List.map_map,Function.comp_def] using ProtectedBytes.keys_nonce
  let bad := fun b : Bytes =>
    ¬Safe (b.drop (3*64)) (history (b.take (3*64))) (previous (b.take (3*64)))
  have lhs : count (ProverBytes.tape (3*64+32)) bad = count (us.map join) bad := by
    rw [← Distance.filter_count,← Distance.filter_count]
    exact (eq.symm.filter _).length_eq
  have hit := product (LateMask.raw 3) (history ∘ ProtectedBytes.encode 64)
    (previous ∘ ProtectedBytes.encode 64) budget
  change 2^256 * count (ProverBytes.tape (3*64+32)) bad ≤ _
  rw [lhs,Proximity.count_map,← eq.length_eq,List.length_map]
  apply Nat.le_trans _ hit
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro z mem
  obtain ⟨ks,hks,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  have len : (ProtectedBytes.encode 64 ks).length = 3*64 := by
    simp only [ProtectedBytes.encode,List.length_flatMap,little_length,List.map_const',
      List.sum_replicate_nat,LateMask.draw_length hks]
  simp only [bad,join,Function.comp_apply,← len,List.take_left,List.drop_left,imp_self]

theorem replay_bound {A : Type} (base : NativeFri.Suite) (prog : Program A) (old : List Bytes) :
    2^256 * count (ProverBytes.tape 32) (fun n =>
      n ∈ old ∨ ∃ l g oracle, prog.run (install base n l g oracle) ≠ prog.run base) ≤
    (targets (prog.run base).1 old).length * (ProverBytes.tape 32).length := by
  apply Nat.le_trans _ (bound (fun _ mem => LateMask.draw_length mem) uniform (prog.run base).1 old)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro n _ bad safe
  rcases bad with reused | ⟨l,g,o,diff⟩
  · exact safe.unused reused
  · exact diff (safe.replay l g o)

#print axioms Safe.replay
#print axioms Safe.issue
#print axioms bound
#print axioms product
#print axioms keys_nonce
#print axioms replay_bound
end
end No.ProtectedNonce
