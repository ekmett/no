import NativePool
import ProtectedOverlay

/- A public byte manifest and an independent table of typed leaf
   replies. Swap only block zero of each recognized BLAKE3 address
   with the word at its unique typed key. All suffix blocks, SHAKE
   requests and unrelated messages stay on their original tape. -/
namespace No.ProtectedXof
open Classical Encoding NativeRaw
open SaltedBatch (Key Schedule Word)
open ProtectedOverlay (lookup lookup_iff)
noncomputable section
set_option exponentiation.threshold 520

structure Manifest where
  nonce : Bytes
  l : Nat
  g : Nat
  support : Support
  leaves : List Key

abbrev World := NativeWorld.Tape × SaltedOracle.Tape

namespace Manifest
variable (d : Manifest) (s : Schedule) (fuel : Nat)

def pool :=
  (NativeWorld.pool d.support fuel).flatMap fun x =>
    (SaltedOracle.population s d.leaves).map (x,·)

def Covers := ∀ m k, lookup d.nonce d.l d.g m = some k →
    (.blake,m) ∈ d.support → k ∈ d.leaves

def Closed := ∀ m k, lookup d.nonce d.l d.g m = some k →
    ((.blake,m) ∈ d.support ↔ k ∈ d.leaves)

private def atBlock : NativeWorld.Key → Option Key
  | (.blake,m,0) => if (.blake,m) ∈ d.support then lookup d.nonce d.l d.g m else none
  | _ => none

private theorem key_inside {a k} (hit : d.atBlock a = some k) :
    ∃ m, a = (.blake,m,0) ∧ (.blake,m) ∈ d.support ∧ lookup d.nonce d.l d.g m = some k := by
  rcases a with ⟨g,m,i⟩
  cases g <;> cases i <;> simp [atBlock] at hit
  exact ⟨_,rfl,hit⟩

private theorem unique {a b k} (ha : d.atBlock a = some k) (hb : d.atBlock b = some k) :
    a = b := by
  obtain ⟨m,rfl,_,left⟩ := d.key_inside ha
  obtain ⟨n,rfl,_,right⟩ := d.key_inside hb
  rw [ProtectedOverlay.injective (lookup_iff.mp left) (lookup_iff.mp right)]

def swap (w : World) : World :=
  (fun a => match d.atBlock a with
    | some k => w.2.2 k
    | none => w.1 a,
   w.2.1,
   fun k => if h : ∃ a, d.atBlock a = some k then w.1 h.choose else w.2.2 k)

private theorem put (w : World) {a k} (hit : d.atBlock a = some k) :
    (d.swap w).1 a = w.2.2 k ∧ (d.swap w).2.2 k = w.1 a := by
  have ex : ∃ a, d.atBlock a = some k := ⟨a,hit⟩
  simp only [swap,hit,dif_pos ex,d.unique ex.choose_spec hit,and_self]

theorem twice (w : World) : d.swap (d.swap w) = w := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · funext a
    cases hit : d.atBlock a with
    | none => simp [swap,hit]
    | some k => exact (d.put _ hit).1.trans (d.put _ hit).2
  · funext k
    by_cases h : ∃ a, d.atBlock a = some k
    · exact (d.put _ h.choose_spec).2.trans (d.put _ h.choose_spec).1
    · simp only [swap,dif_neg h]

theorem member (w : World) :
    w ∈ d.pool s fuel ↔ w.1 ∈ NativeWorld.pool d.support fuel ∧
      w.2 ∈ SaltedOracle.population s d.leaves := by
  cases w
  simp [pool,List.mem_flatMap,List.mem_map]

-- A partial swap acts on the same ambient product. Only the
-- support of the modified coordinates has to shrink.
private theorem stable_on (cover : d.Covers) {ambient : Support} (inc : d.support ⊆ ambient)
    {w : World} (mem : w ∈ ({d with support := ambient} : Manifest).pool s fuel) :
    d.swap w ∈ ({d with support := ambient} : Manifest).pool s fuel := by
  let all := {d with support := ambient}
  obtain ⟨x,y⟩ := (all.member s fuel w).mp mem
  have valid := (NativeWorld.pool_member.mp x)
  obtain ⟨sites,off⟩ := (SaltedOracle.member s d.leaves _).mp y
  apply (all.member s fuel _).mpr
  refine ⟨NativeWorld.pool_member.mpr ?_,(SaltedOracle.member _ _ _).mpr ⟨sites,?_⟩⟩
  · intro a absent
    cases hit : d.atBlock a with
    | none => simp only [swap,hit,valid a absent]
    | some k =>
      obtain ⟨m,rfl,inside,_⟩ := d.key_inside hit
      exact (absent (NativeWorld.key_iff.mpr ⟨inc inside,by omega⟩)).elim
  · intro k absent
    have miss : ¬∃ a, d.atBlock a = some k := by
      rintro ⟨a,hit⟩
      obtain ⟨m,_,inside,found⟩ := d.key_inside hit
      exact absent (cover _ _ found inside)
    simp only [swap,dif_neg miss,off k absent]

theorem stable (cover : d.Covers) {w : World} (mem : w ∈ d.pool s fuel) :
    d.swap w ∈ d.pool s fuel :=
  stable_on d s fuel cover (List.Subset.refl _) mem

theorem distinct (nd : d.leaves.Nodup) : (d.pool s fuel).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact List.pairwise_map.mpr ((SaltedOracle.unique s _ nd).imp
      fun ne eq => ne (Prod.mk.inj eq).2)
  · apply (NativeWorld.pool_nodup ..).imp
    intro a b ne x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fun eq => ne (Prod.mk.inj eq).1

theorem perm_on (cover : d.Covers) (nd : d.leaves.Nodup)
    {ambient : Support} (inc : d.support ⊆ ambient) :
    let all := {d with support := ambient}
    ((all.pool s fuel).map d.swap).Perm (all.pool s fuel) := by
  intro all
  apply AnswerSupport.perm_of_cover
  · apply List.pairwise_map.mpr
    apply (all.distinct s fuel nd).imp
    intro a b ne eq
    exact ne (by simpa only [twice] using congrArg d.swap eq)
  · exact List.length_map ..
  intro w hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
  exact d.stable_on s fuel cover inc hx

theorem perm (cover : d.Covers) (nd : d.leaves.Nodup) :
    ((d.pool s fuel).map d.swap).Perm (d.pool s fuel) :=
  perm_on d s fuel cover nd (List.Subset.refl _)

theorem unchanged (w : World) {k : Key}
    (absent : ∀ m, lookup d.nonce d.l d.g m = some k → (.blake,m) ∉ d.support) :
    (d.swap w).2.2 k = w.2.2 k := by
  have miss : ¬ ∃ a, d.atBlock a = some k := by
    rintro ⟨a,hit⟩
    obtain ⟨m,_,present,found⟩ := d.key_inside hit
    exact absent m found present
  simp only [swap,dif_neg miss]

theorem untouched (w : World) {m : Bytes} (absent : (.blake,m) ∉ d.support) (n : Nat) :
    (NativeWorld.hashes (d.swap w).1).b3 m n = (NativeWorld.hashes w.1).b3 m n := by
  change NativeJoint.stream _ .blake m n = NativeJoint.stream _ .blake m n
  have room : n ≤ (n+1)*32 := by omega
  rw [NativeWorld.read _ _ _ room,NativeWorld.read _ _ _ room]
  apply congrArg (List.take n)
  unfold NativeWorld.blocks
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  cases i <;> simp only [swap,atBlock,if_neg absent]

def installed (w : World) : NativeFri.Suite :=
  ProtectedOverlay.install (NativeWorld.hashes w.1) d.nonce d.l d.g w.2.2

private theorem blocks (w : World) (e : NativeJoint.Engine) (m : Bytes) (n : Nat) :
    NativeWorld.blocks (d.swap w).1 e m (n+1) =
      little 32 ((d.swap w).1 (e,m,0)).val ++ (NativeWorld.blocks w.1 e m (n+1)).drop 32 := by
  induction n with
  | zero =>
    rw [NativeWorld.next,List.drop_eq_nil_of_le (by rw [NativeWorld.length]; decide),
      List.append_nil]
    rfl
  | succ n ih =>
    rw [NativeWorld.next,ih,NativeWorld.next w.1 e m (n+1),
      List.drop_append_of_le_length (by rw [NativeWorld.length]; omega),List.append_assoc]
    cases e <;> rfl

theorem suffix (w : World) (e : NativeJoint.Engine) (m : Bytes) (n : Nat) :
    (NativeJoint.stream (NativeWorld.hashes (d.swap w).1) e m n).drop 32 =
      (NativeJoint.stream (NativeWorld.hashes w.1) e m n).drop 32 := by
  have long : n ≤ (n+1)*32 := by omega
  rw [NativeWorld.read _ _ _ long,NativeWorld.read w.1 _ _ long,d.blocks]
  simp only [List.drop_take,List.drop_append,little_length,Nat.sub_self,List.drop_zero,
    List.drop_eq_nil_of_le (Nat.le_of_eq (little_length ..)),List.nil_append]

theorem stream (w : World) (e : NativeJoint.Engine) (m : Bytes) (n : Nat)
    (hit : (e,m) ∈ d.support) :
    NativeJoint.stream (d.installed w) e m n =
      NativeJoint.stream (NativeWorld.hashes (d.swap w).1) e m n := by
  have long : n ≤ (n+1)*32 := by omega
  cases e with
  | shake =>
    rw [NativeWorld.read _ _ _ long]
    change NativeJoint.stream (NativeWorld.hashes w.1) .shake m n = _
    rw [NativeWorld.read _ _ _ long]
    apply congrArg (List.take n)
    unfold NativeWorld.blocks
    rfl
  | blake =>
    change (match lookup d.nonce d.l d.g m with
      | none => NativeJoint.stream (NativeWorld.hashes w.1) .blake m n
      | some k => (ProtectedWire.Shape.word (w.2.2 k) ++
          (NativeJoint.stream (NativeWorld.hashes w.1) .blake m n).drop 32).take n) = _
    rw [NativeWorld.read _ _ _ long,NativeWorld.read (d.swap w).1 _ _ long]
    split
    · rename_i miss
      apply congrArg (List.take n)
      unfold NativeWorld.blocks
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i _
      cases i <;> simp only [swap,atBlock,hit,if_true,miss]
    · rename_i k found
      have head := (d.put w (a:=(.blake,m,0))
        (by simpa only [atBlock,if_pos hit] using found)).1
      rw [d.blocks,head]
      simp only [ProtectedWire.Shape.word,List.take_append,List.drop_take,List.take_take,
        little_length,Nat.min_self]

private theorem blank {x : NativeWorld.Tape} (mem : x ∈ NativeWorld.pool d.support fuel)
    {m : Bytes} (absent : (.blake,m) ∉ d.support) (n : Nat) :
    (NativeWorld.hashes x).b3 m n =
      (little 32 0 ++ ((NativeWorld.hashes x).b3 m n).drop 32).take n := by
  have first : (NativeWorld.hashes x).b3 m 32 = little 32 0 := by
    have eq := NativeWorld.full x .blake m 1
    rw [NativeWorld.next,NativeWorld.zero mem (Or.inl absent)] at eq
    exact eq
  have short : ((NativeWorld.hashes x).b3 m n).take 32 = (little 32 0).take n := by
    rw [← first]
    change (NativeJoint.stream _ .blake m n).take _ = (NativeJoint.stream _ .blake m 32).take _
    have hi : n ≤ (n+1)*32 := by omega
    rw [NativeWorld.read _ _ _ hi,NativeWorld.read _ _ _ (by omega : 32 ≤ (n+1)*32),
      List.take_take,List.take_take,Nat.min_comm]
  have len : (((NativeWorld.hashes x).b3 m n).drop 32).length ≤ n-32 := by
    rw [List.length_drop,show ((NativeWorld.hashes x).b3 m n).length = n from
      (NativeWorld.xof x).size .blake m n]
    exact Nat.le_refl _
  rw [List.take_append,little_length,← short,List.take_of_length_le len,List.take_append_drop]

theorem installed_eq (closed : d.Closed) {w : World} (mem : w ∈ d.pool s fuel) :
    d.installed w = NativeWorld.hashes (d.swap w).1 := by
  have cover : d.Covers := fun _ _ found => (closed _ _ found).mp
  obtain ⟨raw,leaves⟩ := (d.member s fuel _).mp mem
  have changed := (d.member s fuel _).mp (d.stable s fuel cover mem)
  have b3 : (d.installed w).b3 = (NativeWorld.hashes (d.swap w).1).b3 := by
    funext m n
    by_cases hit : (.blake,m) ∈ d.support
    · exact d.stream w .blake m n hit
    have off : (NativeWorld.hashes (d.swap w).1).b3 m n = (NativeWorld.hashes w.1).b3 m n := by
      have bound : n ≤ n*32 := by omega
      change NativeJoint.stream _ .blake m n = NativeJoint.stream _ .blake m n
      rw [NativeWorld.read _ _ _ bound,NativeWorld.read w.1 _ _ bound]
      unfold NativeWorld.blocks
      apply congrArg (List.take n)
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i _
      rw [NativeWorld.zero changed.1 (Or.inl hit),NativeWorld.zero raw (Or.inl hit)]
    rw [off]
    simp only [installed,ProtectedOverlay.install]
    split
    · rfl
    · rename_i k h
      have zero := ((SaltedOracle.member s d.leaves _).mp leaves).2 k (mt (closed m k h).mpr hit)
      rw [zero]
      exact (d.blank fuel raw hit n).symm
  exact congr (congrArg NativeFri.Suite.mk b3) rfl

-- Equality in distribution of whole XOF suites. This is simultaneous
-- for all request lengths and adaptive choices of subsequent inputs.
theorem uniform (closed : d.Closed) (nd : d.leaves.Nodup) :
    ((d.pool s fuel).map d.installed).Perm
      ((d.pool s fuel).map (fun w => NativeWorld.hashes w.1)) := by
  have law := (d.perm s fuel (fun _ _ hit => (closed _ _ hit).mp) nd).map
    (fun w => NativeWorld.hashes w.1)
  rw [List.map_map] at law
  rw [List.map_congr_left (g:=fun w => NativeWorld.hashes (d.swap w).1)
    (fun _ mem => d.installed_eq s fuel closed mem)]
  exact law

#print axioms perm
#print axioms suffix
#print axioms stream
#print axioms installed_eq
#print axioms uniform
end Manifest
end
end No.ProtectedXof
