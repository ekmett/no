import ProtectedXof

/- Start with any finite raw input manifest and any finite collection
   of typed leaf keys. First enlarge each nonce's typed support. Then
   put every corresponding raw address in one common public manifest.
   Distinct nonce domains ensure these additions cannot interfere. -/
namespace No.ProtectedXof
open Classical Encoding NativeRaw
open SaltedBatch (Key)
open ProtectedOverlay (lookup lookup_iff)
noncomputable section

private theorem same_key {l g : Nat} {x y msg : Bytes} {i j : Key}
    (left : lookup x l g msg = some i) (right : lookup y l g msg = some j) :
    x = y ∧ i = j := by
  have same : x = y := by
    obtain ⟨a,na,_,_,ta,r,_,sa,va,ha,_⟩ := lookup_iff.mp left
    obtain ⟨b,nb,_,_,tb,t,_,sb,vb,hb,_⟩ := lookup_iff.mp right
    have eq := ha.symm.trans hb
    simp only [ProtectedWire.Shape.message,SaltedMerkle.leaf,List.append_cancel_left_eq] at eq
    have key := (List.append_inj eq (by simp [SaltedMerkle.id,a.freshSize,b.freshSize])).1
    exact na.symm.trans ((List.append_inj key (a.freshSize.trans b.freshSize.symm)).1.trans nb)
  subst y
  exact ⟨rfl,Option.some.inj (left.symm.trans right)⟩

theorem extend (nonces : List Bytes) (l g : Nat) (S : Support) (init : List Key) :
    ∃ ks : Bytes → List Key,
      (∀ nonce ∈ nonces, (ks nonce).Nodup ∧ init ⊆ ks nonce) ∧
      ∀ nonce ∈ nonces, ∀ m k, lookup nonce l g m = some k →
        (.blake,m) ∈ S → k ∈ ks nonce := by
  let extra := fun nonce => S.filterMap fun a => match a.1 with
    | .blake => lookup nonce l g a.2
    | .shake => none
  refine ⟨fun nonce => (init ++ extra nonce).eraseDups,?_,?_⟩
  · exact fun _ _ => ⟨Permutation.nodup_eraseDups _,
      fun _ hit => Permutation.mem_eraseDups.mpr (List.mem_append_left _ hit)⟩
  intro nonce _ m k hit allowed
  exact Permutation.mem_eraseDups.mpr
    (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,allowed,hit⟩))

private def address (nonce : Bytes) (l g : Nat) (k : Key) :
    Option (NativeJoint.Engine × Bytes) :=
  if hit : ∃ m, lookup nonce l g m = some k then some (.blake,hit.choose) else none

private theorem at_address {nonce m : Bytes} {l g : Nat} {k : Key} :
    address nonce l g k = some (.blake,m) ↔ lookup nonce l g m = some k := by
  unfold address
  split
  next found =>
    constructor
    · intro h
      cases h
      exact found.choose_spec
    · intro hit
      rw [ProtectedOverlay.injective (lookup_iff.mp found.choose_spec) (lookup_iff.mp hit)]
  next absent =>
    exact ⟨by simp,fun h => False.elim (absent ⟨_,h⟩)⟩

theorem close (nonces : List Bytes) (l g : Nat) (S : Support) (ks : Bytes → List Key)
    (cover : ∀ nonce ∈ nonces, ∀ m k, lookup nonce l g m = some k →
      (.blake,m) ∈ S → k ∈ ks nonce) :
    ∃ S' : Support, S ⊆ S' ∧ ∀ nonce ∈ nonces,
      (Manifest.mk nonce l g S' (ks nonce)).Closed := by
  let add := nonces.flatMap fun nonce => (ks nonce).filterMap (address nonce l g)
  refine ⟨S ++ add,fun _ mem => List.mem_append_left _ mem,?_⟩
  intro nonce live m k found
  constructor
  · intro hit
    rcases List.mem_append.mp hit with old|added
    · exact cover nonce live m k found old
    obtain ⟨other,_,inside⟩ := List.mem_flatMap.mp added
    obtain ⟨j,mem,pair⟩ := List.mem_filterMap.mp inside
    obtain ⟨rfl,rfl⟩ := same_key found (at_address.mp pair)
    exact mem
  · intro mem
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨nonce,live,
      List.mem_filterMap.mpr ⟨k,mem,at_address.mpr found⟩⟩)

#print axioms extend
#print axioms close
end
end No.ProtectedXof
