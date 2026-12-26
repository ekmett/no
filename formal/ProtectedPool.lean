import ProtectedManifest
import ProtectedOrdinary
import ProverBytes

/- The same finite raw support for every nonce in a finite population.
   Typed support includes every possible occupied leaf, all requested
   extra keys, and the keys of recognized raw queries. -/
namespace No.ProtectedXof
open Encoding NativeRaw
open ProtectedPrefix (Prefix height gold)
open ProverBytes.Draw (copiesOf)
open SaltedBatch (Key Schedule)
noncomputable section
set_option exponentiation.threshold 520

namespace Manifest
variable {A : Type} (d : Manifest) (s : Schedule) (fuel : Nat)

-- For projection onto a prescribed set of messages we need only the
-- forward coverage condition. A single world answers all widths.
theorem project (cover : d.Covers) (nd : d.leaves.Nodup) (observe : NativeFri.Suite → A)
    (reads : ∀ a b, (∀ e m, (e,m) ∈ d.support → ∀ n,
      NativeJoint.stream a e m n = NativeJoint.stream b e m n) → observe a = observe b) :
    ((d.pool s fuel).map (fun w => observe (d.installed w))).Perm
      ((d.pool s fuel).map (fun w => observe (NativeWorld.hashes w.1))) := by
  have law := (d.perm s fuel cover nd).map (fun w => observe (NativeWorld.hashes w.1))
  rw [List.map_map] at law
  have one (w : World) : observe (d.installed w) = observe (NativeWorld.hashes (d.swap w).1) :=
    reads _ _ (fun e m hit n => d.stream w e m n hit)
  rw [funext one]
  exact law

theorem copies (closed : d.Closed) (nd : d.leaves.Nodup) :
    let k := (SaltedOracle.population s d.leaves).length
    0 < k ∧ ((d.pool s fuel).map d.installed).Perm
      (copiesOf k ((NativeWorld.pool d.support fuel).map NativeWorld.hashes)) := by
  constructor
  · rw [SaltedOracle.size]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  apply (d.uniform s fuel closed nd).trans
  have swapped := MaskedView.swap (NativeWorld.pool d.support fuel)
    (SaltedOracle.population s d.leaves) (fun x _ => NativeWorld.hashes x)
  simp only [pool,List.map_flatMap,List.map_map,Function.comp_def]
  simpa only [List.flatMap_def,List.map_const',copiesOf] using swapped
end Manifest

-- A witness, a selected field and the adaptive queries cannot change
-- these supports. The entire installed suite has the ordinary table law.
theorem ordinary (P : Record.Plan) (nonces : List Bytes) (S : Support) (extra : List Key) :
    ∃ (S' : Support) (keys : Bytes → List Key), S ⊆ S' ∧ ∀ nonce ∈ nonces,
      let d : Manifest := ⟨nonce,height P,gold P,S',keys nonce⟩
      extra ⊆ keys nonce ∧ (keys nonce).Nodup ∧ d.Closed ∧
      (∀ (p : Prefix) (i : ProtectedOracle.Instance p P),
        SaltedOracle.Covers (ProtectedCausal.base P) (keys nonce) i.salts i.rows) ∧
      ∀ (fuel horizon : Nat) (source : String),
        let worlds := d.pool (ProtectedCausal.base P) horizon
        let install := fun w : World => (ProtectedOracle.Instance.install
          ⟨NativeWorld.hashes w.1,fuel,source,nonce⟩ P w.2.2).hash
        ∃ k, 0 < k ∧ (worlds.map install).Perm
          (copiesOf k ((NativeWorld.pool S' horizon).map NativeWorld.hashes)) := by
  obtain ⟨initial,_,extraIn,live⟩ := ProtectedCausal.manifest P extra
  obtain ⟨ks,valid,cover⟩ := extend nonces (height P) (gold P) S initial
  obtain ⟨S',sub,complete⟩ := close nonces (height P) (gold P) S ks cover
  refine ⟨S',ks,sub,?_⟩
  intro nonce mem d
  obtain ⟨nd,more⟩ := valid nonce mem
  refine ⟨extraIn.trans more,nd,complete nonce mem,?_,?_⟩
  · intro p i labels a ha
    exact more (live p i.plan.limits i.nonce i.witness i.valid i.tape
      (ProtectedOracle.parents p) i.salts labels a ha)
  intro fuel horizon source worlds install
  exact ⟨_,d.copies _ horizon (complete nonce mem) nd⟩

#print axioms Manifest.project
#print axioms Manifest.copies
#print axioms ordinary
end
end No.ProtectedXof
