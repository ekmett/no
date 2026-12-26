import GoldFinalMerkle

/- The successful-file audit rereads the native FRI, trace and auxiliary
   Merkle openings. Their receiver heights bound the replay traffic. -/
namespace No.GoldFinalMerkle
open Encoding MerklePrefix GoldLateReplay
open NativeProjection (Selection)

variable {hash : NativeFri.Suite} (proper : NativeMerkle.Proper hash)

private theorem chain_size (sel : Selection) (ids : List Nat)
    (ls : BatchBytes.Layers (PrimeField.Residue sel.field)) :
    (layers proper sel ids ls).length ≤ 2^(ls.rounds+3) := by
  induction ls with
  | last => exact Nat.zero_le _
  | step _ _ _ tail ih =>
    rw [layers,List.length_append]
    refine Nat.le_trans (Nat.add_le_add (MerkleCalls.count _ _ _ _ _) ih) ?_
    have lt : (NativeMerkle.scalar sel.passed (tail.rounds+2)).schema.height ≤ tail.rounds+2 :=
      Nat.min_le_left _ _
    rw [BatchBytes.Layers.rounds,show tail.rounds+1+3 = tail.rounds+3+1 by omega,
      Nat.pow_succ 2 (tail.rounds+3),Nat.mul_two]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _

private theorem three {A B : Type} {sel : Selection} {ids signs : List Nat}
    {ls : BatchBytes.Layers (PrimeField.Residue sel.field)} {f : Schema A} {g : Schema B}
    {a : BatchBytes.Batch A} {b : BatchBytes.Batch B}
    (low : ls.rounds ≤ 16) (left : f.height ≤ 17) (right : g.height ≤ 17) :
    (layers proper sel ids ls ++
      (batch proper f signs a ++ batch proper g signs b)).length ≤ 2^20 := by
  rw [List.length_append,List.length_append]
  refine Nat.le_trans (Nat.add_le_add (chain_size proper _ _ _)
    (Nat.add_le_add (MerkleCalls.count ..) (MerkleCalls.count ..))) ?_
  have first : 2^(ls.rounds+3) ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
  have second : 2^(f.height+1) ≤ 2^18 := Nat.pow_le_pow_right (by decide) (by omega)
  have third : 2^(g.height+1) ≤ 2^18 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem plain_size (packet : GoldLate.Packet) (r : GoldLate.Result)
    (small : r.transcript.betas.length ≤ 16) :
    (GoldLate.digests proper packet r).length ≤ 2^20 := by
  unfold GoldLate.digests collect
  dsimp only
  split
  · exact Nat.zero_le _
  rename_i opened tail parsed
  split
  · exact Nat.zero_le _
  refine three proper ?_ (Nat.min_le_right ..) (Nat.min_le_right ..)
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨ls,_⟩,read,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp parsed
  cases done
  change ls.rounds ≤ _
  rw [← (NativeMerkle.sizes ls r.transcript.ids).1,(NativeMerkle.layers_read read).1,List.length_zip]
  exact Nat.le_trans (Nat.min_le_right ..) small

private theorem padded_size (nonce : Bytes) (packet : GoldLate.Packet) (r : GoldRotatedLate.Result)
    (small : r.late.transcript.roots.length ≤ 16) :
    (GoldRotatedLate.digests proper nonce packet r).length ≤ 2^20 := by
  unfold GoldRotatedLate.digests
  split
  · exact Nat.zero_le _
  rename_i opened parsed
  refine three proper ?_ (Nat.min_le_right ..) (Nat.min_le_right ..)
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨ls,_⟩,read,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp parsed
  cases done
  change ls.rounds ≤ _
  rw [← (NativeMerkle.sizes ls r.late.transcript.ids).1,(NativeMerkle.layers_read read).1,List.length_zip]
  exact Nat.le_trans (Nat.min_le_left ..) small

private theorem height {n : Nat} (low : 8 ≤ n) (high : n ≤ 2^17) : n.log2 ≤ 17 := by
  apply Nat.le_of_not_gt
  intro h
  have := (Nat.le_log2 (by omega : n ≠ 0)).mp (show 18 ≤ n.log2 from h)
  omega

theorem late_cost {fuel : Nat} {m : GoldProtocol.Mode} {P : Record.Plan} {source : String}
    {b : Bytes} {v : GoldLink.View}
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source b v) :
    (digests proper m v).length ≤ 2^20 ∧
    (v.run.late.transcript.roots.zip v.run.late.transcript.betas).length ≤ 16 := by
  have call := GoldReplay.routedGeneral parsed read
  cases m with
  | plain =>
    rw [List.length_zip]
    suffices small : v.run.late.transcript.betas.length ≤ 16 from
      ⟨plain_size proper _ _ small,Nat.le_trans (Nat.min_le_right ..) small⟩
    obtain ⟨_,_,_,_,_,derive⟩ := GoldLate.sources (GoldProtocol.plain call).1
    obtain ⟨len,rate⟩ := NativeMerkle.derived_lengths derive
    obtain ⟨low,high,_⟩ := NativeFri.parse_size (NativeFri.sources derive).2.1
    change v.run.reply.late.transcript.betas.length ≤ 16
    rw [len,rate]
    have := height low high
    omega
  | padded =>
    rw [List.length_zip]
    suffices small : (GoldReplay.rotated v).late.transcript.roots.length ≤ 16 from
      ⟨padded_size proper _ _ _ small,Nat.le_trans (Nat.min_le_left ..) small⟩
    have valid := GoldReplay.padded call
    obtain ⟨low,high,_⟩ := GoldRotatedLate.domain valid
    obtain ⟨_,_,_,_,_,derive⟩ := GoldRotatedLate.sources valid
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pre,_⟩ := GoldRotatedLate.derived derive
    obtain ⟨_,_,ds,_,size,roots,_⟩ := pre
    rw [roots,List.length_cons,NativeMerkle.many_length size]
    have := height low high
    omega

theorem late_traffic {fuel : Nat} {m : GoldProtocol.Mode} {P : Record.Plan} {source : String}
    {b : Bytes} {v : GoldLink.View}
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source b v) :
    (digests proper m v).length ≤ 2^20 :=
  (late_cost proper parsed read).1

#print axioms late_traffic
end No.GoldFinalMerkle
