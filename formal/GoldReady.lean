import GoldAvailable
import GoldParts

/- Account for the exact native and cubic prefixes, the 512 paired
   scalar queries per layer and the two protected payload slices. -/
namespace No.GoldEnvelope
open Encoding HonestFri ProtectedPrefix
open ProtectedDraws (start nativeDraw)
open ProtectedWire.Shape (Parts)
open SaltedBatch.Schedule (Roots)
open ScalarView.Script (Late)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open GoldCubic (E)
noncomputable section

open GoldParts (Bounded)

private theorem flat {xs : List Bytes} (width : ∀ x ∈ xs, x.length = 32) :
    xs.flatten.length = xs.length * 32 := by
  rw [List.length_flatten,List.map_congr_left (g:=fun _ => 32) width,
    List.map_const',List.sum_replicate_nat]

private theorem head_size {sel : Selection} (t : NativeFri.Transcript sel.field)
    (v : PaddingMask.Column → Field sel) (size : ∀ x ∈ t.roots, x.length = 32) :
    (GoldRotatedLate.nativePrefix t v).length = (9+t.roots.tail.length)*32 := by
  have a : (GoldRotatedLate.threeBytes v).length = 96 := by
    change ([v .x,v .y,v .z].flatMap (CausalFri.emit sel.field)).length = 96
    simp [CausalFri.emit,little_length]
  have b : (GoldRotatedLate.rowBytes t.claim).length = 160 := by
    change (BatchBytes.rowBytes (CausalFri.emit sel.field) t.claim).length = 160
    simp [BatchBytes.rowBytes,CausalFri.emit,little_length]
  have c := flat (xs:=t.roots.tail) (fun x hx => size x (List.mem_of_mem_tail hx))
  rw [GoldRotatedLate.nativePrefix,List.length_append,List.length_append,List.length_append,a,b,c]
  change 96 + 160 + _ + (CausalFri.emit sel.field t.terminal).length = _
  rw [CausalFri.emit,little_length]
  omega

variable {p : Prefix} {P : Record.Plan} {sel : Selection} {u : Field sel}
  {ids : Roots} {v : Late sel} {parts : Parts}

private theorem cubic_length (x : E) : (GoldMerkle.cubic.emit x).length = 24 := by
  rw [GoldMerkle.cubic_bytes]
  simp [little_length]

theorem scalar_size {k : Nat} (lim : k ≤ 18) {hash : GoldFri.Hash}
    {out : GoldFriBuild.Output} {ctx : Bytes} {V : E → E}
    (done : GoldFriBuild.build hash (2^k) ctx V = some out) :
    let stream := GoldFriRead.stream hash (2^k) out
    0 < stream.length ∧ stream.length ≤ 2490168 ∧ stream.length % 8 = 0 := by
  let g := GoldFri.generator ((2^k : Nat).log2+1)
  let h := GoldFriBuild.hashes hash
  have dims := GoldFriBuild.dimensions done
  rw [Nat.log2_two_pow] at dims
  have rounds : (betas out.t).length ≤ 19 := by
    rw [dims.1]
    exact Nat.add_le_add_right lim 1
  have tail := GoldSizes.early h (GoldFriBuild.sized hash) _ dims.2 g GoldFri.shift out.t
    _ cubic_length rounds
  have lens := later_roots (h:=h) (GoldFriBuild.sized hash) g GoldFri.shift out.t
  have count := (dimensions h out.ids g GoldFri.shift out.t).2.2
  have pre := flat lens
  rw [count] at pre
  dsimp only [GoldFriRead.stream,GoldFriBuild.prefixBytes,GoldFriRead.body]
  rw [List.length_append,List.length_append,cubic_length,pre]
  unfold h g at tail
  omega

theorem early_size (lim : ProtectedSetup.Limits P) {hash : GoldFri.Hash}
    {out : GoldFriBuild.Output} {ctx : Bytes} {V : E → E}
    (done : GoldFriBuild.build hash (2^gold P) ctx V = some out) :
    let stream := GoldFriRead.stream hash (2^gold P) out
    0 < stream.length ∧ stream.length ≤ 2490168 ∧ stream.length % 8 = 0 :=
  scalar_size (depth_bounds lim).2 done

theorem late_size (width : NativeMerkle.Proper p.hash) (lim : ProtectedSetup.Limits P)
    (nz : (layout P).shift sel ≠ 0) {n : Native sel}
    (done : native p P sel u ids v = some n) :
    n.packet.trace.length = 32 ∧ n.packet.mask.length = 32 ∧
      n.packet.initial.length = 32 ∧ 9*32 ≤ n.packet.proof.length ∧
      n.packet.proof.length ≤ 1507328 ∧ n.packet.proof.length % 32 = 0 := by
  unfold native at done
  obtain ⟨d,hd,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨tape,ht,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨ws,_,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  let g := generator sel (GoldRequest.active P+2049)
  let z := (layout P).shift sel
  let V := v.2.1
  let a := AdaptiveScaled.head v.1
  let l := height P
  let pin := start p P ids
  let t := GoldLateHonest.transcript p.hash sel pin d l g z a.1 V tape u ws
  let h := GoldLateHonest.scheme p.hash sel.field pin d l
  let f := GoldLateHonest.folded sel l g z V tape
  let b := batches (CausalFri.emit sel.field) (HonestFri.scalar h tape.ids g z f)
  have cert := ProtectedDraws.Profile.cert P sel lim.native
  rw [Nat.pow_succ'] at cert
  unfold nativeDraw at ht
  rw [hd] at ht
  have ran : GoldLateHonest.draw p.hash p.fuel sel pin d l g z a.1 V = some tape := ht
  have first : t.header.initial.length = 32 :=
    (GoldLateHonest.prefix_read (u:=u) (weights:=ws) width cert nz ran a.2 []).2.1
  have rounds : (betas f).length = l+1 :=
    (congrArg List.length (GoldLateHonest.replay cert nz ran).1).trans tape.depth
  have cap : l ≤ 15 := by
    unfold l height
    have positive : 0 < rows P := Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_max_left ..)
    have := (Nat.log2_lt (n:=rows P) (k:=16) (by omega)).mpr (by have := lim.native; omega)
    omega
  have sized (k : Nat) : Sized (h.scalar k) := NativeHeader.sized width sel.field _ _ _
  have lens : ∀ x ∈ t.roots, x.length = 32 := later_roots sized g z f
  have count : t.roots.length = l+1 := (dimensions h tape.ids g z f).2.2.trans rounds
  have top := head_size (sel:=sel) t a.2 lens
  rw [List.length_tail,count,Nat.add_sub_cancel] at top
  have tail : b.length ≤ 1506560 ∧ b.length % 32 = 0 :=
    GoldSizes.late h sized tape.ids tape.count g z f (CausalFri.emit sel.field)
      (fun x => little_length ..) (by omega)
  refine ⟨little_length ..,little_length ..,first,?_⟩
  change 9*32 ≤ (GoldRotatedLate.nativePrefix t a.2 ++ b).length ∧
    (GoldRotatedLate.nativePrefix t a.2 ++ b).length ≤ 1507328 ∧
    (GoldRotatedLate.nativePrefix t a.2 ++ b).length % 32 = 0
  rw [List.length_append,top]
  omega

private theorem frame_length (r : Bytes) (f : GoldProtocol.Frame) (width : r.length = 32)
    (nonce : f.nonce.length = 32) (first : f.early.length = 32)
    (tr : f.late.trace.length = 32) (aux : f.late.mask.length = 32)
    (ini : f.late.initial.length = 32) (helper : f.helper.length = 32)
    (blind : (f.mask.getD []).length = 32) :
    (GoldProtocol.emit .padded r f).length = 281 + f.late.proof.length + f.opening.length := by
  simp only [GoldProtocol.emit,List.length_append,little_length,nonce,first,tr,aux,ini,helper,blind]
  change ("NO-GOLD-EXPERIMENT-3".toUTF8.data.toList ++ (UInt8.ofNat 1 :: r)).length +
    32+32+32+32+32+4+f.late.proof.length+32+32+f.opening.length = _
  rw [List.length_append,List.length_cons,width]
  have magic : "NO-GOLD-EXPERIMENT-3".toUTF8.data.toList.length = 20 := by decide
  omega

-- The same maximum byte counts as certificate_limits in the writer.
theorem limits (width : NativeMerkle.Proper p.hash) (lim : ProtectedSetup.Limits P)
    (nonce : p.nonce.length = 32) (nz : (layout P).shift sel ≠ 0) (small : Bounded parts)
    {n : Native sel} {ctx : Bytes} {out : GoldFriBuild.Output} {V : E → E}
    (hit : native p P sel u ids v = some n)
    (built : GoldFriBuild.build p.hash.b3 (2^gold P) ctx V = some out) :
    let f := assemble p P sel ids parts n out
    f.late.proof.length ≤ 2392000 ∧ f.opening.length ≤ 4923096 ∧
    (GoldProtocol.emit .padded (raw p) f).length ≤ 7315377 ∧
    f.Fits .padded (raw p) := by
  intro f
  obtain ⟨tr,aux,ini,lo,hi,multiple⟩ := late_size width lim nz hit
  obtain ⟨positive,cap,aligned⟩ := early_size lim built
  obtain ⟨a,b,c,d⟩ := small
  have data : (raw p).length = 32 := width _
  have first : f.early.length = 32 := little_length ..
  have helper : f.helper.length = 32 := little_length ..
  have blind : (f.mask.getD []).length = 32 := little_length ..
  have bytes := frame_length (raw p) f data nonce first tr aux ini helper blind
  have native_len : f.late.proof.length = n.packet.proof.length + parts.native.length :=
    List.length_append
  have early_len : f.opening.length =
      (GoldFriRead.stream p.hash.b3 (2^gold P) out).length + parts.gold.length := List.length_append
  refine ⟨by omega,by omega,by omega,by omega,data,nonce,first,tr,aux,ini,by omega,by omega,
    helper,by simp [f,assemble],?_,?_,by omega,by omega⟩
  · intro y mem
    cases mem
    exact blind
  · change 9*32 ≤ _
    omega

#print axioms limits
end
end No.GoldEnvelope
