import GoldEnvelopeAccept
import GoldEmission

/- An accepting padded branch or an explicit refusal on the observed
   public streams. The salts, replies and openings all come from the
   same arithmetic draw. -/
namespace No.GoldHonest
open ProtectedPrefix Encoding GoldEnvelope
open ProtectedSetup (Limits Chosen script)
open ProtectedPrivacy (run)
open ProtectedWeights (streams)
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
open GoldLateActual (observation)
open ProtectedWire.Shape (Parts serialize)
open Goldilocks (F)
open SaltedBatch (Coins)
noncomputable section

variable {P : Record.Plan} {sel : Selection} {u : Field sel}
  (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
  (z : List LateMask.Coin → ScalarView.Script.Data F)
  (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots) (x : (script lim ok).Input)
  (c : Coins) (nonce : p.nonce.length = 32)

def rows :=
  let a := (run p lim ok).c
  a.p.committed z data a.codec x

def ids := (streams p P sel u).ids rs (observation p lim ok z data rs x)

def packets : SaltedBatch.Schedule.View :=
  let a := (run p lim ok).c
  let s := ProtectedBatch.schedule (height P) (gold P)
  let pick := a.openings.pick rs (observation p lim ok z data rs x)
  (s.select pick).packets c (rows p lim ok z data x) c.opened

def output := ProtectedWeights.bytes p P sel u rs (observation p lim ok z data rs x)
  (packets p lim ok z data rs x c)

private theorem packet_eq :
    let pair := ids p lim ok z data rs x
    packets p lim ok z data rs x c =
      ((geometry p sel nonce lim).batch pair.1 pair.2).packets c (rows p lim ok z data x) c.opened := by
  unfold packets observation
  dsimp only
  rw [ProtectedPrivacy.actual p lim ok rs z data x]
  rfl

private theorem five (rs : Roots) (count : rs.length = 5) :
    rs.map word = [word (rs[0]?.getD 0),word (rs[1]?.getD 0),word (rs[2]?.getD 0),
      word (rs[3]?.getD 0),word (rs[4]?.getD 0)] := by
  rcases rs with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_|_⟩⟩⟩⟩⟩ <;> first | rfl | simp at count

include nonce in
theorem size (parts : Parts) (sent : serialize (packets p lim ok z data rs x c) = some parts) :
    GoldParts.Bounded parts := by
  rw [packet_eq p lim ok z data rs x c nonce] at sent
  let d := streams p P sel u
  let o := observation p lim ok z data rs x
  let shape := geometry p sel nonce lim
  refine GoldParts.actual shape _ _ c _ c.opened
    (Nat.le_of_eq (d.late rs o).count) (Nat.le_of_eq (d.early rs o).count) ?_ sent
  exact shape.payload_size (script lim ok) ((layout P).latePoint sel) (layout P).earlyPoint z data x

def Sent (parts : Parts) :=
  let pair := ids p lim ok z data rs x
  (geometry p sel nonce lim).sendAll (fun m => p.hash.b3 m 32) c
    (rows p lim ok z data x) pair.1 pair.2 = some parts

private theorem native_roots {v : ScalarView.Script.Late sel} {n : Native sel}
    (hit : native p P sel u rs v = some n) :
    n.packet.trace = word (rs[1]?.getD 0) ∧ n.packet.mask = word (rs[2]?.getD 0) := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact ⟨rfl,rfl⟩

variable {n : Native sel} {parts : Parts}

theorem nativeTables (width : NativeMerkle.Proper p.hash) (count : rs.length = 5)
    (matchRoots : parts.roots = rs.map word) (sent : Sent p lim ok z data rs x c nonce parts)
    (hit : native p P sel u rs (observation p lim ok z data rs x).1 = some n) :
    GoldLateAccept.Tables p.hash p.nonce n.packet n.transcript (height P+1) parts.native
      (GoldLateActual.trace lim ok data x) x.2.2.1.val (GoldLateActual.auxiliary lim ok x) := by
  obtain ⟨_,same,_⟩ := native_layers p P sel u rs _ width lim.native ok.nz hit []
  let pair := ids p lim ok z data rs x
  change n.transcript.ids = pair.1 at same
  have nonempty : n.transcript.ids ≠ [] := by
    rw [same]
    have eq : pair.1.length = 512 := (ProtectedWeights.streams p P sel u |>.late rs _).count
    intro bad
    rw [bad] at eq
    contradiction
  change (geometry p sel nonce lim).sendAll _ c _ pair.1 pair.2 = _ at sent
  rw [← same] at sent
  apply GoldHonestBatch.native (p:=geometry p sel nonce lim) (packet:=n.packet)
    (t:=n.transcript) width sent nonempty
  · obtain ⟨left,right⟩ := native_roots p rs hit
    rw [matchRoots,five rs count,left,right]
  · exact fun i _ => (GoldLateActual.committed p lim ok z data rs x n hit i).1
  · exact fun i _ => (GoldLateActual.committed p lim ok z data rs x n hit i).2

private theorem encoded (p : Prefix) (rs : Roots) (w : SaltedBatch.Word) :
    let k := keys p rs
    k.first.val = word (rs[0]?.getD 0) ∧ k.last.val = word (rs[3]?.getD 0) ∧
    (NativeMerkle.pin (word w)).val = word w := by
  simp [keys,NativeMerkle.pin,word,little_length]

variable {ctx : Bytes} {out : GoldFriBuild.Output}

theorem earlyRead (width : NativeMerkle.Proper p.hash) (count : rs.length = 5)
    (matchRoots : parts.roots = rs.map word) (sent : Sent p lim ok z data rs x c nonce parts)
    (len : ctx.length = 32)
    (weights : GoldMix.weights p.hash.b3 ctx (keys p rs) =
      some (ProtectedWeights.early p P sel u rs (observation p lim ok z data rs x).1))
    (built : GoldFriBuild.build p.hash.b3 (2^gold P) (GoldMix.context p.hash.b3 ctx (keys p rs))
      (observation p lim ok z data rs x).2.2.2.1 = some out)
    (same : (ids p lim ok z data rs x).2 = out.ids)
    (req : GoldRequest.deriveScalar P (GoldRequest.spares P) sel n.transcript
      (observation p lim ok z data rs x).1.1.atOutside =
      some (GoldMixActual.spec P sel u (observation p lim ok z data rs x))) :
    ∃ pkt, GoldMix.readChecked p.hash.b3 2048
      (GoldMixActual.spec P sel u (observation p lim ok z data rs x)) ctx (keys p rs)
      (GoldFriRead.stream p.hash.b3 (2^gold P) out ++ parts.gold) = some pkt := by
  let o := observation p lim ok z data rs x
  let s := GoldMixActual.spec P sel u o
  let w := GoldMix.width 2048 s
  let k := keys p rs
  let root := NativeMerkle.pin (word (rs[4]?.getD 0))
  let pair := ids p lim ok z data rs x
  have small : w < 2^18 := by
    have := lim.early
    change max (GoldRequest.scalarBytes P) 231 + 2048 < 2^18
    omega
  have active : out.ids ≠ [] := by
    have a := (GoldFriBuild.dimensions built).2
    intro bad
    rw [bad] at a
    contradiction
  have roots : parts.roots =
      [k.first.val,word (rs[1]?.getD 0),word (rs[2]?.getD 0),k.last.val,root.val] := by
    obtain ⟨left,right,mask⟩ := encoded p rs (rs[4]?.getD 0)
    rw [matchRoots,five rs count]
    simp only [root,k,left,right,mask]
  change (geometry p sel nonce lim).sendAll _ c _ pair.1 pair.2 = _ at sent
  change pair.2 = out.ids at same
  rw [same] at sent
  have dep : EarlyGeometry.depth w = gold P := (requestSize (o:=o) req).2
  obtain ⟨t,M,vector,bits,helpers,blind⟩ := GoldMixActual.actual p lim ok z data rs x
  have packet := GoldHonestBatch.gold (p:=geometry p sel nonce lim) (keys:=k)
    (root:=root) (bits:=GoldMixHonest.bits w t) (helper:=GoldMixHonest.helpers w t)
    (mask:=GoldMixHonest.mask w M) width sent active rfl rfl roots
    (fun i _ => bits i) (fun i _ => helpers i) (fun i _ => blind i)
  change o.2.2.2.1 = GoldMixHonest.vector s _ t M at vector
  change GoldFriBuild.build _ _ _ o.2.2.2.1 = _ at built
  rw [← dep,vector] at built
  rw [← dep]
  apply GoldMixHonest.accepted (s:=s) (roots:=k) (t:=t) (M:=M)
    width len small rfl rfl weights built
  change GoldHonestBatch.Gold _ _ (EarlyGeometry.depth w) _ _ _ _ _
  rw [dep]
  exact packet

private theorem active_bound (pub : Public p P) : GoldRequest.active P ≤ 16384 := by
  have cap := pub.supported
  simp only [Compare.supported,Bool.and_eq_true,decide_eq_true_eq] at cap
  let p := MaskedSound.layout P
  exact Nat.le_trans (AffinePartition.active_order p.plan p.allow).1.length_le
    (Nat.le_trans (List.length_filterMap_le _ _) cap.1.2)

private theorem hash_length (width : NativeMerkle.Proper p.hash)
    {v : ScalarView.Script.Late sel} (hit : commitment p P sel u rs v = some ctx) :
    ctx.length = 32 := by
  obtain ⟨n,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  unfold GoldRotatedLate.context at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact width _

-- Staged premises on one public suite and one precommitted assignment.
-- The equality is on actual leaf/parent calls, not a premise that either
-- verifier accepts a proof or that the queried arithmetic gates pass.
structure Branch : Prop where
  publicPlan : Public p P
  width : NativeMerkle.Proper p.hash
  selected : field p P (rs[0]?.getD 0) = some sel
  point : outside p P sel (rs[0]?.getD 0) (rs[1]?.getD 0) (rs[2]?.getD 0) = some u
  pinned : rs = (geometry p sel nonce lim).base.commit c (rows p lim ok z data x) c.opened
  consistent : (geometry p sel nonce lim).Consistent (fun b => p.hash.b3 b 32) c
    (rows p lim ok z data x)

theorem aligned (branch : Branch p lim ok z data rs x c nonce) :
    rs.length = 5 ∧ ∃ b,
      serialize (packets p lim ok z data rs x c) = some b ∧ b.roots = rs.map word := by
  constructor
  · rw [branch.pinned,SaltedBatch.Schedule.commit,List.length_map]; rfl
  · let s := (geometry p sel nonce lim).base
    let pick := (run p lim ok).c.openings.pick rs (observation p lim ok z data rs x)
    obtain ⟨b,hit,roots⟩ := actual_parts s rfl pick c (rows p lim ok z data x) c.opened
    exact ⟨b,hit,roots.trans (congrArg (List.map word) branch.pinned.symm)⟩

variable (branch : Branch p lim ok z data rs x c nonce)

include branch in
theorem verify {proof : Bytes}
    (fit : Fits P sel u (observation p lim ok z data rs x))
    (hit : output p lim ok z data rs x c = some proof) :
    GoldVerifier.verify p.hash p.fuel .padded p.source proof = true := by
  let o := observation p lim ok z data rs x
  obtain ⟨count,parts,sent,alignedRoots⟩ := aligned p lim ok z data rs x c nonce branch
  obtain ⟨sample,weights,_,b,n,ctx,out,packet,first,context,built,_,same,parsed⟩ :=
    ProtectedWeights.revealed p P sel u rs o hit
  obtain rfl := Option.some.inj (sent.symm.trans packet)
  have transport : Sent p lim ok z data rs x c nonce parts := by
    dsimp only [Sent]
    rw [ProtectedWire.Shape.wire _ _ _ _ _ _ branch.consistent]
    rwa [packet_eq p lim ok z data rs x c nonce] at sent
  obtain ⟨_,_,_,_,_,_,_,initial,within,_⟩ := GoldProtocol.canonical parsed
  obtain ⟨late,commit,ws⟩ := Option.bind_eq_some_iff.mp weights
  have sameCtx : GoldMix.context p.hash.b3 late (keys p rs) = ctx := by
    unfold GoldEnvelope.context at context
    rw [commit] at context
    exact Option.some.inj context
  rw [← sameCtx] at built
  have width := branch.width
  have tables := nativeTables p lim ok z data rs x c nonce width count alignedRoots transport first
  have valid := GoldLateActual.verify p lim ok z data rs x width nonce
    (active_bound p branch.publicPlan) initial within branch.selected branch.point first commit sample tables
  have req := request_exact p rs fit first
  obtain ⟨pkt,early⟩ := earlyRead p lim ok z data rs x c nonce width count alignedRoots
    transport (hash_length p rs width commit) ws built same req
  exact accepted (o:=o) branch.publicPlan parsed valid req early

-- The external size check covers the actual streams. There is no
-- assumption that unused requests or even the selected requests win
-- a rejection sampler.
include branch in
theorem complete (width : ∀ m n, (p.hash.b3 m n).length = n)
    (fit : Fits P sel u (observation p lim ok z data rs x)) :
    (∃ proof, output p lim ok z data rs x c = some proof ∧
      GoldVerifier.verify p.hash p.fuel .padded p.source proof = true) ↔
    ¬GoldEnvelope.Refused p P sel u rs (observation p lim ok z data rs x) := by
  obtain ⟨count,b,sent,matchRoots⟩ := aligned p lim ok z data rs x c nonce branch
  have bound := size p lim ok z data rs x c nonce b sent
  have opens := GoldEnvelope.emits_iff width lim fit nonce ok.nz bound sent count matchRoots
  rw [← opens,Option.isSome_iff_exists]
  exact ⟨fun ⟨b,h,_⟩ => ⟨b,h⟩,fun ⟨b,h⟩ =>
    ⟨b,h,verify p lim ok z data rs x c nonce branch fit h⟩⟩

-- Specialize to the producer in ProtectedPrivacy.real. The only
-- arithmetic premise is a checked assignment on the compiled plan.
theorem honest (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (checked : Record.check (Compare.compile P) r.inputs = true)
    (width : ∀ m n, (p.hash.b3 m n).length = n) (len : x.2.1.length = 3) :
    let a := (run p lim ok).c
    let z := a.witness r valid
    let data := a.data r
    Branch p lim ok z data rs x c nonce →
      ((∃ proof, output p lim ok z data rs x c = some proof ∧
        GoldVerifier.verify p.hash p.fuel .padded p.source proof = true) ↔
      ¬GoldEnvelope.Refused p P sel u rs (observation p lim ok z data rs x)) := by
  intro a z data bound
  exact complete p lim ok z data rs x c nonce bound width
    (fits p lim ok z data rs x (a.represents r checked) (a.honest r valid len))

-- The output above is a member of the exact pre-mixture population used
-- by the proof simulator, including the possibility of a public refusal.
theorem member (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (sample : x ∈ (run p lim ok).c.p.inputs (run p lim ok).c.rand (LateMask.raw 3))
    (salt : c.opened ∈ (ProtectedBatch.schedule (height P) (gold P)).independent) :
    let a := (run p lim ok).c
    let z := a.witness r valid
    let data := a.data r
    Branch p lim ok z data rs x c nonce →
      output p lim ok z data rs x c ∈ a.real r valid c.labels c.background c.node := by
  intro a z data bound
  refine List.mem_flatMap.mpr ⟨x,sample,List.mem_flatMap.mpr ⟨c.opened,salt,?_⟩⟩
  refine List.mem_map.mpr ⟨c.opened,salt,?_⟩
  rw [bound.pinned]
  rfl

private theorem included {I A : Type} {is : List I} {f : I → List A}
    {i : I} {b : A} (live : 0 < (DependentMixture.mix is f).length)
    (index : i ∈ is) (hit : b ∈ f i) : b ∈ DependentMixture.mix is f := by
  rw [DependentMixture.size] at live
  have notEmpty : DependentMixture.pad (DependentMixture.width is f) (f i) ≠ [] := by
    intro eq
    have zero := (DependentMixture.fiber f index).1.symm
    rw [eq,List.length_nil] at zero
    rw [zero,Nat.mul_zero] at live
    contradiction
  refine List.mem_flatMap.mpr ⟨i,index,?_⟩
  unfold DependentMixture.pad at *
  generalize DependentMixture.width is f / (f i).length = k at notEmpty ⊢
  cases k with
  | zero => exact False.elim (notEmpty rfl)
  | succ j =>
    rw [List.replicate_succ,List.flatten_cons]
    exact List.mem_append_left _ hit

-- Continue through the public field and point branches and the
-- equal-mass mixture over all occupied label tables.
theorem released (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (checked : Record.check (Compare.compile P) r.inputs = true)
    (sample : x ∈ (run p lim ok).c.p.inputs (run p lim ok).c.rand (LateMask.raw 3))
    (salt : c.opened ∈ (ProtectedBatch.schedule (height P) (gold P)).independent)
    (labels : c.labels ∈ (ProtectedBatch.schedule (height P) (gold P)).independent) :
    let a := (run p lim ok).c
    let z := a.witness r valid
    let data := a.data r
    Branch p lim ok z data rs x c nonce →
      output p lim ok z data rs x c ∈ ProtectedPrivacy.real p lim r valid c.background c.node := by
  intro a z data bound
  let setup := ProtectedPrivacy.scripts p lim
  let net := protocol p P setup
  let schedule := ProtectedBatch.schedule (height P) (gold P)
  have prior := member p lim ok rs x c nonce r valid sample salt bound
  have live := (ProtectedPrefix.privacy p P setup r valid checked c.background c.node).1
  have committed : schedule.roots c.labels c.node = rs :=
    (schedule.commit_eq c (rows p lim ok z data x) c.opened).symm.trans bound.pinned.symm
  have ran : setup.build sel u = some (run p lim ok) := by
    simp [setup,ProtectedPrivacy.scripts,ProtectedPrivacy.scriptsWith,ok,run]
  let b := output p lim ok z data rs x c
  let t := ProtectedSelection.Report.done rs sel (PrimeField.val sel.field u) b
  refine List.mem_map.mpr ⟨t,included live labels ?_,rfl⟩
  change t ∈ net.path (schedule.roots c.labels c.node)
    (fun _ _ a => a.c.real r valid c.labels c.background c.node)
  rw [committed]
  simp only [net,ProtectedSelection.Protocol.path,protocol,bound.selected,bound.point,ran]
  exact List.mem_map.mpr ⟨b,prior,rfl⟩

#print axioms nativeTables
#print axioms earlyRead
#print axioms verify
#print axioms complete
#print axioms honest
#print axioms member
#print axioms released
end
end No.GoldHonest
