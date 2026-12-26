import GoldPlainPins

/- Vary any one sampler stream and keep all other addresses fixed.
   The same plan, initial commitments and selection determine the
   earlier inputs in both executions, even if the stream refuses. -/
namespace No.GoldPlainStable
open Encoding (Bytes little)
open NativeFri (Suite)
open NativeProjection (Selection)
open NativeWorld (Tape hashes)
open NativeRaw (Agree)
open GoldPlain (Source Data)
open GoldRoleSeparation (Issued tag tags)
open MerklePrefix (Pin)

abbrev Sampler (m : Bytes) := Issued .late m ∨ Issued .early m

variable {P : Record.Plan} {x y : Suite} {m : Bytes}

theorem fixed (role : Sampler m) (agree : Agree x y .blake m 0)
    {g : GoldRoleSeparation.Group} {msg : Bytes} (h : Issued g msg)
    (late : g ≠ .late) (early : g ≠ .early) (n : Nat) :
    x.b3 msg n = y.b3 msg n := by
  refine agree .blake msg n (.inl ?_)
  intro same
  exact role.elim (fun r => GoldRoleSeparation.distinct h r late (Prod.mk.inj same).2)
    (fun r => GoldRoleSeparation.distinct h r early (Prod.mk.inj same).2)

theorem outer (role : Sampler m) (agree : Agree x y .blake m 0)
    {msg : Bytes} (h : Issued .outer msg) (n : Nat) : x.b3 msg n = y.b3 msg n :=
  fixed role agree h (by decide) (by decide) n

theorem merkle (role : Sampler m) (agree : Agree x y .blake m 0)
    {msg : Bytes} (h : Issued .merkle msg) (n : Nat) : x.b3 msg n = y.b3 msg n :=
  fixed role agree h (by decide) (by decide) n

private theorem public_digest {s : String} {Q : Record.Plan}
    (ok : TextRecord.decodePlan s = some Q) (role : Sampler m)
    (agree : Agree x y .blake m 0) :
    NativeProjection.digest x s = NativeProjection.digest y s := by
  have head : tag "NO-NAT-1" <+: tag s := by
    obtain ⟨more,h⟩ := ProtectedSuite.plan_start ok
    change _ <+: s.data.flatMap String.utf8EncodeChar
    rw [← h,List.flatMap_append]
    exact List.prefix_append ..
  refine agree .blake (tag s) 32 (.inl ?_)
  intro same
  rw [(Prod.mk.inj same).2] at head
  have sep : ∀ t ∈ tags .late ++ tags .early,
      ¬(tag "NO-NAT-1" <+: t ∨ t <+: tag "NO-NAT-1") := by decide
  rcases role with ⟨t,mem,pre,_⟩ | ⟨t,mem,pre,_⟩
  · exact sep _ (List.mem_append_left _ mem) (List.prefix_or_prefix_of_prefix head pre)
  · exact sep _ (List.mem_append_right _ mem) (List.prefix_or_prefix_of_prefix head pre)

theorem raw (src : Source P) (role : Sampler m) (agree : Agree x y .blake m 0) :
    GoldPlain.raw x src = GoldPlain.raw y src :=
  public_digest src.parsed role agree

theorem compiled (src : Source P) (role : Sampler m) (agree : Agree x y .blake m 0) :
    GoldPlain.compiled x P = GoldPlain.compiled y P := by
  have ok := src.supported
  simp [Compare.supported] at ok
  exact public_digest ok.2 role agree

theorem goldDigests {A : Type} (w : Nat) (c : GoldMerkle.Code A)
    (role : Sampler m) (agree : Agree x y .blake m 0) :
    GoldPlainMix.digests x w c = GoldPlainMix.digests y w c := by
  have h := GoldMerkleRoles.gold c (min (EarlyGeometry.depth w+2) 32) (Nat.min_le_right ..)
  unfold GoldPlainMix.digests MerklePrefix.Format.hashes MerklePrefix.Schema.hashes
  congr 1
  · funext row; unfold GoldFriBuild.digest
    rw [merkle role agree (h.leaf ..)]
  · funext l r; unfold GoldFriBuild.digest
    rw [merkle role agree (h.node ..)]

theorem goldPin {A : Type} (w : Nat) (c : GoldMerkle.Code A) (rows : Nat → A)
    (role : Sampler m) (agree : Agree x y .blake m 0) :
    GoldPlainMix.pin x w c rows = GoldPlainMix.pin y w c rows := by
  apply Subtype.ext
  simp only [GoldPlainMix.pin,goldDigests w c role agree]

theorem keys (w : Nat) (t : GoldMixHonest.Trace) (role : Sampler m)
    (agree : Agree x y .blake m 0) :
    GoldPlainMix.keys x w t = GoldPlainMix.keys y w t := by
  simp only [GoldPlainMix.keys,GoldPlainMix.first,GoldPlainMix.last,goldPin _ _ _ role agree]

theorem first (d : Data P) (role : Sampler m) (agree : Agree x y .blake m 0) :
    GoldPlainEarly.first x d = GoldPlainEarly.first y d :=
  goldPin _ _ _ role agree

theorem start (src : Source P) (d : Data P) (b : Pin) (role : Sampler m)
    (agree : Agree x y .blake m 0) :
    GoldPlain.start x src (GoldPlainEarly.first x d) b =
      GoldPlain.start y src (GoldPlainEarly.first y d) b := by
  rw [GoldPlain.start,GoldPlain.start,raw src role agree,compiled src role agree,first d role agree]
  apply outer role agree
  refine ⟨tag "No/gold/early-masked/v1",by decide,?_,trivial⟩
  unfold GoldProtocol.preimage
  simp only [List.append_assoc]
  exact List.prefix_append ..

theorem value (src : Source P) (d : Data P) (b : Pin) {a c : Tape} (role : Sampler m)
    (agree : Agree (hashes a) (hashes c) .blake m 0) :
    GoldPlainPins.value src d b a = GoldPlainPins.value src d b c :=
  start src d b role agree

theorem selected (pin : Bytes) (agree : Agree x y .blake m 0) :
    NativeProjection.select x pin = NativeProjection.select y pin := by
  suffices same : NativeProjection.candidate x pin = NativeProjection.candidate y pin from
    congrArg (fun f => NativeProjection.search f NativeProjection.limit 0) same
  have shake (msg : Bytes) (n : Nat) : x.shake msg n = y.shake msg n :=
    agree .shake msg n (.inl (by simp))
  funext i
  rw [NativeProjection.candidate,NativeProjection.candidate,shake]

theorem selection (src : Source P) (d : Data P) (b : Pin) {a c : Tape} (role : Sampler m)
    (agree : Agree (hashes a) (hashes c) .blake m 0) :
    NativeProjection.select (hashes a) (GoldPlainPins.value src d b a) =
      NativeProjection.select (hashes c) (GoldPlainPins.value src d b c) := by
  rw [value src d b role agree,selected _ agree]

private def checked (reply : Bytes) :=
  ((if reply.length = 32 then Except.ok reply
    else Except.error NativeFri.Error.badLength).toOption).getD []

theorem digests {A : Type} (p : PrimeField.Modulus) (size width : Nat) (row : A → Bytes)
    (role : Sampler m) (agree : Agree x y .blake m 0) :
    NativeFri.digests x p size width row = NativeFri.digests y p size width row := by
  let leaf := tag "No/merkle/row/v1" ++ little 32 p.q ++ little 8 size ++ little 8 width
  rw [NativeFri.digests,NativeFri.digests]
  congr 1
  · funext pair
    obtain ⟨i,r⟩ := pair
    let msg := leaf ++ little 8 i ++ row r
    change checked (x.b3 msg 32) = checked (y.b3 msg 32)
    apply congrArg checked
    apply merkle role agree
    apply GoldRoleSeparation.Starts.merkle
    refine ⟨tag "No/merkle/row/v1",by decide,?_⟩
    simp only [msg,leaf,List.append_assoc]
    exact List.prefix_append ..
  · funext a b
    split
    · let msg := tag "No/merkle/node/v1" ++ a ++ b
      change checked (x.b3 msg 32) = checked (y.b3 msg 32)
      apply congrArg checked
      apply merkle role agree
      apply GoldRoleSeparation.Starts.merkle
      refine ⟨tag "No/merkle/node/v1",by decide,?_⟩
      rw [show msg = tag "No/merkle/node/v1" ++ (a ++ b) from List.append_assoc ..]
      exact List.prefix_append ..
    · rfl

theorem scheme (p : PrimeField.Modulus) (pin table : Bytes) (l : Nat)
    (role : Sampler m) (agree : Agree x y .blake m 0) :
    GoldLateHonest.scheme x p pin table l = GoldLateHonest.scheme y p pin table l := by
  simp only [GoldLateHonest.scheme,CausalFri.hashes,NativeFri.commitments,GoldLateHonest.header,
    digests _ _ _ _ role agree]

theorem initial (d : Data P) (sel : Selection) (key : Bytes) (role : Sampler m)
    (agree : Agree x y .blake m 0) :
    GoldPlainLate.initial x key d sel = GoldPlainLate.initial y key d sel := by
  simp only [GoldPlainLate.initial,scheme _ _ _ _ role agree]

private def checked32 (h : Suite) (msg : Bytes) : Option Bytes := do
  let bs := h.b3 msg 32
  guard (bs.length = 32)
  return bs

private theorem wrapper (t : String) (mem : tag t ∈ tags .outer)
    (framed : ∀ n, GoldRoleSeparation.Framing .outer (tag t) n) (suffix : Bytes)
    (role : Sampler m) (agree : Agree x y .blake m 0) :
    checked32 x (tag t ++ suffix) = checked32 y (tag t ++ suffix) := by
  have hit : Issued .outer (tag t ++ suffix) :=
    ⟨tag t,mem,List.prefix_append ..,framed _⟩
  rw [checked32,checked32,outer role agree hit]

theorem table (source plan pin : Bytes) (n h bytes : Nat) (packet : GoldLate.Packet)
    (role : Sampler m) (agree : Agree x y .blake m 0) :
    GoldLate.binding x source plan pin n h bytes packet =
      GoldLate.binding y source plan pin n h bytes packet := by
  let run (hash : Suite) := do
    let profile ← checked32 hash (tag "No/gold/late-profile/v1" ++ source ++ plan ++ little 8 bytes)
    let trace ← checked32 hash (tag "No/trace/residual/v1" ++ pin ++ little 8 n ++ packet.trace)
    checked32 hash (tag "No/gold/masked-pair/v1" ++ profile ++ trace ++ little 8 h ++ packet.mask)
  change run x = run y
  simp only [run,List.append_assoc,
    wrapper "No/gold/late-profile/v1" (by decide) (fun _ => trivial) _ role agree,
    wrapper "No/trace/residual/v1" (by decide) (fun _ => trivial) _ role agree,
    wrapper "No/gold/masked-pair/v1" (by decide) (fun _ => trivial) _ role agree]

theorem binding (src : Source P) (d : Data P) (b : Pin) (sel : Selection) {a c : Tape}
    (role : Sampler m) (agree : Agree (hashes a) (hashes c) .blake m 0) :
    GoldLate.binding (hashes a) (GoldPlain.raw (hashes a) src) (GoldPlain.compiled (hashes a) P)
      (GoldPlainPins.value src d b a) (GoldRequest.active P) 0 (GoldRequest.payload P)
      (GoldPlainLate.initial (hashes a) (GoldPlainPins.value src d b a) d sel) =
    GoldLate.binding (hashes c) (GoldPlain.raw (hashes c) src) (GoldPlain.compiled (hashes c) P)
      (GoldPlainPins.value src d b c) (GoldRequest.active P) 0 (GoldRequest.payload P)
      (GoldPlainLate.initial (hashes c) (GoldPlainPins.value src d b c) d sel) := by
  rw [value src d b role agree,raw src role agree,compiled src role agree,
    initial d sel _ role agree,table _ _ _ _ _ _ _ role agree]

theorem context (packet : GoldLate.Packet) (key : Bytes)
    (role : Sampler m) (agree : Agree x y .blake m 0) :
    packet.context x key = packet.context y key := by
  let msg := tag "No/gold/late-packet/v1" ++ key ++ packet.trace ++ packet.mask ++
    packet.initial ++ little 8 packet.proof.length ++ packet.proof
  change checked32 x msg = checked32 y msg
  simp only [msg,List.append_assoc]
  exact wrapper "No/gold/late-packet/v1" (by decide) (fun _ => trivial) _ role agree

#print axioms raw
#print axioms compiled
#print axioms keys
#print axioms start
#print axioms selection
#print axioms scheme
#print axioms binding
#print axioms context
end No.GoldPlainStable
