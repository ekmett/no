import ProtectedWire
import GoldFriRead
import ProtectedStreams
import GoldChallenges

/- Canonical padded v3 envelope from the public prefix, both mixed
   vectors, the outside claims and the protected batch openings. The
   public samplers can abort. No verifier or hash is replaced here. -/
namespace No.GoldEnvelope
open Encoding ProtectedPrefix
open ProtectedDraws (start table nativeDraw)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open ScalarView.Script (Late Observation)
open SaltedBatch.Schedule (Roots)
open Goldilocks (F)
open GoldCubic (E)
noncomputable section

structure Native (sel : Selection) where
  packet : GoldLate.Packet
  transcript : NativeFri.Transcript sel.field

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
  (roots : Roots) (v : Late sel)

def keys : GoldTables.Roots :=
  let atRoot := fun i => NativeMerkle.pin (word (roots[i]?.getD 0))
  ⟨atRoot 0,atRoot 3,some (atRoot 4),some p.nonce⟩

-- The native proof prefix ends at its terminal, followed by the
-- unsalted scalar batches. No protected table bytes are needed yet.
def native : Option (Native sel) := do
  let a := AdaptiveScaled.head v.1
  let pin := start p P roots
  let digest ← table p P sel u roots a
  let tape ← nativeDraw p P sel u roots a v.2.1
  let g := generator sel (GoldRequest.active P+2049)
  let shift := (layout P).shift sel
  let l := height P
  let weights ← (NativeFri.mix p.hash p.fuel sel.field pin
    (GoldLateHonest.header digest l) shift a.1).toOption
  let t := GoldLateHonest.transcript p.hash sel pin digest l g shift a.1 v.2.1 tape u weights
  let h := GoldLateHonest.scheme p.hash sel.field pin digest l
  let folds := GoldLateHonest.folded sel l g shift v.2.1 tape
  let cells := HonestFri.scalar h tape.ids g shift folds
  let bytes := GoldRotatedLate.nativePrefix t a.2 ++ HonestFri.batches (CausalFri.emit sel.field) cells
  return ⟨⟨word (roots[1]?.getD 0),word (roots[2]?.getD 0),t.header.initial,bytes⟩,t⟩

def commitment : Option Bytes := do
  let prior ← native p P sel u roots v
  GoldRotatedLate.context p.hash (start p P roots) (GoldRequest.active P)
    (GoldRequest.spares P) (GoldRequest.scalarBytes P) (2^gold P)
    prior.packet P sel prior.transcript v.1.atOutside

def context : Option Bytes := do
  let c ← commitment p P sel u roots v
  return GoldMix.context p.hash.b3 c (keys p roots)

def extend (n : Native sel) (tail : Bytes) : GoldLate.Packet :=
  {n.packet with proof := n.packet.proof ++ tail}

open ProtectedWire.Shape (Parts serialize)
variable (o : Observation sel F E) (parts : Parts)

def assemble (n : Native sel) (out : GoldFriBuild.Output) : GoldProtocol.Frame where
  nonce := p.nonce
  early := word (roots[0]?.getD 0)
  late := extend sel n parts.native
  helper := word (roots[3]?.getD 0)
  mask := some (word (roots[4]?.getD 0))
  opening := GoldFriRead.stream p.hash.b3 (2^gold P) out ++ parts.gold

-- The protected slices must come from the same five commitments. A
-- failed public sampler or an out-of-range length gives no envelope.
open Classical in
def render (protectedRows : Option Parts) : Option Bytes := do
  let rows ← protectedRows
  guard (roots.length = 5 ∧ rows.roots = roots.map word)
  let n ← native p P sel u roots o.1
  let b ← context p P sel u roots o.1
  let out ← GoldFriBuild.build p.hash.b3 (2^gold P) b o.2.2.2.1
  let f := assemble p P sel roots rows n out
  guard (f.Fits .padded (raw p))
  return GoldProtocol.emit .padded (raw p) f

-- This observer makes no additional protected-leaf queries.
def see (_ : SaltedBatch.Parents) (o : Observation sel F E) (packets : SaltedBatch.Schedule.View) :
    SaltedBatch.Schedule.Reads (Option Bytes) 0 :=
  .done (render p P sel u roots o (serialize packets))

theorem render_iff {b : Bytes} :
    render p P sel u roots o (some parts) = some b ↔
      (roots.length = 5 ∧ parts.roots = roots.map word) ∧
      ∃ n ctx out,
        native p P sel u roots o.1 = some n ∧
        context p P sel u roots o.1 = some ctx ∧
        GoldFriBuild.build p.hash.b3 (2^gold P) ctx o.2.2.2.1 = some out ∧
        GoldProtocol.parse .padded (raw p) b = some (assemble p P sel roots parts n out) := by
  simp [render,Option.bind_eq_some_iff,guard,GoldProtocol.parse_iff]
  grind

-- The logical draw policy is total on refusal paths. The concrete
-- renderer proceeds only with the successful, matched streams.
def draws := ProtectedDraws.build p P sel u (context p P sel u)

def ReadNative (n : Native sel) (tail : Bytes) :=
  let t := n.transcript
  let h := GoldLateHonest.scheme p.hash sel.field (start p P roots) t.header.table (height P)
  ∃ cells,
    t.ids = ((draws p P sel u).native roots (AdaptiveScaled.head v.1) v.2.1).ids ∧
    n.packet.proof = GoldRotatedLate.nativePrefix t v.1.atOutside ++
      HonestFri.batches (CausalFri.emit sel.field) cells ∧
    BatchBytes.readLayers (BatchBytes.readCell sel.field.q (PrimeField.encoding sel.field).cast)
      t.ids t.terminal (t.roots.zip t.betas)
      (HonestFri.batches (CausalFri.emit sel.field) cells ++ tail) = some (cells,tail) ∧
    cells.authenticate h.scalar t.ids = true ∧
    CheckedPaths.layers t.ids t.g t.shift (cells.openings t.ids) = true

theorem native_layers (width : NativeMerkle.Proper p.hash) (cap : rows P ≤ 2^15)
    (nz : (layout P).shift sel ≠ 0) {n : Native sel}
    (hit : native p P sel u roots v = some n) (tail : Bytes) :
    ReadNative p P sel u roots v n tail := by
  unfold native at hit
  obtain ⟨digest,tableOK,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨tape,tapeOK,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨weights,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  have cert := ProtectedDraws.Profile.cert P sel cap
  rw [Nat.pow_succ'] at cert
  have dec := tapeOK
  unfold nativeDraw at dec
  rw [tableOK] at dec
  have ran : GoldLateHonest.draw p.hash p.fuel sel (start p P roots) digest (height P)
      (generator sel (GoldRequest.active P+2049)) ((layout P).shift sel)
      (AdaptiveScaled.head v.1).1 v.2.1 = some tape := dec
  have ids := (GoldLateHonest.generated cert nz ran (u:=u) (weights:=weights)).1
  have used : (draws p P sel u).native roots (AdaptiveScaled.head v.1) v.2.1 = tape :=
    ProtectedDraws.Stream.present tapeOK
  unfold ReadNative
  dsimp only
  rw [ids,used]
  exact ⟨_,rfl,rfl,GoldLateHonest.decode width cert nz ran tail⟩

-- In the mixed context, replacing a scalar-only packet with the actual
-- full proof has no effect on later challenges or sampled indices.
theorem context_eq {n : Native sel} (hit : native p P sel u roots v = some n) (tail : Bytes) :
    context p P sel u roots v = (do
      let c ← GoldRotatedLate.context p.hash (start p P roots) (GoldRequest.active P)
        (GoldRequest.spares P) (GoldRequest.scalarBytes P) (2^gold P)
        (extend sel n tail) P sel n.transcript v.1.atOutside
      return GoldMix.context p.hash.b3 c (keys p roots)) := by
  rw [context,commitment,hit]
  rfl

-- Each FRI reader stops immediately before the corresponding salted
-- batches. This is a parsing and scalar-path theorem, not a substitute
-- for either protected batch check or the arithmetic linkage.
theorem replay (width : NativeMerkle.Proper p.hash) (cap : rows P ≤ 2^15)
    (small : gold P ≤ 30) (nz : (layout P).shift sel ≠ 0) {b : Bytes}
    (ok : render p P sel u roots o (some parts) = some b) :
    ∃ n ctx out pkt,
      GoldProtocol.parse .padded (raw p) b = some (assemble p P sel roots parts n out) ∧
      ReadNative p P sel u roots o.1 n parts.native ∧
      context p P sel u roots o.1 = some ctx ∧
      GoldFri.readChecked p.hash.b3 (2^gold P) ctx
        (assemble p P sel roots parts n out).opening = some (pkt,parts.gold) ∧
      pkt.toHeader = GoldFriBuild.header p.hash.b3 (2^gold P) out ∧
      pkt.draws = ((draws p P sel u).early roots o).ids ∧
      CheckedPaths.Auth out.ids (GoldFri.generator (gold P+1)) GoldFri.shift out.t pkt.opened := by
  obtain ⟨_,n,ctx,out,hit,eq,build,parsed⟩ := (render_iff p P sel u roots o parts).mp ok
  have fit : (2^gold P : Nat).log2 ≤ 30 := by simpa using small
  obtain ⟨pkt,got,hdr,auth⟩ := GoldFriRead.decode fit build parts.gold
  rw [Nat.log2_two_pow] at auth
  have ids := (ProtectedDraws.early_hit p P sel u _ roots o eq build).2
  refine ⟨n,ctx,out,pkt,parsed,native_layers p P sel u roots _ width cap nz hit _,eq,got,hdr,?_,auth⟩
  exact (congrArg GoldFri.Header.draws hdr).trans ids.symm

open SaltedBatch

private theorem packet_roots (s : Schedule) (c : Coins) (w : SaltedBatch.Rows) (u : Salts) :
    (s.packets c w u).map (Option.map Prod.fst) =
      (s.roots c.labels c.node).map some := by
  rw [← s.commit_eq c w u]
  unfold Schedule.packets Schedule.commit
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro t ht
  dsimp only [Function.comp_def]
  rw [Merkle.Batch.packet _ _ _ _ (s.bounded _ ht)]
  rfl

private theorem peel {packets : Schedule.View} {r : Word} {rs : List (Option Word)}
    (aligned : packets.map (Option.map Prod.fst) = some r :: rs) :
    ∃ b tail, packets = some (r,b) :: tail ∧ tail.map (Option.map Prod.fst) = rs := by
  rcases packets with _|⟨_|⟨x,b⟩,tail⟩ <;> simp at aligned
  exact ⟨_,_,by rw [aligned.1],aligned.2⟩

private theorem aligned {packets : Schedule.View} {rs : Roots}
    (five : rs.length = 5)
    (same : packets.map (Option.map Prod.fst) = rs.map some) :
    ∃ a, serialize packets = some a ∧ a.roots = rs.map word := by
  rcases rs with _|⟨b,_|⟨t,_|⟨a,_|⟨h,_|⟨m,_|more⟩⟩⟩⟩⟩ <;> try simp at five
  obtain ⟨_,_,rfl,s1⟩ := peel same
  obtain ⟨_,_,rfl,s2⟩ := peel s1
  obtain ⟨_,_,rfl,s3⟩ := peel s2
  obtain ⟨_,_,rfl,s4⟩ := peel s3
  obtain ⟨_,_,rfl,s5⟩ := peel s4
  simp only [List.map_nil,List.map_eq_nil_iff] at s5
  subst_vars
  exact ⟨_,rfl,rfl⟩

-- The emitter's root consistency test cannot reject honest or
-- simulated packets, regardless of the chosen sets of row indices.
theorem actual_parts (s : Schedule) (five : s.trees.length = 5) (a : s.Choice)
    (c : Coins) (w : SaltedBatch.Rows) (salts : Salts) :
    ∃ b, serialize ((s.select a).packets c w salts) = some b ∧
      b.roots = (s.commit c w salts).map word := by
  rw [s.commit_eq c w salts]
  apply aligned
  · simpa [Schedule.roots] using five
  · exact packet_roots (s.select a) c w salts

theorem simulated_parts (s : Schedule) (five : s.trees.length = 5) (a : s.Choice)
    (c : Coins) (w : SaltedBatch.Rows) :
    ∃ b, serialize ((s.select a).simulate c w) = some b ∧
      b.roots = (s.roots c.labels c.node).map word := by
  rw [← (s.select a).packets_eq c w w c.opened (fun _ _ _ => rfl),← s.commit_eq c w c.opened]
  exact actual_parts s five a c w c.opened

def Ready :=
  ∃ n ctx out,
    native p P sel u roots o.1 = some n ∧
    context p P sel u roots o.1 = some ctx ∧
    GoldFriBuild.build p.hash.b3 (2^gold P) ctx o.2.2.2.1 = some out ∧
    (assemble p P sel roots parts n out).Fits .padded (raw p)

theorem success (five : roots.length = 5) (matchRoots : parts.roots = roots.map word) :
    (render p P sel u roots o (some parts)).isSome = true ↔ Ready p P sel u roots o parts := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨b,ok⟩
    obtain ⟨_,n,ctx,out,first,c,last,frame⟩ := (render_iff p P sel u roots o parts).mp ok
    exact ⟨n,ctx,out,first,c,last,(GoldProtocol.parse_iff.mp frame).2⟩
  · rintro ⟨n,ctx,out,first,c,last,fit⟩
    exact ⟨_,(render_iff p P sel u roots o parts).mpr
      ⟨⟨five,matchRoots⟩,n,ctx,out,first,c,last,GoldProtocol.parse_emit fit⟩⟩

#print axioms actual_parts
#print axioms simulated_parts
#print axioms success
#print axioms native_layers
#print axioms render_iff
#print axioms context_eq
#print axioms replay
end
end No.GoldEnvelope
