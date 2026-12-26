import GoldCRT
import GoldLink

/- Plain v1 under a shared early root. A batch checks each raw packet with
   the ordinary plain route, deferring the cap check to the whole batch.
   This is a relation on bytes. The single-packet verifier is unchanged. -/
namespace No.GoldCRTPlain
open Encoding GoldProtocol GoldLink LinkedRetry LinkedTrial
open GoldMerkle (enc)
open GoldCubic (E)

theorem profile (P : Record.Plan) :
    mode .plain = .masked 0 ∧ stored .plain = 0 ∧ Mode.plain.h P = 0 ∧
    EarlyRun.weightsCount (mode .plain).localOnly GoldRate.columns GoldRate.rules = 177 :=
  ⟨rfl,rfl,rfl,(GoldRate.sizes 0).2.2.1⟩

variable {hash : NativeFri.Suite} {fuel : Nat} {P : Record.Plan} {source : String}
  {proof : Bytes} {v : View}

structure Member (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan)
    (source : String) (proof : Bytes) (v : View) : Prop where
  parsed : TextRecord.decodePlan source = some P
  frame : parse .plain (NativeProjection.digest hash source) proof = some v.frame
  supported : Compare.supported P = true
  small : total P .plain + Mode.plain.r < 2^18
  late : route hash fuel .plain P (NativeProjection.digest hash source)
    (NativeProjection.digest hash (Compare.render (GoldRequest.ring P)))
    (hash.b3 (preimageFor hash .plain P source v.frame) 32) v.frame.nonce v.frame.late = some v.run.reply
  assembled : v.run = ⟨P,2^depth P .plain,
    hash.b3 (preimageFor hash .plain P source v.frame) 32,v.frame.nonce,v.run.reply,
    v.frame.early,v.frame.helper,v.frame.mask,v.frame.opening⟩
  keys : GoldVerifier.roots v.run = some v.keys
  request : GoldVerifier.request .plain v.run = some v.spec
  shape : GoldVerifier.shape .plain v.run v.spec = true
  opening : GoldMix.readChecked hash.b3 0 v.spec v.run.late.context
    v.keys v.run.opening = some v.packet

theorem Member.general (ok : Member hash fuel P source proof v) :
    GoldLink.General hash fuel .plain source proof v := by
  refine ⟨ok.frame,?_,ok.keys,ok.request,ok.opening⟩
  refine Option.bind_eq_some_iff.mpr ⟨P,ok.parsed,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨v.frame,ok.frame,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,ok.supported],?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,ok.small],?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨v.run.reply,ok.late,congrArg some ok.assembled.symm⟩

-- The individual verifier still enforces cap zero.
theorem legacy (parsed : TextRecord.decodePlan source = some P) :
    GoldVerifier.verify hash fuel .plain source proof = true ↔
    GoldRequest.zeroCap P = true ∧ ∃ v, Member hash fuel P source proof v := by
  rw [GoldVerifier.verify_iff]
  constructor
  · rintro ⟨r,k,s,pkt,read,keys,req,shape,opening⟩
    obtain ⟨p,plan,read⟩ := Option.bind_eq_some_iff.mp read
    obtain rfl : p = P := Option.some.inj (plan.symm.trans parsed)
    obtain ⟨f,frame,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,check,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,small,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨late,verified,read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    simp [guard] at check small
    exact ⟨check.2,⟨f,⟨p,2^depth p .plain,hash.b3 (preimageFor hash .plain p source f) 32,
      f.nonce,late,f.early,f.helper,f.mask,f.opening⟩,k,s,pkt⟩,parsed,frame,check.1,small,verified,
      rfl,keys,req,shape,opening⟩
  · rintro ⟨cap,v,mem⟩
    refine ⟨v.run,v.keys,v.spec,v.packet,?_,mem.keys,mem.request,mem.shape,mem.opening⟩
    refine Option.bind_eq_some_iff.mpr ⟨P,parsed,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨v.frame,mem.frame,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,mem.supported,cap],?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,mem.small],?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨v.run.reply,mem.late,congrArg some mem.assembled.symm⟩

-- A shared selector pin forces the same field. A shared early root
-- permits the nonce and hence the selector pin to vary by packet.
theorem same_field {other : Bytes} {w : View}
    (a : Member hash fuel P source proof v) (b : Member hash fuel P source other w)
    (same : v.run.pin = w.run.pin) : v.run.late.sel.field.q = w.run.late.sel.field.q := by
  have pin (x : View) {bs} (ok : Member hash fuel P source bs x) :
      NativeProjection.select hash x.run.pin = some x.run.late.sel := by
    have h := congrArg Result.pin ok.assembled
    rw [h]
    exact (pinned ok.late).1
  have h := pin v a
  rw [same,pin w b] at h
  exact congrArg (fun s : NativeProjection.Selection => s.field.q) (Option.some.inj h.symm)

-- The deterministic proof uses no probability law for selecting a
-- characteristic. Keep the reads for both tests and the outside point.
structure Logged (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (pre : GoldTables.Prefixes) (hist : MerklePrefix.History)
    (log : Log .plain P) (v : View) : Prop where
  earlyRoots : GoldTables.Logged v.keys pre hist v.packet
  early : GoldPaths.EarlyCalls hash log pre v.keys v.packet v.run.late.context 0 v.spec
  late : ∀ fit : Fit .plain P,
    LateIssued proper fuel source .plain P hist log v (oracle .plain P fit pre v.frame)

noncomputable def table (P : Record.Plan) (fit : Fit .plain P)
    (hist : MerklePrefix.History) (root : MerklePrefix.Pin) : GoldSample.First E :=
  fun i x => GoldCubic.embed
    (GoldTables.fixed none .bits GoldMerkle.early (width .plain P) fit hist root x i)

variable {hist : MerklePrefix.History} {pre : GoldTables.Prefixes} {log : Log .plain P}
  {root : MerklePrefix.Pin} {proper : NativeMerkle.Proper hash}

theorem projected (mem : Member hash fuel P source proof v)
    (safe : MerklePrefix.Safe hist) (logged : Logged proper fuel source pre hist log v)
    (fit : Fit .plain P) (shared : v.keys.first = root) :
    GoldCRT.Projected enc (.masked 0) P 0 GoldRate.N log
      (table P fit hist root) v.run.late.sel.field.q := by
  have plan : v.run.plan = P := congrArg Result.plan mem.assembled
  have head : v.frame.early = v.run.early := (congrArg Result.early mem.assembled).symm
  have key : v.keys.first = NativeMerkle.pin v.frame.early := by rw [head]; exact (root_eq mem.keys).1
  have fixed : table P fit hist root = oracle .plain P fit pre v.frame := by
    rw [← shared,key]
    exact unchanged fit key logged.earlyRoots
  rw [fixed]
  let A := oracle .plain P fit pre v.frame
  have salt : v.run.saltNonce = Mode.plain.saltNonce v.frame.nonce := by
    have mode := (canonical mem.frame).2.2.2.2.2.2.2.2.2.2.2.1
    have mask : v.run.mask = v.frame.mask := congrArg Result.mask mem.assembled
    unfold Result.saltNonce
    rw [mask]
    cases eq : v.frame.mask <;> simp [Mode.saltNonce,eq] at mode ⊢
  have start := initial_of_calls proper safe logged.earlyRoots logged.early fit head salt
    mem.keys mem.opening
  have request := mem.request
  obtain ⟨lateRead,none⟩ := GoldProtocol.plain mem.late
  unfold GoldVerifier.request at request
  rw [show v.run.values = _ from none,plan] at request
  obtain ⟨room,reply,agree,spec⟩ := (GoldRequest.derive_iff ..).mp request
  obtain ⟨loggedRoots,calls,point⟩ := logged.late fit
  have geo := GoldPaths.shape lateRead
  let L := plainTable A hist v.frame v.run.late geo room
  have early := start (by rw [spec]; rfl)
  rw [spec] at early
  exact ⟨177,v.run.late.sel,L,v.run.late.transcript.outside,
    (v.run.late.transcript.claimAt,reply),rfl,point geo room,geo.outside,agree,
    GoldPaths.late proper safe lateRead loggedRoots rfl calls,early⟩

structure Entry where
  raw : Bytes
  view : View

def moduli (entries : List Entry) := entries.map fun e => e.view.run.late.sel.field.q

def pack (entries : List Entry) : Bytes :=
  entries.flatMap fun e => little 4 e.raw.length ++ e.raw

structure Batch (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan)
    (source : String) (stream : Bytes) (root : MerklePrefix.Pin)
    (entries : List Entry) : Prop where
  framing : stream = pack entries
  distinct : (moduli entries).Nodup
  enough : GoldCRT.Enough P (moduli entries)
  checked : ∀ e ∈ entries, Member hash fuel P source e.raw e.view ∧ e.view.keys.first = root

variable {entries : List Entry} {stream : Bytes}

-- The 8 MiB member cap keeps every LE32 length exact. Each prefix
-- recovers its original bytes and the complete unconsumed suffix.
theorem framed {e : Entry} (ok : Batch hash fuel P source stream root (e :: entries)) :
    let n := decode (stream.take 4)
    (stream.drop 4).take n = e.raw ∧ (stream.drop 4).drop n = pack entries := by
  have bound := (canonical (ok.checked e (by simp)).1.frame).2.1
  have size := roundtrip (n:=4) (x:=e.raw.length) (by omega)
  have bytes : stream = little 4 e.raw.length ++ (e.raw ++ pack entries) := by
    rw [ok.framing]
    simp [pack]
  rw [bytes]
  have h := little_length 4 e.raw.length
  have first := List.take_left (l₁:=little 4 e.raw.length) (l₂:=e.raw ++ pack entries)
  have rest := List.drop_left (l₁:=little 4 e.raw.length) (l₂:=e.raw ++ pack entries)
  rw [h] at first rest
  simp [first,rest,size]

theorem threshold :
    GoldCRT.Enough P (moduli entries) ↔
      entries ≠ [] ∧ 2^GoldCRT.bits P ≤ Projection.product (moduli entries) := by
  have large : ∀ q ∈ moduli entries, 2^253 ≤ q := by
    intro q mem
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact (Candidates.bounds (qs:=[e.view.run.late.sel.field.q]) (by simp)
      (by simp [MaskedSound.selection])).2 _ (by simp)
  simpa [moduli] using (GoldCRT.enough_iff (P:=P) large)

theorem counted (size : entries.length = GoldTrial.cap P + 1) :
    GoldCRT.Enough P (moduli entries) := Or.inl (by rw [moduli,List.length_map,size]; omega)

theorem Batch.pick (ok : Batch hash fuel P source stream root entries) :
    ∃ e ∈ entries, Member hash fuel P source e.raw e.view := by
  obtain ⟨e,mem⟩ := entries.exists_mem_of_ne_nil ((threshold.mp ok.enough).1)
  exact ⟨e,mem,(ok.checked e mem).1⟩

theorem Member.bounds (ok : Member hash fuel P source proof v) :
    GoldSample.bytes P 0 ≤ 2^20 ∧ width .plain P < 2^30 ∧
    0 < outsideSize (GoldTrial.rows P 0) 5 := by
  have limit := ok.small
  rw [GoldLink.length] at limit
  change GoldSample.bytes P 0 + 0 < 2^18 at limit
  refine ⟨by omega,?_,?_⟩
  · simp only [width,GoldSample.Mode.width,stored,Mode.r,EarlyMasked.width]
    omega
  · have verified := (GoldProtocol.plain ok.late).1
    obtain ⟨_,_,_,_,_,derive⟩ := GoldLate.sources verified
    have header : v.run.reply.late.transcript.header.size = 4*GoldTrial.rows P 0 :=
      GoldLate.header_size verified
    have size := (NativeFri.parse_size (NativeFri.sources derive).2.1).2.1
    unfold outsideSize
    omega

def Covered (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (hist : MerklePrefix.History) (log : Log .plain P) (entries : List Entry) :=
  ∀ e ∈ entries, ∃ pre, Logged proper fuel source pre hist log e.view

def Meaning (P : Record.Plan) (hist : MerklePrefix.History) (root : MerklePrefix.Pin) :=
  ∃ fit : Fit .plain P, GoldSound.Source enc P 0 root.val
    (GoldSample.prior enc (.masked 0) P 0 (table P fit hist root))

theorem coherent (ok : Batch hash fuel P source stream root entries)
    (rootsSafe : MerklePrefix.Safe hist) (safe : Safe log)
    (coverage : Covered proper fuel source hist log entries) : Meaning P hist root := by
  obtain ⟨_,_,mem⟩ := ok.pick
  obtain ⟨limit,small,_⟩ := mem.bounds
  have fit : Fit .plain P := (EarlyGeometry.fits _).mpr small
  refine ⟨fit,GoldCRT.source (RetainedRecord.valid mem.parsed) _ limit small safe
    ⟨moduli entries,ok.distinct,ok.enough,?_⟩⟩
  intro q found
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp found
  obtain ⟨read,common⟩ := ok.checked e hit
  obtain ⟨_,logged⟩ := coverage e hit
  exact projected read rootsSafe logged fit common

-- All attempts share the Merkle history and first-issue budgets. The
-- candidate process is arbitrary and absent from this semantic cache.
theorem sound {Ω : Type} {suite : Ω → NativeFri.Suite} {files : Ω → List Bytes}
    {tapes : List Ω} {z : List Stage} {result : Ω → Log .plain P}
    {digests : Ω → MerklePrefix.History} {D R : Nat}
    (proper : ∀ ω, NativeMerkle.Proper (suite ω))
    (coverage : ∀ ω ∈ tapes, ∀ b ∈ files ω, ∀ root es,
      Batch (suite ω) fuel P source b root es →
      Covered (proper ω) fuel source (digests ω) (result ω) es)
    (roots : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (proper ω) msg)
      digests tapes [] D R)
    (noDraw : Stage.candidate ∉ z)
    (search : Search z tapes result) :
    let p := params .plain P
    let bad := fun ω => ∃ b ∈ files ω, ∃ root es,
      Batch (suite ω) fuel P source b root es ∧ ¬Meaning P (digests ω) root
    2^256 * p.den * Distance.count tapes bad ≤
      (p.den * (D*R + 3*(D*(D-1)/2)) + 2^256 * GoldCRT.cost p z) * tapes.length := by
  intro p bad
  have cost := MerklePrefix.bound roots
  by_cases live : ∃ ω ∈ tapes, bad ω
  · obtain ⟨ω,_,_,_,_,_,hit,_⟩ := live
    obtain ⟨_,_,read⟩ := hit.pick
    have risky := unsafe_bound (p:=p) (show 0 < GoldRate.N from by decide)
      read.bounds.2.2 search
    rw [total_eq,List.count_eq_zero_of_not_mem noDraw,Nat.zero_mul,Nat.zero_add] at risky
    have both := Distance.union tapes (P:=fun ω => ¬MerklePrefix.Safe (digests ω))
      (Q:=fun ω => ¬Safe (result ω))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Distance.mono _) both))
    · rw [Nat.mul_add,Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.mul_comm (2^256),Nat.mul_assoc,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ cost
      · rw [Nat.mul_assoc,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ risky
    · rintro t mem ⟨file,submitted,key,es,pass,wrong⟩
      apply Classical.or_iff_not_imp_left.mpr
      intro ok
      exact fun safe => wrong (coherent pass (Classical.byContradiction ok) safe
        (coverage t mem file submitted key es pass))
  · rw [Distance.count_zero (fun ω mem hit => live ⟨ω,mem,hit⟩),Nat.mul_zero]
    exact Nat.zero_le _

#print axioms profile
#print axioms legacy
#print axioms same_field
#print axioms projected
#print axioms framed
#print axioms threshold
#print axioms counted
#print axioms coherent
#print axioms sound
end No.GoldCRTPlain
