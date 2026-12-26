import NativeBatchCalls
import GoldProtocol
import GoldRotatedHistory

/- Interpret the real late route as ordered byte requests. The program
   has no oracle argument. Empty replies, failed reads and rejected
   openings stop the corresponding continuation. -/
namespace No.GoldRouteCalls
open Encoding PrimeField
open NativeCalls (Program)
open NativeFri (Suite Transcript)
open GoldLate (Packet)
open NativeProjection (Selection)
open PaddingMask (Column)
open MerklePrefix (Schema Format)
open Merkle.Batch (paired)

abbrev Step := OptionT Program
variable {A B : Type} {hash : Suite}

def eval (hash : Suite) (p : Step A) := p.run.value hash

@[simp] theorem eval_bind (hash : Suite) (p : Step A) (k : A → Step B) :
    eval hash (p >>= k) = (eval hash p >>= fun a => eval hash (k a)) := by
  change Program.value hash (p.run >>= _) = _
  rw [Program.value_bind]
  unfold eval
  cases Program.value hash p.run <;> rfl

@[simp] theorem eval_pure (hash : Suite) (x : A) :
    eval hash (pure x) = some x := rfl

@[simp] theorem eval_guard (hash : Suite) (c : Prop) [Decidable c] :
    eval hash (guard c) = (guard c : Option Unit) := by
  unfold guard
  split <;> rfl

def load (x : Option A) : Step A := OptionT.mk (.done x)

@[simp] theorem eval_load (hash : Suite) (x : Option A) : eval hash (load x) = x := rfl

def ask (m : Bytes) (n : Nat) : Step Bytes :=
  OptionT.mk (.ask ⟨.blake,m,n⟩ fun b => .done (some b))

@[simp] theorem eval_ask (hash : Suite) (m : Bytes) (n : Nat) :
    eval hash (ask m n) = some (hash.b3 m n) := rfl

def digest (m : Bytes) : Step Bytes := do
  let bs ← ask m 32
  guard (bs.length = 32)
  return bs

def select (pin : Bytes) : Step Selection := OptionT.mk (NativeCalls.selector pin)

@[simp] theorem eval_select (hash : Suite) (pin : Bytes) :
    eval hash (select pin) = NativeProjection.select hash pin := NativeCalls.select_eq ..

def read (p : NativeCalls.Read A) : Step A :=
  OptionT.mk (p.run >>= fun r => pure r.toOption)

@[simp] theorem eval_read (hash : Suite) (p : NativeCalls.Read A) :
    eval hash (read p) = (NativeCalls.eval hash p).toOption := by
  change Program.value hash (p.run >>= _) = _
  rw [Program.value_bind]
  rfl

def binding (v : String) (raw compiled pin : Bytes) (active h bytes : Nat)
    (packet : Packet) : Step Bytes := do
  let profile ← digest (("No/gold/late-profile/" ++ v).toUTF8.data.toList ++ raw ++
    compiled ++ little 8 bytes)
  let trace ← digest ("No/trace/residual/v1".toUTF8.data.toList ++ pin ++ little 8 active ++ packet.trace)
  digest (("No/gold/masked-pair/" ++ v).toUTF8.data.toList ++
    profile ++ trace ++ little 8 h ++ packet.mask)

theorem plain_binding (hash : Suite) (raw compiled pin : Bytes) (active h bytes : Nat)
    (packet : Packet) :
    eval hash (binding "v1" raw compiled pin active h bytes packet) =
      GoldLate.binding hash raw compiled pin active h bytes packet := by
  simp only [binding,digest,eval_bind,eval_ask,eval_guard,eval_pure,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem padded_binding (hash : Suite) (raw compiled pin : Bytes) (active h bytes : Nat)
    (packet : Packet) :
    eval hash (binding "v3" raw compiled pin active h bytes packet) =
      GoldRotatedLate.binding hash raw compiled pin active h bytes packet := by
  simp only [binding,digest,eval_bind,eval_ask,eval_guard,eval_pure,Option.bind_eq_bind,Option.bind_some]
  rfl

variable {p : Modulus}

def emit (p : Modulus) (x : Residue p) := little 32 (val p x)

def fieldDraw (fuel : Nat) (p : Modulus) (msg : Bytes) : Step (Residue p) :=
  read (NativeCalls.blocksAt p msg 0 fuel)

theorem draw_eq (hash : Suite) (fuel : Nat) (p : Modulus) (msg : Bytes) :
    eval hash (fieldDraw fuel p msg) = (NativeFri.challenge hash fuel p msg).toOption := by
  rw [fieldDraw,eval_read,NativeCalls.blocks_eq]
  rfl

def quotient (fuel : Nat) (t : Transcript p) : Step (Residue p) :=
  fieldDraw fuel p ("No/audit/masked-quotient/v1".toUTF8.data.toList ++
    t.header.table ++ emit p t.outside ++ BatchBytes.rowBytes (emit p) t.claim)

theorem quotient_eq (hash : Suite) (fuel : Nat) (t : Transcript p) :
    eval hash (quotient fuel t) = GoldLate.quotientWeight hash fuel t := draw_eq ..

def extra (fuel : Nat) (p : Modulus) (msg : Bytes) : Step (GoldRotatedLate.Weights p) := do
  let draw := fun (i j : UInt8) => fieldDraw fuel p (msg ++ [i,j])
  let row : UInt8 → Step (Residue p × Residue p × Residue p) := fun i => do
    let a ← draw i 0
    let b ← draw i 1
    let c ← draw i 2
    return (a,b,c)
  let x ← row 0
  let y ← row 1
  let z ← row 2
  return fun j => match j with | .x => x | .y => y | .z => z

theorem extra_eq (hash : Suite) (fuel : Nat) (p : Modulus) (msg : Bytes) :
    eval hash (extra fuel p msg) = GoldRotatedLate.extraWeights hash fuel p msg := by
  simp only [extra,eval_bind,draw_eq,eval_pure]
  rfl

def plainContext (pin : Bytes) (packet : Packet) :=
  digest ("No/gold/late-packet/v1".toUTF8.data.toList ++ pin ++ packet.trace ++ packet.mask ++
    packet.initial ++ little 8 packet.proof.length ++ packet.proof)

theorem plainContext_eq (hash : Suite) (pin : Bytes) (packet : Packet) :
    eval hash (plainContext pin packet) = packet.context hash pin := by
  simp only [plainContext,digest,eval_bind,eval_ask,eval_guard,eval_pure,
    Option.bind_eq_bind,Option.bind_some]
  rfl

def rotatedContext (pin : Bytes) (active h bytes earlyRows : Nat) (packet : Packet)
    (plan : Record.Plan) (s : Selection) (t : Transcript s.field)
    (values : Column → Residue s.field) : Step Bytes := do
  let request ← load (GoldRequest.deriveScalar plan h s t values)
  let replies := [Column.x,.y,.z].flatMap fun j => little 32 (request.reply j)
  let d ← digest (GoldRotatedLate.drawMessage pin t ++ "No/gold/late-draw/v3".toUTF8.data.toList)
  let fields := [active,h,bytes,active+h,earlyRows].flatMap (little 8)
  let rot := GoldRotatedLate.rotation s t.header.size t.shift
  digest ("No/gold/late-commitment/v3".toUTF8.data.toList ++ pin ++ fields ++ little 32 s.field.q ++
    emit s.field t.outside ++ emit s.field rot ++ packet.trace ++ packet.mask ++
    packet.initial ++ GoldRotatedLate.nativePrefix t values ++ replies ++ d)

theorem rotatedContext_eq (hash : Suite) (pin : Bytes) (active h bytes earlyRows : Nat)
    (packet : Packet) (plan : Record.Plan) (s : Selection) (t : Transcript s.field)
    (values : Column → Residue s.field) :
    eval hash (rotatedContext pin active h bytes earlyRows packet plan s t values) =
      GoldRotatedLate.context hash pin active h bytes earlyRows packet plan s t values := by
  simp only [rotatedContext,digest,eval_bind,eval_ask,eval_load,eval_guard,eval_pure,
    Option.bind_eq_bind,Option.bind_some]
  rfl

-- Interpret the receiver's symbolic Merkle calls in their original
-- order. Supplied sibling digests are bytes, not extra hash requests.
def batch (schema : Schema A) (ids : List Nat) (cells : BatchBytes.Batch A)
    (expected : Bytes) : Step Unit := do
  let result ← OptionT.mk (NativeBatchCalls.lift (MerkleCalls.program schema .raw ids cells))
  guard (result = some expected)

theorem batch_eq (proper : NativeMerkle.Proper hash) (schema : Schema A) (ids : List Nat)
    (cells : BatchBytes.Batch A) (expected : Bytes) :
    eval hash (batch schema ids cells expected) =
      guard (cells.root (schema.hashes (NativeMerkle.digest proper)) schema.height ids =
        some expected) := by
  have sim := NativeBatchCalls.simulation proper (MerkleCalls.program schema .raw ids cells)
  have read : eval hash (OptionT.mk (NativeBatchCalls.lift (MerkleCalls.program schema .raw ids cells))) =
      some (cells.root (schema.hashes (NativeMerkle.digest proper)) schema.height ids) := by
    change ((NativeBatchCalls.lift _).run hash).2 = _
    rw [sim]
    change some (MerkleCalls.collect _ _ _ _ _).2 = _
    rw [MerkleCalls.erase]
    rw [show MerklePrefix.Kind.raw.wrap (NativeMerkle.digest proper) = id from rfl, Option.map_id_fun]
    rfl
  rw [batch,eval_bind,read,Option.bind_eq_bind,Option.bind_some,eval_guard]

-- The parsed depth and the length in the header are separate inputs
-- until verification has succeeded. Use the actual values even for
-- malformed transcripts so this program preserves the refusal path.
def framed (f : Format A) (size : Nat) : Format A :=
  {f with header := "No/merkle/row/v1".toUTF8.data.toList ++
    (little 32 f.q ++ (little 8 size ++ little 8 f.width))}

def atHeight (schema : Schema A) (k : Nat) : Schema A := {schema with height := k}

def scalar (s : Selection) (k : Nat) :=
  atHeight (framed (NativeMerkle.scalar s.passed k) (2^k)).schema k

def trace (s : Selection) (k size : Nat) :=
  atHeight (framed (NativeMerkle.trace s.passed k) size).schema k

def saltedTrace (nonce : Bytes) (s : Selection) (k : Nat) :=
  atHeight (SaltedMerkle.format nonce .trace (framed (NativeMerkle.trace s.passed k) (2^k))) k

def saltedAux (nonce : Bytes) (s : Selection) (k : Nat) :=
  atHeight (SaltedMerkle.format nonce .aux (framed (GoldRotatedLate.auxiliary s k) (2^k))) k


-- On the admitted dimensions these are precisely the schemas used by
-- GoldLateReplay. In particular the row and branch inputs coincide.
private theorem original {f : Format A}
    (header : f.header = MerklePrefix.nativeHeader f.q f.height f.width)
    {k : Nat} (depth : f.height = k) : framed f (2^k) = f := by
  rw [← depth]
  change {f with header := MerklePrefix.nativeHeader f.q f.height f.width} = f
  rw [← header]

private theorem height_eq {f : Schema A} {k : Nat} (depth : f.height = k) :
    atHeight f k = f := by subst k; rfl

theorem scalar_small (s : Selection) {k : Nat} (small : k ≤ 17) :
    scalar s k = (NativeMerkle.scalar s.passed k).schema := by
  have depth : (NativeMerkle.scalar s.passed k).height = k := Nat.min_eq_left small
  rw [scalar,original rfl depth]
  exact height_eq depth

theorem trace_small (s : Selection) {k : Nat} (small : k ≤ 17) :
    trace s k (2^k) = (NativeMerkle.trace s.passed k).schema := by
  have depth : (NativeMerkle.trace s.passed k).height = k := Nat.min_eq_left small
  rw [trace,original rfl depth]
  exact height_eq depth

theorem saltedTrace_small (nonce : Bytes) (s : Selection) {k : Nat} (small : k ≤ 17) :
    saltedTrace nonce s k = GoldRotatedLate.traceSchema nonce s k := by
  have depth : (NativeMerkle.trace s.passed k).height = k := Nat.min_eq_left small
  rw [saltedTrace,original rfl depth]
  exact height_eq depth

theorem saltedAux_small (nonce : Bytes) (s : Selection) {k : Nat} (small : k ≤ 17) :
    saltedAux nonce s k = GoldRotatedLate.auxSchema nonce s k := by
  have depth : (GoldRotatedLate.auxiliary s k).height = k := Nat.min_eq_left small
  rw [saltedAux,original rfl depth]
  exact height_eq depth

private theorem framing (proper : NativeMerkle.Proper hash)
    (f : Format A) (size k : Nat) (p : Modulus) (modulus : f.q = p.q)
    (limbs : f.limbs = 16) (encode : A → Bytes)
    (cells : ∀ x, encode x = Encoding.cells 16 (f.repr x)) :
    (atHeight (framed f size).schema k).hashes (NativeMerkle.digest proper) =
      NativeFri.digests hash p size f.width encode := by
  rw [NativeFri.digests, MerklePrefix.Schema.hashes]
  rw [Merkle.Hash.mk.injEq]
  constructor
  · funext pair
    obtain ⟨i,x⟩ := pair
    dsimp only [atHeight,MerklePrefix.Format.schema]
    rw [cells,MerklePrefix.Format.leaf]
    simp only [framed,limbs,modulus,List.append_assoc]
    change hash.b3 _ 32 = ((if (hash.b3 _ 32).length = 32 then
      Except.ok (ε:=NativeFri.Error) (hash.b3 _ 32) else .error .badLength).toOption.getD [])
    rw [if_pos (proper _)]
    rfl
  · funext x y
    split
    · simp only [List.append_assoc]
      change hash.b3 _ 32 = ((if (hash.b3 _ 32).length = 32 then
        Except.ok (ε:=NativeFri.Error) (hash.b3 _ 32) else .error .badLength).toOption.getD [])
      rw [if_pos (proper _)]
      rfl
    · rfl

theorem scalar_eq (proper : NativeMerkle.Proper hash) (s : Selection) (k : Nat)
    (pin : Bytes) (header : NativeFri.Public) :
    (scalar s k).hashes (NativeMerkle.digest proper) =
      (NativeFri.commitments hash s.field pin header).scalar k := by
  apply framing proper _ _ _ _ rfl rfl
  intro x
  simp only [NativeMerkle.scalar,MerklePrefix.Codec.scalar,NativeMerkle.codec,
    Encoding.cells,List.flatMap_cons,List.flatMap_nil,Encoding.two_bytes,List.append_nil]
  rfl

theorem trace_eq (proper : NativeMerkle.Proper hash) (s : Selection) (k : Nat)
    (pin : Bytes) (header : NativeFri.Public) :
    (trace s k header.size).hashes (NativeMerkle.digest proper) =
      (NativeFri.commitments hash s.field pin header).trace := by
  apply framing proper _ _ _ _ rfl rfl
  intro x
  simp only [NativeMerkle.trace,MerklePrefix.Codec.trace,NativeMerkle.codec,
    BatchBytes.rowBytes,Encoding.cells,List.flatMap_cons,List.flatMap_nil,Encoding.two_bytes]
  rfl

theorem saltedTrace_eq (proper : NativeMerkle.Proper hash) (nonce : Bytes)
    (s : Selection) (k : Nat) :
    (saltedTrace nonce s k).hashes (NativeMerkle.digest proper) =
      GoldRotatedLate.traceDigests hash nonce s.field k := by
  symm
  apply SaltedMerkle.framing (NativeMerkle.digest proper) nonce .trace
    (framed (NativeMerkle.trace s.passed k) (2^k)) GoldRotatedLate.rowBytes
  intro x
  simp only [framed,NativeMerkle.trace,MerklePrefix.Codec.trace,NativeMerkle.codec,
    GoldRotatedLate.rowBytes,BatchBytes.rowBytes,Encoding.cells,List.flatMap_cons,
    List.flatMap_nil,Encoding.two_bytes,List.append_nil]
  rfl

theorem saltedAux_eq (proper : NativeMerkle.Proper hash) (nonce : Bytes)
    (s : Selection) (k : Nat) :
    (saltedAux nonce s k).hashes (NativeMerkle.digest proper) =
      GoldRotatedLate.auxDigests hash nonce s.field k := by
  symm
  apply SaltedMerkle.framing (NativeMerkle.digest proper) nonce .aux
    (framed (GoldRotatedLate.auxiliary s k) (2^k)) GoldRotatedLate.auxBytes
  intro x
  simp only [framed,GoldRotatedLate.auxiliary,GoldRotatedLate.auxBytes,GoldRotatedLate.threeBytes,
    Encoding.cells,List.flatMap_cons,List.flatMap_nil,Encoding.two_bytes,List.append_nil]
  rfl

def layers (s : Selection) (ids : List Nat) :
    BatchBytes.Layers (Residue s.field) → Step Unit
  | .last _ => pure ()
  | .step d _ cells tail => do
    batch (scalar s (tail.rounds+2)) (paired (tail.rounds+1) ids) cells d
    layers s ids tail

theorem layers_eq (proper : NativeMerkle.Proper hash) (s : Selection) (pin : Bytes)
    (head : NativeFri.Public) (ids : List Nat) (ls : BatchBytes.Layers (Residue s.field)) :
    eval hash (layers s ids ls) =
      guard (ls.authenticate (NativeFri.commitments hash s.field pin head).scalar ids) := by
  induction ls with
  | last => rfl
  | step root beta cells tail ih =>
    rw [layers,eval_bind,batch_eq proper,scalar_eq proper s _ pin head]
    have depth : (scalar s (tail.rounds+2)).height = tail.rounds+2 := rfl
    rw [depth,BatchBytes.Layers.authenticate]
    simp only [ih]
    generalize cells.root _ _ _ = r
    generalize tail.authenticate _ _ = yes
    by_cases hit : r = some root <;> simp [hit,guard]
    rfl

def plainChecks (s : Selection) (t : Transcript s.field) (packet : Packet)
    (opened : BatchBytes.Proof (Residue s.field))
    (blind : BatchBytes.Batch (Residue s.field)) : Step Unit := do
  let k := opened.layers.rounds
  let signs := paired k t.ids
  layers s t.ids opened.layers
  batch (trace s (k+1) t.header.size) signs opened.table packet.trace
  batch (scalar s (k+1)) signs blind packet.mask

def rotatedChecks (s : Selection) (t : Transcript s.field) (nonce : Bytes) (packet : Packet)
    (opened : GoldRotatedLate.Opened s.field) : Step Unit := do
  let k := opened.layers.rounds
  let signs := paired k t.ids
  layers s t.ids opened.layers
  batch (saltedTrace nonce s (k+1)) signs opened.table packet.trace
  batch (saltedAux nonce s (k+1)) signs opened.blind packet.mask

def plainValid (fuel : Nat) (s : Selection) (h : Nat) (packet : Packet)
    (t : Transcript s.field) : Step Unit := do
  let c ← quotient fuel t
  let p := s.field
  let (opened,rest) ← load (BatchBytes.proof p.q (encoding p).cast packet.initial t.betas t.ids packet.proof)
  let k := opened.layers.rounds
  let signs := paired k t.ids
  let blind ← load (BatchBytes.exactRead
    (BatchBytes.readBatch (BatchBytes.readCell p.q (encoding p).cast) (k+1) signs) rest)
  plainChecks s t packet opened blind
  guard (GoldLate.check t h c (opened.layers.openings t.ids) (opened.table.index signs) (blind.index signs))

def rotatedValid (fuel : Nat) (s : Selection) (nonce : Bytes) (h : Nat) (packet : Packet)
    (t : Transcript s.field) (r : Column → Residue s.field)
    (w : GoldRotatedLate.Weights s.field) (z : Residue s.field) (proof : Bytes) : Step Unit := do
  let c ← quotient fuel t
  let opened ← load (GoldRotatedLate.openings t proof)
  let signs := paired opened.layers.rounds t.ids
  rotatedChecks s t nonce packet opened
  guard (GoldLate.check t h c (opened.layers.openings t.ids)
    (GoldRotatedLate.openedRows opened.table signs)
    (GoldRotatedLate.adjust t h z r w (GoldRotatedLate.openedRows opened.blind signs)))

theorem plainValid_eq (proper : NativeMerkle.Proper hash) (fuel : Nat) (s : Selection)
    (pin : Bytes) (h : Nat) (packet : Packet) (t : Transcript s.field) :
    eval hash (plainValid fuel s h packet t) = GoldLate.valid hash fuel pin h packet t := by
  simp only [plainValid,plainChecks,eval_bind,eval_load,eval_guard,quotient_eq,
    layers_eq proper s pin t.header,batch_eq proper,trace_eq proper s _ pin t.header,
    scalar_eq proper s _ pin t.header,bind_assoc]
  rfl

theorem rotatedValid_eq (proper : NativeMerkle.Proper hash) (fuel : Nat) (s : Selection)
    (pin nonce : Bytes) (h : Nat) (packet : Packet) (t : Transcript s.field) (r : Column → Residue s.field)
    (w : GoldRotatedLate.Weights s.field) (z : Residue s.field) (proof : Bytes) :
    eval hash (rotatedValid fuel s nonce h packet t r w z proof) =
      GoldRotatedLate.valid hash fuel pin nonce h packet t r w z proof := by
  simp only [rotatedValid,rotatedChecks,eval_bind,eval_load,eval_guard,quotient_eq,
    layers_eq proper s pin t.header,batch_eq proper,saltedTrace_eq proper,saltedAux_eq proper,bind_assoc]
  rfl

-- Keep the paired table for the outside point. The digest containing
-- all eight openings enters only the later weight and fold requests.
def rotatedDerive (fuel : Nat) (s : Selection) (pin nonce table : Bytes)
    (size h : Nat) (packet : Packet) :
    Step (Transcript s.field × (Column → Residue s.field)) := do
  let p := s.field
  let shift ← load (NativeFri.cosetShift p size)
  guard (shift ≠ 0)
  let base : NativeFri.Public := ⟨none,size,table,packet.initial⟩
  let u ← read (NativeCalls.point fuel p pin base shift (List.range' 0 128))
  let rot := GoldRotatedLate.rotation s size shift
  let z := u / rot
  let rotated := (rot*shift)^size
  guard (rot ≠ 0 ∧ rotated ≠ 1 ∧ rotated ≠ shift^size ∧ z^size ≠ shift^size)
  let (r,proof) ← load (GoldRotatedLate.readThree p packet.proof)
  let (claim,rest) ← load (BatchBytes.readRow p.q (encoding p).cast proof)
  let msg := GoldRotatedLate.message table u rot claim r
  let header := {base with table := ← digest msg}
  let weights ← read (NativeCalls.weights fuel p (NativeAddress.scope pin header shift)
    (NativeAddress.row claim) (List.range 15))
  let w ← extra fuel p msg
  let rounds := size.log2 - 1
  let (roots,rest) ← load (BatchBytes.many BatchBytes.block (rounds-1) rest)
  let (terminal,tail) ← load (BatchBytes.readCell p.q (encoding p).cast rest)
  let roots := packet.initial :: roots
  let (betas,seed) ← read (NativeCalls.rounds fuel p (NativeFri.start p pin header shift claim) roots)
  let stream ← ask (seed ++ emit p terminal) (512*4)
  let draws ← load (BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) stream)
  let t : Transcript p := ⟨header,claim,radix s.passed rounds,shift,u,weights,roots,betas,terminal,draws⟩
  rotatedValid fuel s nonce h packet t r w z tail
  return (t,r)

theorem rotatedDerive_eq (proper : NativeMerkle.Proper hash) (fuel : Nat) (s : Selection)
    (pin nonce table : Bytes) (size h : Nat) (packet : Packet) :
    eval hash (rotatedDerive fuel s pin nonce table size h packet) =
      GoldRotatedLate.derive hash fuel s pin nonce table size h packet := by
  simp only [rotatedDerive,digest,eval_bind,eval_load,eval_guard,eval_read,eval_ask,eval_pure,
    NativeCalls.point_eq,NativeCalls.weights_eq,NativeCalls.rounds_eq,
    extra_eq,rotatedValid_eq proper fuel s pin,Option.bind_eq_bind,Option.bind_some]
  rfl

def plain (fuel : Nat) (raw compiled pin : Bytes) (active h bytes : Nat)
    (packet : Packet) : Step GoldLate.Result := do
  guard ([raw,compiled,pin,packet.trace,packet.mask,packet.initial].all (fun d => d.length == 32))
  guard (active ≤ 16384 ∧ bytes ≤ 2^20 ∧ 192*h ≤ bytes ∧ packet.proof.length ≤ 3*2^20)
  let s ← select pin
  let table ← binding "v1" raw compiled pin active h bytes packet
  let header : NativeFri.Public := ⟨none,4 * NativeProjection.size (active+h),table,packet.initial⟩
  let text := String.intercalate ":" (NativeFri.tokens header)
  let t ← read (NativeCalls.transcript fuel s.passed pin text packet.proof)
  guard (t.header.size = header.size ∧ t.header.table = table ∧ t.header.initial = packet.initial)
  plainValid fuel s h packet t
  return ⟨s,t,← plainContext pin packet⟩

theorem transcript_eq (hash : Suite) (fuel : Nat) (s : Selection) (pin : Bytes)
    (text : String) (proof : Bytes) :
    NativeCalls.eval hash (NativeCalls.transcript fuel s.passed pin text proof) =
      NativeFri.derive hash fuel s.passed pin text proof :=
  NativeCalls.derive_eq hash fuel s.passed pin text proof

theorem plain_eq (proper : NativeMerkle.Proper hash) (fuel : Nat) (raw compiled pin : Bytes)
    (active h bytes : Nat) (packet : Packet) :
    eval hash (plain fuel raw compiled pin active h bytes packet) =
      GoldLate.verify hash fuel raw compiled pin active h bytes packet := by
  simp only [plain,eval_bind,eval_guard,eval_select,plain_binding,eval_read,transcript_eq,
    plainValid_eq proper fuel _ pin,plainContext_eq,eval_pure]
  rfl

def rotated (fuel : Nat) (raw compiled pin nonce : Bytes) (active h bytes earlyRows : Nat)
    (packet : Packet) (plan : Record.Plan) : Step GoldRotatedLate.Result := do
  guard ([raw,compiled,pin,nonce,packet.trace,packet.mask,packet.initial].all
    (fun d => d.length == 32))
  guard (active ≤ 16384 ∧ 192 ≤ bytes ∧ bytes+2048 < 2^18 ∧ packet.proof.length ≤ 3*2^20)
  let n := (active+2049).nextPowerOfTwo
  guard (active+h = n ∧ 2049 ≤ h ∧ n ≤ 2^15)
  let s ← select pin
  let table ← binding "v3" raw compiled pin active h bytes packet
  let (t,r) ← rotatedDerive fuel s pin nonce table (4*n) h packet
  let ctx ← rotatedContext pin active h bytes earlyRows packet plan s t r
  return ⟨⟨s,t,ctx⟩,r⟩

theorem rotated_eq (proper : NativeMerkle.Proper hash) (fuel : Nat)
    (raw compiled pin nonce : Bytes) (active h bytes earlyRows : Nat)
    (packet : Packet) (plan : Record.Plan) :
    eval hash (rotated fuel raw compiled pin nonce active h bytes earlyRows packet plan) =
      GoldRotatedLate.verify hash fuel raw compiled pin nonce active h bytes earlyRows packet plan := by
  simp only [rotated,eval_bind,eval_guard,eval_select,padded_binding,rotatedDerive_eq proper,
    rotatedContext_eq,eval_pure]
  rfl

def run (fuel : Nat) (m : GoldProtocol.Mode) (P : Record.Plan)
    (raw compiled pin nonce : Bytes) (packet : Packet) : Step GoldProtocol.Reply := do
  match m with
  | .plain =>
    let late ← plain fuel raw compiled pin (GoldRequest.active P) 0 (GoldRequest.payload P) packet
    return ⟨late,none⟩
  | .padded =>
    let h := GoldRequest.spares P
    guard (GoldRequest.active P + h ≤ 32768)
    let late ← rotated fuel raw compiled pin nonce (GoldRequest.active P) h
      (GoldRequest.scalarBytes P) (2^GoldProtocol.depth P .padded) packet P
    return ⟨late.late,some late.values⟩

def program (fuel : Nat) (m : GoldProtocol.Mode) (P : Record.Plan)
    (raw compiled pin nonce : Bytes) (packet : Packet) : Program (Option GoldProtocol.Reply) :=
  (run fuel m P raw compiled pin nonce packet).run

theorem value (law : NativeJoint.Xof hash) (fuel : Nat) (m : GoldProtocol.Mode)
    (P : Record.Plan) (raw compiled pin nonce : Bytes) (packet : Packet) :
    (program fuel m P raw compiled pin nonce packet).value hash =
      GoldProtocol.route hash fuel m P raw compiled pin nonce packet := by
  have proper : NativeMerkle.Proper hash := fun msg => law.size .blake msg 32
  change eval hash (run ..) = _
  cases m <;> simp only [run,eval_bind,eval_guard,plain_eq proper,rotated_eq proper,eval_pure] <;> rfl

#print axioms plainValid_eq
#print axioms rotatedValid_eq
#print axioms rotatedDerive_eq
#print axioms plain_eq
#print axioms rotated_eq
#print axioms value
end No.GoldRouteCalls
