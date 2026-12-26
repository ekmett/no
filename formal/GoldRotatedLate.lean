import SaltedMerkle
import GoldLate
import GoldRequest

/- Padded scalar-reserve profile. Keep the native five-column claims
   unchanged until the public request is formed. The auxiliary batch
   opens the mask and the three rotated reserve polynomials together. -/
namespace No.GoldRotatedLate
open Encoding PrimeField
open PaddingMask (Column)

abbrev Result := (late : GoldLate.Result) × (Column → Residue late.sel.field)
def Result.late (r : Result) := r.1
def Result.values (r : Result) : Column → Residue r.late.sel.field := r.2

private def tag (s : String) := s.toUTF8.data.toList

private def digest (hash : NativeFri.Suite) (msg : Bytes) : Option Bytes := do
  let d := hash.b3 msg 32
  guard (d.length = 32)
  return d

def binding (hash : NativeFri.Suite) (sourceDigest compiledDigest pin : Bytes)
    (active h bytes : Nat) (packet : GoldLate.Packet) : Option Bytes := do
  let profile ← digest hash (tag "No/gold/late-profile/v3" ++ sourceDigest ++
    compiledDigest ++ little 8 bytes)
  let trace ← digest hash (tag "No/trace/residual/v1" ++ pin ++ little 8 active ++ packet.trace)
  digest hash (tag "No/gold/masked-pair/v3" ++ profile ++ trace ++ little 8 h ++ packet.mask)

private def triple {A : Type} (x y z : A) : Column → A
  | .x => x
  | .y => y
  | .z => z

def readThree (p : Modulus) : BatchBytes.Reader (Column → Residue p) := fun b => do
  let read := BatchBytes.readCell p.q (encoding p).cast
  let (x,b) ← read b
  let (y,b) ← read b
  let (z,b) ← read b
  return (triple x y z,b)

abbrev Aux (p : Modulus) := Residue p × (Column → Residue p)

def readAux (p : Modulus) : BatchBytes.Reader (Aux p) := fun b => do
  let (m,b) ← BatchBytes.readCell p.q (encoding p).cast b
  let (r,b) ← readThree p b
  return ((m,r),b)

variable {p : Modulus}
private def emit (p : Modulus) (x : Residue p) := little 32 (val p x)
def threeBytes (r : Column → Residue p) := [r .x,r .y,r .z].flatMap (emit p)
def rowBytes (row : Air.Row (Residue p)) := BatchBytes.rowBytes (emit p) row
def auxBytes (a : Aux p) := emit p a.1 ++ threeBytes a.2

-- Rotation maps the native coset to a disjoint coset, using the
-- generator of twice its order or, for the exceptional shift, four times.
def rotation (s : NativeProjection.Selection) (size : Nat) (shift : Residue s.field) :=
  radix s.passed (size.log2 + if shift^size = -1 then 1 else 0)

def message (table : Bytes) (u rot : Residue p) (claim : Air.Row (Residue p))
    (r : Column → Residue p) :=
  tag "No/gold/rotated-columns/v3" ++ table ++ emit p u ++ emit p rot ++
    BatchBytes.rowBytes (emit p) claim ++ threeBytes r

abbrev Weights (p : Modulus) := Column → Residue p × Residue p × Residue p

def extraWeights (hash : NativeFri.Suite) (fuel : Nat) (p : Modulus) (msg : Bytes) :
    Option (Weights p) := do
  let draw := fun (i j : UInt8) => (NativeFri.challenge hash fuel p (msg ++ [i,j])).toOption
  let row : UInt8 → Option (Residue p × Residue p × Residue p) := fun i => do
    let a ← draw i 0
    let b ← draw i 1
    let c ← draw i 2
    return (a,b,c)
  return triple (← row 0) (← row 1) (← row 2)

def added (n h : Nat) (z : Residue p) (r : Column → Residue p) (w : Weights p)
    (x : Residue p) (a : Aux p) :=
  let term := fun j =>
    let (d,e,f) := w j
    let v := a.2 j
    d*((v-r j)/(x-z)) + e*(x^n*v) + f*(x^(2*n-h)*v)
  a.1 + term .x + term .y + term .z

-- Hoist both powers and the reciprocal out of the three coordinates.
private def shared (n h : Nat) (z : Residue p) (r : Column → Residue p) (w : Weights p)
    (x : Residue p) (a : Aux p) :=
  let xn := x^n
  let high := x^(2*n-h)
  let inv := (x-z)⁻¹
  let term := fun j =>
    let (d,e,f) := w j
    let v := a.2 j
    d*((v-r j)*inv) + e*(xn*v) + f*(high*v)
  a.1 + term .x + term .y + term .z

@[csimp] private theorem added_eq : @added = @shared := by
  funext p n h z r w x a
  simp only [added,shared,Lean.Grind.Field.div_eq_mul_inv]

-- The old check already authenticates the quotient plus fifteen terms.
-- Fold the nine rotated terms into its additive mask at each opened row.
def adjust (t : NativeFri.Transcript p) (h : Nat) (z : Residue p)
    (r : Column → Residue p) (w : Weights p) (aux : CheckedPaths.Rows (Aux p)) :=
  aux.map fun (i,a) => (i,added (t.header.size/4) h z r w (t.shift*t.g^i) a)

-- Scalar FRI layers retain the ordinary native hash codec. Only the
-- prior trace and auxiliary batches contain a fresh salt per opened row.
structure Opened (p : Modulus) where
  layers : BatchBytes.Layers (Residue p)
  table : BatchBytes.Batch (SaltedMerkle.Row (Air.Row (Residue p)))
  blind : BatchBytes.Batch (SaltedMerkle.Row (Aux p))

def openings (t : NativeFri.Transcript p) (proof : Bytes) : Option (Opened p) := do
  let (layers,tail) ← BatchBytes.readLayers (BatchBytes.readCell p.q (encoding p).cast)
    t.ids t.terminal (t.roots.zip t.betas) proof
  let signs := Merkle.Batch.paired layers.rounds t.ids
  let (table,tail) ← BatchBytes.readBatch
    (SaltedMerkle.read (BatchBytes.readRow p.q (encoding p).cast)) (layers.rounds+1) signs tail
  let blind ← BatchBytes.exactRead
    (BatchBytes.readBatch (SaltedMerkle.read (readAux p)) (layers.rounds+1) signs) tail
  return ⟨layers,table,blind⟩

def openedRows {A : Type} (cells : BatchBytes.Batch (SaltedMerkle.Row A)) (ids : List Nat) :=
  (cells.index ids).map fun (i,v) => (i,v.2)

def traceDigests (hash : NativeFri.Suite) (nonce : Bytes) (p : Modulus) (k : Nat) :=
  SaltedMerkle.digests (fun msg => hash.b3 msg 32) nonce .trace
    (MerklePrefix.nativeHeader p.q k 5) (rowBytes (p:=p))

def auxDigests (hash : NativeFri.Suite) (nonce : Bytes) (p : Modulus) (k : Nat) :=
  SaltedMerkle.digests (fun msg => hash.b3 msg 32) nonce .aux
    (MerklePrefix.nativeHeader p.q k 4) (auxBytes (p:=p))

def valid (hash : NativeFri.Suite) (fuel : Nat) (pin nonce : Bytes) (h : Nat)
    (packet : GoldLate.Packet) (t : NativeFri.Transcript p) (r : Column → Residue p)
    (w : Weights p) (z : Residue p) (proof : Bytes) : Option Unit := do
  let c ← GoldLate.quotientWeight hash fuel t
  let ids := t.ids
  let commit := NativeFri.commitments hash p pin t.header
  let opened ← openings t proof
  let k := opened.layers.rounds
  let signs := Merkle.Batch.paired k ids
  guard (opened.layers.authenticate commit.scalar ids)
  guard (opened.table.root (traceDigests hash nonce p (k+1)) (k+1) signs = some packet.trace)
  guard (opened.blind.root (auxDigests hash nonce p (k+1)) (k+1) signs = some packet.mask)
  guard (GoldLate.check t h c (opened.layers.openings ids) (openedRows opened.table signs)
    (adjust t h z r w (openedRows opened.blind signs)))

-- Only the outside point uses the paired commitment. The native
-- mixing and folds use the digest of all eight openings.
def derive (hash : NativeFri.Suite) (fuel : Nat) (s : NativeProjection.Selection)
    (pin nonce table : Bytes) (size h : Nat) (packet : GoldLate.Packet) :
    Option (NativeFri.Transcript s.field × (Column → Residue s.field)) := do
  let p := s.field
  let shift ← NativeFri.cosetShift p size
  guard (shift ≠ 0)
  let base : NativeFri.Public := ⟨none,size,table,packet.initial⟩
  let u ← (NativeFri.outsidePoint hash fuel p pin base shift).toOption
  let rot := rotation s size shift
  let z := u / rot
  let rotated := (rot*shift)^size
  guard (rot ≠ 0 ∧ rotated ≠ 1 ∧ rotated ≠ shift^size ∧ z^size ≠ shift^size)
  let (r,proof) ← readThree p packet.proof
  let (claim,rest) ← BatchBytes.readRow p.q (encoding p).cast proof
  let msg := message table u rot claim r
  let header := { base with table := ← digest hash msg }
  let weights ← (NativeFri.mix hash fuel p pin header shift claim).toOption
  let extra ← extraWeights hash fuel p msg
  let rounds := size.log2 - 1
  let (roots,rest) ← BatchBytes.many BatchBytes.block (rounds-1) rest
  let (terminal,tail) ← BatchBytes.readCell p.q (encoding p).cast rest
  let roots := packet.initial :: roots
  let (betas,seed) ← (NativeFri.folds hash fuel p (NativeFri.start p pin header shift claim)
    roots).toOption
  let draws ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
    (hash.b3 (seed ++ emit p terminal) (512*4))
  let t : NativeFri.Transcript p :=
    ⟨header,claim,radix s.passed rounds,shift,u,weights,roots,betas,terminal,draws⟩
  valid hash fuel pin nonce h packet t r extra z tail
  return (t,r)

-- Reconstruct the query XOF input using the checked fold schedule.
def drawMessage (pin : Bytes) (t : NativeFri.Transcript p) : Bytes :=
  let start := NativeFri.start p pin t.header t.shift t.claim
  let seed := (t.roots.zip t.betas).foldl
    (fun acc (d,b) => (acc ++ d) ++ emit p b) start
  seed ++ emit p t.terminal

-- Only the canonical scalar prefix is used in the next challenge.
-- No row salts, opening paths or variable-length proof bytes enter C.
def nativePrefix (t : NativeFri.Transcript p) (values : Column → Residue p) :=
  threeBytes values ++ rowBytes t.claim ++ t.roots.tail.flatten ++ emit p t.terminal

private abbrev commit (hash : NativeFri.Suite) (pin : Bytes) (active h bytes earlyRows : Nat)
    (packet : GoldLate.Packet) (s : NativeProjection.Selection)
    (t : NativeFri.Transcript s.field) (values : Column → Residue s.field)
    (request : EarlyRows.Statement Column) : Option Bytes := do
  let replies := [Column.x,.y,.z].flatMap fun j => little 32 (request.reply j)
  let d ← digest hash (drawMessage pin t ++ tag "No/gold/late-draw/v3")
  let fields := [active,h,bytes,active+h,earlyRows].flatMap (little 8)
  let rot := rotation s t.header.size t.shift
  digest hash (tag "No/gold/late-commitment/v3" ++ pin ++ fields ++ little 32 s.field.q ++
    emit s.field t.outside ++ emit s.field rot ++ packet.trace ++ packet.mask ++
    packet.initial ++ nativePrefix t values ++ replies ++ d)

def context (hash : NativeFri.Suite) (pin : Bytes) (active h bytes earlyRows : Nat)
    (packet : GoldLate.Packet) (plan : Record.Plan) (s : NativeProjection.Selection)
    (t : NativeFri.Transcript s.field) (values : Column → Residue s.field) : Option Bytes := do
  let request ← GoldRequest.deriveScalar plan h s t values
  commit hash pin active h bytes earlyRows packet s t values request

theorem context_proof (hash : NativeFri.Suite) (pin : Bytes) (active h bytes earlyRows : Nat)
    (packet : GoldLate.Packet) (plan : Record.Plan) (s : NativeProjection.Selection)
    (t : NativeFri.Transcript s.field) (values : Column → Residue s.field) (other : Bytes) :
    context hash pin active h bytes earlyRows {packet with proof := other} plan s t values =
      context hash pin active h bytes earlyRows packet plan s t values := rfl

private def inspect {α : Type} (hash : NativeFri.Suite) (fuel : Nat)
    (sourceDigest compiledDigest pin nonce : Bytes)
    (active h bytes : Nat) (packet : GoldLate.Packet)
    (accept : (s : NativeProjection.Selection) → NativeFri.Transcript s.field →
      (Column → Residue s.field) → Option α) : Option α := do
  guard ([sourceDigest,compiledDigest,pin,nonce,packet.trace,packet.mask,packet.initial].all
    (fun d => d.length == 32))
  guard (active ≤ 16384 ∧ 192 ≤ bytes ∧ bytes+2048 < 2^18 ∧ packet.proof.length ≤ 3*2^20)
  let n := (active+2049).nextPowerOfTwo
  guard (active+h = n ∧ 2049 ≤ h ∧ n ≤ 2^15)
  let s ← NativeProjection.select hash pin
  let table ← binding hash sourceDigest compiledDigest pin active h bytes packet
  let (t,r) ← derive hash fuel s pin nonce table (4*n) h packet
  accept s t r

def verify (hash : NativeFri.Suite) (fuel : Nat) (sourceDigest compiledDigest pin nonce : Bytes)
    (active h bytes earlyRows : Nat) (packet : GoldLate.Packet) (plan : Record.Plan) :
    Option Result :=
  inspect hash fuel sourceDigest compiledDigest pin nonce active h bytes packet fun s t r => do
    let ctx ← context hash pin active h bytes earlyRows packet plan s t r
    return ⟨⟨s,t,ctx⟩,r⟩

-- The rotated context commits to the scalar replies. Keep the
-- statement that produced them for the subsequent early check.
def withRequest (hash : NativeFri.Suite) (fuel : Nat) (sourceDigest compiledDigest pin nonce : Bytes)
    (active h bytes earlyRows : Nat) (packet : GoldLate.Packet) (plan : Record.Plan) :
    Option (Result × EarlyRows.Statement Column) :=
  inspect hash fuel sourceDigest compiledDigest pin nonce active h bytes packet fun s t r => do
    let request ← GoldRequest.deriveScalar plan h s t r
    let ctx ← commit hash pin active h bytes earlyRows packet s t r request
    return (⟨⟨s,t,ctx⟩,r⟩,request)

variable {hash : NativeFri.Suite} {fuel active h bytes earlyRows : Nat} {nonce : Bytes}
    {plan : Record.Plan}
    {sourceDigest compiledDigest pin : Bytes} {packet : GoldLate.Packet} {r : Result}

theorem withRequest_eq :
    withRequest hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan =
      (verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan).bind
        fun v => (GoldRequest.deriveScalar plan h v.late.sel v.late.transcript v.values).map (v,·) := by
  simp only [withRequest,verify,inspect,Option.bind_eq_bind,Option.bind_assoc]
  iterate 6
    apply Option.bind_congr
    intro _ _
  rename_i tr _
  obtain ⟨t,values⟩ := tr
  simp only [context,Option.bind_eq_bind,Option.bind_assoc]
  apply Option.bind_congr
  intro request generated
  apply Option.bind_congr
  intro ctx _
  simp only [Option.pure_def,Option.bind_some,Result.late,Result.values,
    GoldLate.Result.sel,GoldLate.Result.transcript,generated,Option.map_some]

#print axioms withRequest_eq

theorem pinned (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some r) :
    NativeProjection.select hash pin = some r.late.sel ∧
    context hash pin active h bytes earlyRows packet plan r.late.sel r.late.transcript r.values =
      some r.late.context := by
  unfold verify at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,selected,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ctx,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨selected,ctx⟩


-- The two choices of table digest are intentional. The paired root
-- fixes the outside point and the digest covering all eight claims
-- then fixes the native mixing weights, fold stream and query draws.
theorem native_transcript {s : NativeProjection.Selection} {size : Nat} {table : Bytes}
    {t : NativeFri.Transcript s.field} {values : Column → Residue s.field}
    (ok : derive hash fuel s pin nonce table size h packet = some (t,values)) :
    let p := s.field
    let rot := rotation s size t.shift
    let msg := message table t.outside rot t.claim values
    (NativeFri.outsidePoint hash fuel p pin ⟨none,size,table,packet.initial⟩ t.shift).toOption =
      some t.outside ∧
    hash.b3 msg 32 = t.header.table ∧
    (NativeFri.mix hash fuel p pin t.header t.shift t.claim).toOption = some t.weights ∧
    ∃ proof rest tail ds beforeTerm w seed,
      readThree p packet.proof = some (values,proof) ∧
      BatchBytes.readRow p.q (encoding p).cast proof = some (t.claim,rest) ∧
      BatchBytes.many BatchBytes.block (size.log2-1-1) rest = some (ds,beforeTerm) ∧
      t.roots = packet.initial :: ds ∧
      BatchBytes.readCell p.q (encoding p).cast beforeTerm = some (t.terminal,tail) ∧
      extraWeights hash fuel p msg = some w ∧
      (NativeFri.folds hash fuel p (NativeFri.start p pin t.header t.shift t.claim)
        t.roots).toOption = some (t.betas,seed) ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash.b3 (seed ++ little 32 (val p t.terminal)) (512*4)) = some t.draws ∧
      valid hash fuel pin nonce h packet t values w (t.outside/rot) tail = some () := by
  unfold derive at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,point,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,claim,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,digestRead,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,mix,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,weights,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,ds,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,term,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,folds,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,draws,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟩,tested,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp digestRead
  exact ⟨point,Option.some.inj eq,mix,_,_,_,_,_,_,_,read,claim,ds,rfl,term,weights,folds,draws,tested⟩

#print axioms added_eq
#print axioms context_proof
#print axioms pinned
#print axioms native_transcript
end No.GoldRotatedLate
