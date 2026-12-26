import BatchBytes
import PrimeField

/- Byte-level transcript for the native, late-prime FRI verifier.
   The enclosing verifier selects the field from the integer commitment
   and checks the public layout and the five projected openings. -/
namespace No.NativeFri
open Encoding PrimeField

-- Standard BLAKE3 XOF and SHAKE256, with requested output size in bytes.
-- SHAKE256 is used by field selection, outside this transcript.
structure Suite where
  b3 : Bytes → Nat → Bytes
  shake : Bytes → Nat → Bytes

structure Public where
  active : Option Nat
  size : Nat
  table : Bytes
  initial : Bytes

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def unhex : List Char → Option Bytes
  | [] => some []
  | a :: b :: cs => do
    let x ← nibble a
    let y ← nibble b
    return (16*x+y).toUInt8 :: (← unhex cs)
  | [_] => none

def parseDigest (s : String) : Option Bytes := do
  guard (s.length = 64)
  unhex s.toList

private def decimal (s : String) : Option Nat := do
  guard (s.length ≤ 6)
  let x ← s.toNat?
  guard (toString x = s)
  return x

-- All numeric fields fit six decimal digits under the public size cap.
-- The root hex is lowercase and the draw count is exactly "512".
private def fields (statement : String) : Option (Option Nat × String × String × String) :=
  match statement.splitOn ":" with
    | ["NO-FRI-4",size,"512",table,initial] => some (none,size,table,initial)
    | ["NO-FRI-5",used,size,"512",table,initial] => do
      pure (some (← decimal used),size,table,initial)
    | _ => none

def parse (statement : String) : Option Public := do
  let (active,size,table,initial) ← fields statement
  let size ← decimal size
  guard (8 ≤ size ∧ size ≤ 2^17 ∧ 2^size.log2 = size)
  if let some used := active then
    guard (used ≤ size/4 ∧ max 2 used.nextPowerOfTwo = size/4)
  return ⟨active,size,← parseDigest table,← parseDigest initial⟩

inductive Error where
  | malformed
  | badLength
  | exhausted
  | outsideExhausted
  | inconsistent
  deriving DecidableEq

def requireSome {A : Type} : Option A → Except Error A
  | none => .error .malformed
  | some x => .ok x

private def utf8 (s : String) := s.toUTF8.data.toList

private def request (hash : Suite) (msg : Bytes) (n : Nat) : Except Error Bytes :=
  let out := hash.b3 msg n
  if out.length = n then .ok out else .error .badLength

-- Merkle.Batch.recover expects total hash functions. Propagate an
-- invalid length to the root as [], unequal to every parsed digest.
private def digest (hash : Suite) (msg : Bytes) :=
  ((request hash msg 32).toOption).getD []

private def emit (p : Modulus) (x : Residue p) := little 32 (val p x)

def digests {A : Type} (hash : Suite) (p : Modulus) (size width : Nat) (row : A → Bytes) :
    Merkle.Batch.Digests A Bytes :=
  let tag := utf8 "No/merkle/row/v1" ++ little 32 p.q ++ little 8 size ++ little 8 width
  ⟨fun (i,r) => digest hash (tag ++ little 8 i ++ row r),
   fun l r => if l.length = 32 ∧ r.length = 32 then
     digest hash (utf8 "No/merkle/node/v1" ++ l ++ r) else []⟩

def commitments (hash : Suite) (p : Modulus) (integer : Bytes) (header : Public) :
    BatchBytes.Commitments (Residue p) where
  initial := header.initial
  table := header.table
  scalar h := digests hash p (2^h) 1 (emit p)
  trace := digests hash p header.size 5 (BatchBytes.rowBytes (emit p))
  wrap raw := match header.active with
    | none => raw
    | some used => if raw.length = 32 then digest hash
        (utf8 "No/trace/residual/v1" ++ integer ++ little 8 used ++ raw) else []

-- A degree-d polynomial has at most d roots. Try the d+1 consecutive
-- candidates starting at 2, failing closed if the scan runs out.
def cosetShift (p : Modulus) (size : Nat) : Option (Residue p) :=
  (List.range' 2 (size+1)).findSome? fun i =>
    let s := (encoding p).cast i
    if s^size = 1 then none else some s

-- field/fold.rs advances the same BLAKE3 stream on rejection.
-- Request successively longer prefixes to implement this cursor.
def draw (hash : Suite) (p : Modulus) (msg : Bytes) (offset : Nat) :
    Nat → Except Error (Residue p)
  | 0 => .error .exhausted
  | fuel+1 => do
    let stream ← request hash msg (offset+32)
    let v := decode (stream.drop offset) % 2^254
    if v < p.q then return (encoding p).cast v
    draw hash p msg (offset+32) fuel

def challenge (hash : Suite) (fuel : Nat) (p : Modulus) (msg : Bytes) :=
  draw hash p msg 0 fuel

-- Replaying one XOF input preserves successes and all refusal cases.
theorem challenge_eq {hash alt : Suite} {msg : Bytes}
    (same : ∀ n, hash.b3 msg n = alt.b3 msg n) (fuel : Nat) (p : Modulus) :
    challenge hash fuel p msg = challenge alt fuel p msg := by
  have requests (n : Nat) : request hash msg n = request alt msg n := by
    unfold request
    rw [same]
  suffices ∀ offset, draw hash p msg offset fuel = draw alt p msg offset fuel from this 0
  induction fuel with
  | zero => intro; rfl
  | succ k ih =>
    intro offset
    rw [draw,draw,requests]
    simp only [ih]

-- The outer 128 attempts belong to the protocol. The inner field
-- sampler's fuel is a local resource bound and exhaustion stops both.
def outsidePoint (hash : Suite) (fuel : Nat) (p : Modulus) (integer : Bytes)
    (header : Public) (shift : Residue p) : Except Error (Residue p) := do
  let msg := utf8 "No/trace/open/v1" ++ integer ++ little 32 p.q ++ emit p shift ++
    little 8 header.size ++ header.table
  let power := shift^header.size
  for i in [:128] do
    let u ← challenge hash fuel p (msg ++ little 4 i)
    if u ≠ 0 ∧ u^(header.size/4) ≠ 1 ∧ u^header.size ≠ power then return u
  throw .outsideExhausted

def mix (hash : Suite) (fuel : Nat) (p : Modulus) (integer : Bytes)
    (header : Public) (shift : Residue p) (claim : Air.Row (Residue p)) :=
  let msg := utf8 "No/quotient/mix/v2" ++ integer ++ little 32 p.q ++ header.table ++
    little 8 header.size ++ emit p shift ++ BatchBytes.rowBytes (emit p) claim
  (List.range 15).mapM fun i => challenge hash fuel p (msg ++ [i.toUInt8])

def start (p : Modulus) (integer : Bytes) (header : Public)
    (shift : Residue p) (claim : Air.Row (Residue p)) :=
  utf8 "No/fri/radix2/half/v4" ++ integer ++ little 32 p.q ++ emit p shift ++
    little 8 header.size ++ little 8 512 ++ header.table ++ BatchBytes.rowBytes (emit p) claim

-- Absorb each root, including the public first one, exactly once.
def folds (hash : Suite) (fuel : Nat) (p : Modulus) (msg : Bytes) :
    List Bytes → Except Error (List (Residue p) × Bytes)
  | [] => return ([],msg)
  | root::roots => do
    let next := msg ++ root
    let beta ← challenge hash fuel p next
    let (rest,final) ← folds hash fuel p (next ++ emit p beta) roots
    return (beta::rest,final)

def words : BatchBytes.Reader CheckedPaths.Word32 := fun b => do
  let cell := b.take 4
  guard (cell.length = 4)
  let x := decode cell
  if h : x < 2^32 then some (⟨x,h⟩, b.drop 4) else none

structure Transcript (p : Modulus) where
  header : Public
  claim : Air.Row (Residue p)
  g : Residue p
  shift : Residue p
  outside : Residue p
  weights : List (Residue p)
  roots : List Bytes
  betas : List (Residue p)
  terminal : Residue p
  draws : List CheckedPaths.Word32

variable {p : Modulus}

def Transcript.ids (r : Transcript p) := CheckedPaths.picked (r.header.size.log2-1) r.draws

def Transcript.claimAt (r : Transcript p) (j : Extraction.Slot) :=
  Extraction.column (fun _ => r.claim) j r.outside

variable {k a w : Nat}

def derive (hash : Suite) (fuel : Nat) (passed : PrimeCheck.test k a = some w)
    (integer : Bytes) (statement : String) (proof : Bytes) :
    Except Error (Transcript (checked passed)) := do
  if integer.length ≠ 32 then throw .malformed
  let p := checked passed
  let header ← requireSome (parse statement)
  let rounds := header.size.log2 - 1
  let g := radix passed rounds
  let shift ← requireSome (cosetShift p header.size)
  if shift = 0 then throw .malformed
  let (claim,b) ← requireSome (BatchBytes.readRow p.q (encoding p).cast proof)
  let (roots,b) ← requireSome (BatchBytes.many BatchBytes.block (rounds-1) b)
  let (terminal,_) ← requireSome (BatchBytes.readCell p.q (encoding p).cast b)
  let outside ← outsidePoint hash fuel p integer header shift
  let weights ← mix hash fuel p integer header shift claim
  let roots := header.initial :: roots
  let (betas,msg) ← folds hash fuel p (start p integer header shift claim) roots
  let stream ← request hash (msg ++ emit p terminal) (512*4)
  let draws ← requireSome (BatchBytes.exactRead (BatchBytes.many words 512) stream)
  return ⟨header,claim,g,shift,outside,weights,roots,betas,terminal,draws⟩

def Transcript.valid (r : Transcript p) (hash : Suite) (integer proof : Bytes) :=
  BatchBytes.verify p.q (encoding p).cast (commitments hash p integer r.header)
    r.betas r.ids r.g r.shift (r.header.size/4) r.outside r.weights proof

-- This only checks the FRI component. The caller must still check
-- layout and the expected openings using the same integer commitment.
def status (hash : Suite) (fuel : Nat) (passed : PrimeCheck.test k a = some w)
    (integer : Bytes) (statement : String) (proof : Bytes) :
    Except Error (Transcript (checked passed)) :=
  match derive hash fuel passed integer statement proof with
  | .error e => .error e
  | .ok r => if r.valid hash integer proof then .ok r else .error .inconsistent

def readChecked (hash : Suite) (fuel : Nat) (passed : PrimeCheck.test k a = some w)
    (integer : Bytes) (statement : String) (proof : Bytes) :
    Option (Transcript (checked passed)) :=
  (status hash fuel passed integer statement proof).toOption

variable {hash : Suite} {fuel : Nat} {passed : PrimeCheck.test k a = some w}
    {integer proof : Bytes} {statement : String} {r : Transcript (checked passed)}

theorem checked_iff :
    readChecked hash fuel passed integer statement proof = some r ↔
      derive hash fuel passed integer statement proof = .ok r ∧ r.valid hash integer proof = true := by
  unfold readChecked status
  cases h : derive hash fuel passed integer statement proof with
  | error e => simp [Except.toOption]
  | ok t => by_cases good : t.valid hash integer proof <;> simp [good,Except.toOption] <;> grind

private theorem bind_ok {A B : Type} {x : Except Error A} {f : A → Except Error B} {b : B}
    (ok : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem required {A : Type} {x : Option A} {a : A}
    (ok : requireSome x = .ok a) : x = some a := by
  cases x <;> simp_all [requireSome]

-- Every parameter passed to the batch verifier is determined by the
-- public inputs and proof prefix, before any query opening is read.
theorem sources (ok : derive hash fuel passed integer statement proof = .ok r) :
    let p := checked passed
    let rounds := r.header.size.log2-1
    integer.length = 32 ∧ parse statement = some r.header ∧
    r.g = radix passed rounds ∧ cosetShift p r.header.size = some r.shift ∧ r.shift ≠ 0 ∧
    outsidePoint hash fuel p integer r.header r.shift = .ok r.outside ∧
    mix hash fuel p integer r.header r.shift r.claim = .ok r.weights ∧
    ∃ b c d roots msg stream,
      BatchBytes.readRow p.q (encoding p).cast proof = some (r.claim,b) ∧
      BatchBytes.many BatchBytes.block (rounds-1) b = some (roots,c) ∧
      r.roots = r.header.initial::roots ∧
      BatchBytes.readCell p.q (encoding p).cast c = some (r.terminal,d) ∧
      folds hash fuel p (start p integer r.header r.shift r.claim) r.roots = .ok (r.betas,msg) ∧
      hash.b3 (msg ++ little 32 (val p r.terminal)) (512*4) = stream ∧
      stream.length = 512*4 ∧
      BatchBytes.exactRead (BatchBytes.many words 512) stream = some r.draws := by
  unfold derive at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i len
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨header,parseOk,ok⟩ := bind_ok ok
  obtain ⟨shift,shiftOk,ok⟩ := bind_ok ok
  split at ok
  · contradiction
  rename_i nz
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨⟨claim,b⟩,row,ok⟩ := bind_ok ok
  obtain ⟨⟨roots,c⟩,later,ok⟩ := bind_ok ok
  obtain ⟨⟨terminal,d⟩,endCell,ok⟩ := bind_ok ok
  obtain ⟨outside,outOk,ok⟩ := bind_ok ok
  obtain ⟨weights,mixOk,ok⟩ := bind_ok ok
  obtain ⟨⟨betas,msg⟩,foldOk,ok⟩ := bind_ok ok
  obtain ⟨stream,read,ok⟩ := bind_ok ok
  obtain ⟨draws,drawOk,ok⟩ := bind_ok ok
  obtain rfl := Except.ok.inj ok
  refine ⟨Classical.byContradiction len,required parseOk,rfl,required shiftOk,nz,outOk,mixOk,
    b,c,d,roots,msg,stream,required row,required later,rfl,required endCell,foldOk,?_,?_,required drawOk⟩
  all_goals unfold request at read; dsimp only at read; split at read
  all_goals first | contradiction | obtain rfl := Except.ok.inj read; first | rfl | assumption

theorem parse_size {header : Public} (ok : parse statement = some header) :
    8 ≤ header.size ∧ header.size ≤ 2^17 ∧ 2^header.size.log2 = header.size := by
  obtain ⟨⟨used,size,table,initial⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨n,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at valid
  cases used
  all_goals
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj ok
    exact valid

private theorem unhex_length {chars : List Char} {bs : Bytes} (ok : unhex chars = some bs) :
    chars.length = 2*bs.length := by
  cases chars with
  | nil => cases ok; rfl
  | cons x xs =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rw [unhex] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨tail,read,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      simp only [List.length_cons,unhex_length read]
      omega

private theorem digest_length {str : String} {bs : Bytes} (ok : parseDigest str = some bs) :
    bs.length = 32 := by
  unfold parseDigest at ok
  obtain ⟨_,len,data⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at len
  have twice := unhex_length data
  change str.length = 2*bs.length at twice
  omega

theorem parse_widths {header : Public} (ok : parse statement = some header) :
    header.table.length = 32 ∧ header.initial.length = 32 := by
  obtain ⟨⟨used,size,table,initial⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases used
  all_goals
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,tableOk,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,initialOk,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj ok
    exact ⟨digest_length tableOk,digest_length initialOk⟩

theorem derived_domain (ok : derive hash fuel passed integer statement proof = .ok r) :
    let n := r.header.size/4
    2 ≤ n ∧ r.header.size = 4*n ∧ 2^(r.header.size.log2-1) = 2*n ∧
    r.g^(2*n) = -1 ∧ r.shift ≠ 0 ∧ r.shift^(4*n) ≠ 1 := by
  obtain ⟨_,head,gen,shift,nz,_⟩ := sources ok
  obtain ⟨lo,hi,power⟩ := parse_size head
  have min : 3 ≤ r.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have max : r.header.size.log2 < 18 := by
    apply Nat.lt_of_not_ge
    intro h
    have := (Nat.le_log2 (by omega : r.header.size ≠ 0)).mp h
    omega
  have quarter : r.header.size = 4*(r.header.size/4) := by
    have eq : 2^(r.header.size.log2-2)*4 = r.header.size := by
      rw [show 4 = 2^2 from rfl,← Nat.pow_add,Nat.sub_add_cancel (by omega),power]
    omega
  have half : 2^(r.header.size.log2-1) = 2*(r.header.size/4) := by
    have eq : 2^(r.header.size.log2-1)*2 = r.header.size := by
      rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),power]
    omega
  refine ⟨by omega,quarter,half,?_,nz,?_⟩
  · rw [← half,gen]
    exact checked_radix passed (by omega)
  · rw [← quarter]
    obtain ⟨i,_,good⟩ := List.exists_of_findSome?_eq_some shift
    dsimp only at good
    split at good
    · contradiction
    · rw [← Option.some.inj good]; assumption

theorem domain (ok : readChecked hash fuel passed integer statement proof = some r) :
    let n := r.header.size/4
    2 ≤ n ∧ r.header.size = 4*n ∧ 2^(r.header.size.log2-1) = 2*n ∧
    r.g^(2*n) = -1 ∧ r.shift ≠ 0 ∧ r.shift^(4*n) ≠ 1 :=
  derived_domain (checked_iff.mp ok).1

-- The full proof reader and the preliminary transcript reader agree
-- on all five claims because both start at the very first proof byte.
private theorem claim_eq {row : Air.Row (Residue p)} {b initial betas ids}
    {decoded : BatchBytes.Proof (Residue p)}
    (read : BatchBytes.readRow p.q (encoding p).cast proof = some (row,b))
    (parsed : BatchBytes.exactRead
      (BatchBytes.proof p.q (encoding p).cast initial betas ids) proof = some decoded) :
    decoded.claim = row := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp (BatchBytes.exact_iff.mp parsed)
  obtain ⟨⟨claim,rest⟩,same,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans same))
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj more)
  rfl

/-- On a fixed transcript, successful verification yields authenticated
    observations. The hypotheses concern only commitment binding and
    prior-fixed oracle values. There is no separate claim assumption. -/
theorem observed {t : Sampling.Transcript (Residue (checked passed))}
    {table : Residue (checked passed) → Air.Row (Residue (checked passed))}
    (ok : readChecked hash fuel passed integer statement proof = some r)
    (fixed : let p := checked passed
             let c := commitments hash p integer r.header
             ∀ decoded, BatchBytes.exactRead (BatchBytes.proof p.q (encoding p).cast
                c.initial r.betas r.ids) proof = some decoded →
               BatchBytes.Fixed c.scalar r.ids r.g r.shift t decoded.layers ∧
               BatchBytes.TableBound decoded c r.ids (fun i => table (r.shift*r.g^i))) :
    CheckedPaths.Observed r.ids r.g r.shift t table (r.header.size/4) r.outside r.claimAt
      r.weights true := by
  obtain ⟨derived,valid⟩ := checked_iff.mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,read,_⟩ := sources derived
  refine BatchBytes.observed ?_ valid
  intro decoded parsed
  obtain ⟨layers,rows⟩ := fixed decoded parsed
  refine ⟨layers,rows,?_⟩
  have eq := claim_eq read parsed
  funext slot
  cases slot <;> simp [BatchBytes.Proof.claimAt,Transcript.claimAt,Extraction.column,eq]

-- For each concrete BLAKE3 request, the challenge is the first
-- canonical masked block. Every skipped block was out of range.
def maskedBlock (hash : Suite) (msg : Bytes) (j : Nat) :=
  decode ((hash.b3 msg (j*32+32)).drop (j*32)) % 2^254

private theorem firstAux {msg : Bytes} {x : Residue p} {start : Nat}
    (ok : draw hash p msg (start*32) fuel = .ok x) :
    ∃ j, start ≤ j ∧ j < start+fuel ∧
      (∀ i, start ≤ i → i ≤ j → (hash.b3 msg (i*32+32)).length = i*32+32) ∧
      (∀ i, start ≤ i → i < j → p.q ≤ maskedBlock hash msg i) ∧
      maskedBlock hash msg j = val p x := by
  induction fuel generalizing start with
  | zero => contradiction
  | succ fuel ih =>
    rw [draw] at ok
    obtain ⟨stream,read,ok⟩ := bind_ok ok
    unfold request at read
    dsimp only at read
    split at read
    · rename_i size
      obtain rfl := Except.ok.inj read
      dsimp only at ok
      split at ok
      · rename_i accepted
        obtain rfl := Except.ok.inj ok
        exact ⟨start,by omega,by omega,fun i lo hi => by rw [show i = start by omega]; exact size,
          by intros;omega,(val_cast p _ |>.trans (Nat.mod_eq_of_lt accepted)).symm⟩
      · rename_i rejected
        rw [← Nat.succ_mul] at ok
        obtain ⟨j,lo,hi,lens,bad,hit⟩ := ih ok
        refine ⟨j,by omega,by omega,?_,?_,hit⟩
        · intro i a b
          by_cases e : i = start
          · rw [e]; exact size
          · exact lens i (by omega) b
        · intro i a b
          by_cases e : i = start
          · rw [e]; exact Nat.le_of_not_gt rejected
          · exact bad i (by omega) b
    · contradiction

theorem challenge_first {msg : Bytes} {x : Residue p}
    (ok : challenge hash fuel p msg = .ok x) :
    ∃ j < fuel, (∀ i ≤ j, (hash.b3 msg (i*32+32)).length = i*32+32) ∧
      (∀ i < j, p.q ≤ maskedBlock hash msg i) ∧ maskedBlock hash msg j = val p x := by
  simpa using firstAux (start:=0) ok

private def sampleDigest := String.mk (List.replicate 64 'a')
private def sample (tag : String) :=
  parse (tag ++ ":" ++ sampleDigest ++ ":" ++ sampleDigest)

#guard (sample "NO-FRI-4:8:512").isSome
#guard (sample "NO-FRI-5:0:8:512").isSome
#guard (sample "NO-FRI-5:32768:131072:512").isSome
#guard (sample "NO-FRI-4:08:512").isNone
#guard (sample "NO-FRI-4:8:0512").isNone
#guard (sample "NO-FRI-4:12:512").isNone
#guard (sample "NO-FRI-5:00:8:512").isNone
#guard (sample "NO-FRI-5:3:8:512").isNone
#guard (sample "NO-FRI-5:1:16:512").isNone
#guard (parseDigest (String.mk (List.replicate 64 'A'))).isNone
#guard (parseDigest sampleDigest) == some (List.replicate 32 170)
#guard (BatchBytes.exactRead (BatchBytes.many words 2) [1,2,3,4,5,6,7,8]).map
  (CheckedPaths.picked 12) == some [513,1541]

#print axioms challenge_first
#print axioms challenge_eq
#print axioms sources
#print axioms checked_iff
#print axioms parse_widths
#print axioms domain
#print axioms observed
-- Lowercase hex and canonical decimal fields for the two public
-- statement formats. The serializer supplies the colon separators.
private def digit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else 87+n)

private theorem digit_ok (n : Nat) (lt : n < 16) :
    nibble (digit n) = some n ∧ digit n ≠ ':' := by
  have all : ∀ i : Fin 16, nibble (digit i.val) = some i.val ∧ digit i.val ≠ ':' := by decide
  exact all ⟨n,lt⟩

private def hex : Bytes → List Char
  | [] => []
  | b::bs => digit (b.toNat/16) :: digit (b.toNat%16) :: hex bs

private theorem hex_ok (bs : Bytes) : unhex (hex bs) = some bs ∧ ':' ∉ hex bs := by
  induction bs with
  | nil => exact ⟨rfl,by simp [hex]⟩
  | cons b bs ih =>
    have : b.toNat < 256 := b.toNat_lt
    obtain ⟨hi,a⟩ := digit_ok (b.toNat/16) (by omega)
    obtain ⟨lo,c⟩ := digit_ok (b.toNat%16) (by omega)
    have byte : (16*(b.toNat/16)+b.toNat%16).toUInt8 = b := by
      rw [Nat.add_comm,Nat.mod_add_div]
      simp
    simp only [hex,unhex,hi,lo,ih.1,Option.bind_eq_bind,Option.bind_some,byte]
    exact ⟨rfl,by simp [Ne.symm a,Ne.symm c,ih.2]⟩

def tokens (h : Public) : List String :=
  let rest := [toString h.size,"512",String.mk (hex h.table),String.mk (hex h.initial)]
  match h.active with
  | none => "NO-FRI-4" :: rest
  | some n => "NO-FRI-5" :: toString n :: rest

theorem clean_tokens (h : Public) (numbers : ∀ n : Nat, ':' ∉ (toString n).data) :
    ∀ x ∈ tokens h, ':' ∉ x.data := by
  unfold tokens
  split <;> simp only [List.forall_mem_cons] <;>
    first | exact ⟨by decide,numbers _,by decide,(hex_ok _).2,(hex_ok _).2,by simp⟩
          | exact ⟨by decide,numbers _,numbers _,by decide,(hex_ok _).2,(hex_ok _).2,by simp⟩

theorem parse_tokens {h : Public} (split : statement.splitOn ":" = tokens h)
    (numbers : ∀ n : Nat, n ≤ 2^17 → (toString n).length ≤ 6 ∧ (toString n).toNat? = some n)
    (size : 8 ≤ h.size ∧ h.size ≤ 2^17 ∧ 2^h.size.log2 = h.size)
    (count : ∀ n, h.active = some n → n ≤ h.size/4 ∧ max 2 n.nextPowerOfTwo = h.size/4)
    (table : h.table.length = 32) (initial : h.initial.length = 32) :
    parse statement = some h := by
  have read (n : Nat) (small : n ≤ 2^17) : decimal (toString n) = some n := by
    simp [decimal,guard,(numbers n small).1,(numbers n small).2]
  have digest (b : Bytes) (len : b.length = 32) :
      parseDigest (String.mk (hex b)) = some b := by
    have eq := (hex_ok b).1
    have correct : (String.mk (hex b)).length = 64 := (unhex_length eq).trans (by rw [len])
    simp [parseDigest,guard,correct,eq]
  obtain ⟨used,n,t,i⟩ := h
  have readN := read n size.2.1
  cases used with
  | none => simp [parse,fields,split,tokens,readN,size,guard,digest _ table,digest _ initial]
  | some k =>
    obtain ⟨bound,pad⟩ := count k rfl
    have readK := read k (by simp only at size bound; omega)
    simp [parse,fields,split,tokens,readK,readN,size,bound,pad,guard,digest _ table,digest _ initial]

#print axioms parse_tokens
end No.NativeFri
