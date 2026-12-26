import NativeProjection

/- The selected-prime half of an experimental Goldilocks agreement proof. -/
namespace No.GoldLate
open Encoding PrimeField

structure Packet where
  trace : Bytes
  mask : Bytes
  initial : Bytes
  proof : Bytes

abbrev Result := (s : NativeProjection.Selection) × NativeFri.Transcript s.field × Bytes

def Result.sel (r : Result) := r.1
def Result.transcript (r : Result) : NativeFri.Transcript r.sel.field := r.2.1
def Result.context (r : Result) := r.2.2

private def tag (s : String) := s.toUTF8.data.toList

private def digest (hash : NativeFri.Suite) (msg : Bytes) : Option Bytes := do
  let d := hash.b3 msg 32
  guard (d.length = 32)
  return d

-- The shape comes from the original plan and comparison compiler. Both
-- Merkle commitments precede the outside point and all sixteen weights.
def binding (hash : NativeFri.Suite) (sourceDigest compiledDigest pin : Bytes)
    (active h bytes : Nat) (packet : Packet) : Option Bytes := do
  let profile ← digest hash (tag "No/gold/late-profile/v1" ++ sourceDigest ++
    compiledDigest ++ little 8 bytes)
  let trace ← digest hash (tag "No/trace/residual/v1" ++ pin ++ little 8 active ++ packet.trace)
  digest hash (tag "No/gold/masked-pair/v1" ++ profile ++ trace ++ little 8 h ++ packet.mask)

def Packet.context (packet : Packet) (hash : NativeFri.Suite) (pin : Bytes) :=
  digest hash (tag "No/gold/late-packet/v1" ++ pin ++ packet.trace ++ packet.mask ++
    packet.initial ++ little 8 packet.proof.length ++ packet.proof)

theorem binding_total (hash : NativeFri.Suite) (width : ∀ m, (hash.b3 m 32).length = 32)
    (sourceDigest compiledDigest pin : Bytes) (active h bytes : Nat) (packet : Packet) :
    ∃ table, binding hash sourceDigest compiledDigest pin active h bytes packet = some table ∧
      table.length = 32 := by
  simp [binding,digest,guard,width]

theorem Packet.context_total (packet : Packet) (hash : NativeFri.Suite)
    (width : ∀ m, (hash.b3 m 32).length = 32) (pin : Bytes) :
    ∃ c, packet.context hash pin = some c ∧ c.length = 32 := by
  simp [Packet.context,digest,guard,width]

variable {p : Modulus}

private def emit (p : Modulus) (x : Residue p) := little 32 (val p x)

def quotientWeight (hash : NativeFri.Suite) (fuel : Nat) (t : NativeFri.Transcript p) :=
  (NativeFri.challenge hash fuel p (tag "No/audit/masked-quotient/v1" ++
    t.header.table ++ emit p t.outside ++ BatchBytes.rowBytes (emit p) t.claim)).toOption

-- CheckedPaths.compose already includes one copy of Q. Adjust by (c-1)Q
-- and add the authenticated mask, exactly as in MaskedMix.payload.
private def combined (t : NativeFri.Transcript p) (c x : Residue p)
    (row : Air.Row (Residue p)) :=
  let n := t.header.size / 4
  let q := Air.constraint row / (x^n-1)
  CheckedPaths.compose n t.outside t.claimAt t.weights x row + (c-1)*q

-- All five columns use the same power and denominator at a given row.
-- Compute the quotient once as well. The rewrite holds even at a pole.
private def shared (t : NativeFri.Transcript p) (c x : Residue p)
    (row : Air.Row (Residue p)) :=
  let xn := x^(t.header.size / 4)
  let inv := (x-t.outside)⁻¹
  let q := Air.constraint row / (xn-1)
  let terms := Extraction.slots.flatMap fun j =>
    let v := Extraction.column (fun _ => row) j x
    [v, xn*v, (v-t.claimAt j)*inv]
  (terms.zip t.weights).foldl (fun acc p => acc + p.2*p.1) q + (c-1)*q

@[csimp] private theorem combined_eq : @combined = @shared := by
  funext p t c x row
  simp only [combined,shared,CheckedPaths.compose,Lean.Grind.Field.div_eq_mul_inv]

def check (t : NativeFri.Transcript p) (h : Nat) (c : Residue p)
    (layers : CheckedPaths.Openings (Residue p))
    (rows : CheckedPaths.Rows (Air.Row (Residue p))) (mask : CheckedPaths.Rows (Residue p)) :=
  let n := t.header.size / 4
  let rounds := CheckedPaths.depth layers
  decide (2^rounds = 2*n ∧ t.weights.length = 15) &&
  CheckedPaths.layers t.ids t.g t.shift layers &&
  (Merkle.Batch.ordered (Merkle.Batch.paired rounds t.ids)).all fun i =>
    match CheckedPaths.cell i layers, rows.lookup i, mask.lookup i with
    | some value, some row, some m =>
      let x := t.shift * t.g^i
      decide ((h = 0 → m = 0) ∧ value = m + combined t c x row)
    | _, _, _ => false

def valid (hash : NativeFri.Suite) (fuel : Nat) (pin : Bytes) (h : Nat)
    (packet : Packet) (t : NativeFri.Transcript p) : Option Unit := do
  let c ← quotientWeight hash fuel t
  let ids := t.ids
  let commit := NativeFri.commitments hash p pin t.header
  let (opened,rest) ← BatchBytes.proof p.q (encoding p).cast packet.initial t.betas ids packet.proof
  let k := opened.layers.rounds
  let signs := Merkle.Batch.paired k ids
  let blind ← BatchBytes.exactRead
    (BatchBytes.readBatch (BatchBytes.readCell p.q (encoding p).cast) (k+1) signs) rest
  guard (opened.layers.authenticate commit.scalar ids)
  guard (opened.raw commit ids = some packet.trace)
  guard (blind.root (commit.scalar (k+1)) (k+1) signs = some packet.mask)
  guard (check t h c (opened.layers.openings ids) (opened.table.index signs) (blind.index signs))

-- The native FRI seed uses the paired commitment as its raw table root.
-- The active count has already been absorbed inside binding. Construct
-- this header locally, since an ordinary residual header assumes h = 0.
def verify (hash : NativeFri.Suite) (fuel : Nat) (sourceDigest compiledDigest pin : Bytes)
    (active h bytes : Nat) (packet : Packet) : Option Result := do
  guard ([sourceDigest,compiledDigest,pin,packet.trace,packet.mask,packet.initial].all
    (fun d => d.length == 32))
  guard (active ≤ 16384 ∧ bytes ≤ 2^20 ∧ 192*h ≤ bytes ∧ packet.proof.length ≤ 3*2^20)
  let sel ← NativeProjection.select hash pin
  let table ← binding hash sourceDigest compiledDigest pin active h bytes packet
  let header : NativeFri.Public := ⟨none,4 * NativeProjection.size (active+h),table,packet.initial⟩
  let statement := String.intercalate ":" (NativeFri.tokens header)
  let t ← (NativeFri.derive hash fuel sel.passed pin statement packet.proof).toOption
  guard (t.header.size = header.size ∧ t.header.table = table ∧ t.header.initial = packet.initial)
  valid hash fuel pin h packet t
  return ⟨sel,t,← packet.context hash pin⟩

variable {hash : NativeFri.Suite} {fuel active h bytes : Nat}
    {sourceDigest compiledDigest pin : Bytes} {packet : Packet} {r : Result}

theorem sources (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r) :
    NativeProjection.select hash pin = some r.sel ∧ packet.context hash pin = some r.context ∧
    valid hash fuel pin h packet r.transcript = some () ∧
    ∃ table, binding hash sourceDigest compiledDigest pin active h bytes packet = some table ∧
      NativeFri.derive hash fuel r.sel.passed pin
        (String.intercalate ":" (NativeFri.tokens
          ⟨none,4 * NativeProjection.size (active+h),table,packet.initial⟩))
        packet.proof = .ok r.transcript := by
  unfold verify at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,select,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨table,bind,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,derive,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟩,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ctx,context,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  refine ⟨select,context,checked,table,bind,?_⟩
  cases e : NativeFri.derive hash fuel s.passed pin
      (String.intercalate ":" (NativeFri.tokens
        ⟨none,4 * NativeProjection.size (active+h),table,packet.initial⟩)) packet.proof with
  | error _ => rw [e] at derive; contradiction
  | ok x => rw [e] at derive; exact congrArg Except.ok (Option.some.inj derive)

theorem header (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r) :
    r.transcript.header.size = 4 * NativeProjection.size (active+h) ∧
    binding hash sourceDigest compiledDigest pin active h bytes packet =
      some r.transcript.header.table ∧ r.transcript.header.initial = packet.initial := by
  unfold verify at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨table,bind,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [guard] at same
  exact ⟨same.1,bind.trans (congrArg some same.2.1.symm),same.2.2⟩

theorem header_size
    (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r) :
    r.transcript.header.size = 4 * NativeProjection.size (active+h) := (header ok).1

theorem pinned (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r) :
    NativeProjection.select hash pin = some r.sel ∧ packet.context hash pin = some r.context :=
  ⟨(sources ok).1,(sources ok).2.1⟩

#print axioms combined_eq
#print axioms header
#print axioms sources
#print axioms pinned
end No.GoldLate
