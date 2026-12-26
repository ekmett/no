import GoldRotatedPaths

/- Only sparse digest calls and declarations are required. The mask and
   the three rotated columns share one four-cell leaf at each index. -/
namespace No.GoldRotatedLate
open Encoding PrimeField MerklePrefix Merkle.Batch CheckedPaths
open NativeMerkle (Proper Calls points trace LogLayers transcript)
open PaddingMask (Column)

def auxiliary (sel : NativeProjection.Selection) (d : Nat) : Format (Aux sel.field) where
  q := sel.field.q
  height := min d 17
  width := 4
  fits := (NativeMerkle.codec sel.passed).fits
  size := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.min_le_right d 17)) (by decide)
  columns := by decide
  repr := fun a => [val sel.field a.1,val sel.field (a.2 .x),val sel.field (a.2 .y),val sel.field (a.2 .z)]
  arity := fun _ => rfl
  cells := by simp [val_lt]
  unique := by
    intro x y eq
    simp only [List.cons.injEq] at eq
    have inj (a b : Residue sel.field) (h : val sel.field a = val sel.field b) : a = b :=
      Fin.ext h
    apply Prod.ext
    · exact inj _ _ eq.1
    · funext j
      cases j
      · exact inj _ _ eq.2.1
      · exact inj _ _ eq.2.2.1
      · exact inj _ _ eq.2.2.2.1
  zero := ⟨(encoding sel.field).cast 0, fun _ => (encoding sel.field).cast 0⟩
  blank := by simp [val_cast,List.replicate]

variable {hash : NativeFri.Suite} {fuel active h bytes earlyRows : Nat} {nonce : Bytes} {plan : Record.Plan} {hist : History}
    {sourceDigest compiledDigest pin : Bytes} {packet : GoldLate.Packet} {r : Result}

def traceSchema (nonce : Bytes) (sel : NativeProjection.Selection) (d : Nat) :=
  SaltedMerkle.format nonce .trace (trace sel.passed d)

def auxSchema (nonce : Bytes) (sel : NativeProjection.Selection) (d : Nat) :=
  SaltedMerkle.format nonce .aux (auxiliary sel d)

theorem trace_eq (sel : NativeProjection.Selection) (proper : Proper hash)
    {d : Nat} (small : d ≤ 17) :
    traceDigests hash nonce sel.field d =
      (traceSchema nonce sel d).hashes (NativeMerkle.digest proper) := by
  have eq := SaltedMerkle.framing (NativeMerkle.digest proper) nonce .trace
    (trace sel.passed d) rowBytes (by
      intro x
      simp only [trace,Codec.trace,NativeMerkle.codec,rowBytes,BatchBytes.rowBytes,Encoding.cells,
        List.flatMap_cons,List.flatMap_nil,Encoding.two_bytes,List.append_nil]
      rfl)
  conv => lhs; rw [← Nat.min_eq_left small]
  exact eq

theorem auxiliary_eq (sel : NativeProjection.Selection) (proper : Proper hash)
    {d : Nat} (small : d ≤ 17) :
    auxDigests hash nonce sel.field d =
      (auxSchema nonce sel d).hashes (NativeMerkle.digest proper) := by
  have eq := SaltedMerkle.framing (NativeMerkle.digest proper) nonce .aux
    (auxiliary sel d) auxBytes (by
      intro x
      simp only [auxiliary,auxBytes,threeBytes,Encoding.cells,List.flatMap_cons,
        List.flatMap_nil,Encoding.two_bytes,List.append_nil]
      rfl)
  conv => lhs; rw [← Nat.min_eq_left small]
  exact eq

noncomputable def rows (hist : History) (nonce : Bytes) (packet : GoldLate.Packet) (r : Result) :=
  let t := r.late.transcript
  fun x => (points hist (traceSchema nonce r.late.sel t.header.size.log2)
    .raw packet.trace t.g t.shift x).2

noncomputable def blind (hist : History) (nonce : Bytes) (packet : GoldLate.Packet) (r : Result) :=
  let t := r.late.transcript
  fun x => (points hist (auxSchema nonce r.late.sel t.header.size.log2)
    .raw packet.mask t.g t.shift x).2

noncomputable def mask (hist : History) (nonce : Bytes) (packet : GoldLate.Packet) (r : Result) :=
  fun x => (blind hist nonce packet r x).1

noncomputable def rotated (hist : History) (nonce : Bytes) (packet : GoldLate.Packet) (r : Result) :=
  fun j x => (blind hist nonce packet r x).2 j

def Logged (valid : Proper hash) (hist : History) (nonce : Bytes) (packet : GoldLate.Packet)
    (r : Result) :=
  let t := r.late.transcript
  let p := r.late.sel.field
  ∀ proof tail opened,
    readThree p packet.proof = some (r.values,proof) →
    Prefix t proof tail → openings t tail = some opened →
    let k := opened.layers.rounds
    let signs := paired k t.ids
    LogLayers r.late.sel.passed valid hist t.ids opened.layers ∧
    Calls valid hist (traceSchema nonce r.late.sel t.header.size.log2) .raw packet.trace signs opened.table ∧
    Calls valid hist (auxSchema nonce r.late.sel t.header.size.log2) .raw packet.mask signs opened.blind

theorem stable {pre : History} (later : History)
    (one : Event.declare (NativeMerkle.pin packet.trace) ∈ pre)
    (two : Event.declare (NativeMerkle.pin packet.mask) ∈ pre) :
    rows (later ++ pre) nonce packet r = rows pre nonce packet r ∧
    blind (later ++ pre) nonce packet r = blind pre nonce packet r := by
  simp only [rows,blind,NativeMerkle.stable one later,NativeMerkle.stable two later,and_self]

theorem schedule {p : Modulus} {t : NativeFri.Transcript p} {tail proof : Bytes} {opened : Opened p}
    (pre : Prefix t proof tail) (parsed : openings t tail = some opened)
    (low : 3 ≤ t.header.size.log2) :
    NativeMerkle.schedule opened.layers = t.roots.zip t.betas ∧
    NativeMerkle.terminal opened.layers = t.terminal ∧
    opened.layers.rounds+1 = t.header.size.log2 := by
  obtain ⟨_,_,_,_,blocks,roots,_,same⟩ := pre
  obtain ⟨⟨_,_⟩,read,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  cases parsed
  obtain ⟨steps,last⟩ := NativeMerkle.layers_read read
  refine ⟨steps,last,?_⟩
  dsimp only
  rw [← (NativeMerkle.sizes _ t.ids).1,steps,List.length_zip,same,Nat.min_self,roots,
    List.length_cons,NativeMerkle.many_length blocks]
  omega

theorem verify_paths_of_logged
    (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some r)
    (proper : Proper hash) (safe : Safe hist) (logged : Logged proper hist nonce packet r) :
    Verdict hash fuel sourceDigest compiledDigest pin active h bytes packet r
      (transcript r.late.sel.passed hist r.late.transcript)
      (rows hist nonce packet r) (mask hist nonce packet r) (rotated hist nonce packet r) := by
  obtain ⟨_,_,_,_,bind,hit⟩ := sources ok
  obtain ⟨sz,_,_,_,_,nz,_,_,_,proof,tail,w,read,extra,mix,pre,tested⟩ := derived hit
  obtain ⟨lo,hi,_,half,cert,range⟩ := domain ok
  have low : 3 ≤ r.late.transcript.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have high : r.late.transcript.header.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro too
    have := (Nat.le_log2 (by omega : r.late.transcript.header.size ≠ 0)).mp
      (show 18 ≤ r.late.transcript.header.size.log2 by omega)
    omega
  unfold valid at tested
  obtain ⟨c,weight,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨opened,parsed,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,layers,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,table,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,blindRoot,tested⟩ := Option.bind_eq_some_iff.mp tested
  simp [guard] at layers table blindRoot tested
  obtain ⟨calls,tableCalls,maskCalls⟩ := logged proof tail opened read pre parsed
  obtain ⟨steps,last,size⟩ := schedule pre parsed low
  have len : opened.layers.rounds = r.late.transcript.header.size.log2-1 := by omega
  have root : r.late.transcript.g^(2^opened.layers.rounds : Nat) = -1 := by rw [len,half,cert]
  have auth := NativeMerkle.auth safe (by omega) root nz calls layers
  rw [steps,last] at auth
  have sep := Coset.distinct root (checked_odd r.late.sel.passed) nz
  have traceHeight : (traceSchema nonce r.late.sel r.late.transcript.header.size.log2).height =
      opened.layers.rounds+1 := (Nat.min_eq_left high).trans size.symm
  have maskHeight : (auxSchema nonce r.late.sel r.late.transcript.header.size.log2).height =
      opened.layers.rounds+1 := (Nat.min_eq_left high).trans size.symm
  have traceMatch := NativeMerkle.calls_match (g:=r.late.transcript.g) (s:=r.late.transcript.shift)
    safe (by rw [traceHeight,Nat.pow_succ']; exact sep)
    (by rw [traceHeight]; exact paired_range _ _) tableCalls (by
      rw [size,trace_eq r.late.sel proper high] at table
      rw [traceHeight,size]
      simpa [Kind.wrap] using table)
  have maskMatch := NativeMerkle.calls_match (g:=r.late.transcript.g) (s:=r.late.transcript.shift)
    safe (by rw [maskHeight,Nat.pow_succ']; exact sep)
    (by rw [maskHeight]; exact paired_range _ _) maskCalls (by
      rw [size,auxiliary_eq r.late.sel proper high] at blindRoot
      rw [maskHeight,size]
      simpa [Kind.wrap] using blindRoot)
  have paths := checked (a:=rows hist nonce packet r) (M:=mask hist nonce packet r) (U:=rotated hist nonce packet r)
    (rot:=rotation r.late.sel (4 * NativeProjection.size (active+2049)) r.late.transcript.shift)
    auth (by rw [BatchBytes.depth_eq]; exact payload traceMatch)
    (by rw [BatchBytes.depth_eq]; exact payload maskMatch) cert range tested
  dsimp only [Verdict,Result.scale]
  rw [sz]
  exact ⟨NativeProjection.first (pinned ok).1,_,w,c,bind,extra,mix,weight,paths⟩

#print axioms trace_eq
#print axioms auxiliary_eq
#print axioms schedule
#print axioms stable
#print axioms verify_paths_of_logged
end No.GoldRotatedLate
