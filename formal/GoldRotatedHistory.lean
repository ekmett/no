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

variable {hash : NativeFri.Suite} {fuel active h bytes : Nat} {hist : History}
    {sourceDigest compiledDigest pin : Bytes} {packet : GoldLate.Packet} {r : Result}

theorem auxiliary_eq (sel : NativeProjection.Selection) (proper : Proper hash)
    {d : Nat} (small : d ≤ 17) :
    NativeFri.digests hash sel.field (2^d) 4 auxBytes =
      (auxiliary sel d).hashes (NativeMerkle.digest proper) := by
  rw [show 2^d = 2^(auxiliary sel d).height by rw [show (auxiliary sel d).height = d from
    Nat.min_eq_left small]]
  apply NativeMerkle.framing proper (auxiliary sel d) sel.field rfl rfl
  intro x
  simp only [auxiliary,auxBytes,threeBytes,Encoding.cells,List.flatMap_cons,
    List.flatMap_nil,Encoding.two_bytes,List.append_nil]
  rfl

noncomputable def rows (hist : History) (packet : GoldLate.Packet) (r : Result) :=
  let t := r.late.transcript
  points hist (trace r.late.sel.passed t.header.size.log2) .raw packet.trace t.g t.shift

noncomputable def blind (hist : History) (packet : GoldLate.Packet) (r : Result) :=
  let t := r.late.transcript
  points hist (auxiliary r.late.sel t.header.size.log2) .raw packet.mask t.g t.shift

noncomputable def mask (hist : History) (packet : GoldLate.Packet) (r : Result) :=
  fun x => (blind hist packet r x).1

noncomputable def rotated (hist : History) (packet : GoldLate.Packet) (r : Result) :=
  fun j x => (blind hist packet r x).2 j

def Logged (valid : Proper hash) (hist : History) (packet : GoldLate.Packet) (r : Result) :=
  let t := r.late.transcript
  let p := r.late.sel.field
  ∀ proof opened tail batch,
    readThree p packet.proof = some (r.values,proof) →
    BatchBytes.proof p.q (encoding p).cast packet.initial t.betas t.ids proof =
      some (opened,tail) →
    let k := opened.layers.rounds
    let signs := paired k t.ids
    BatchBytes.exactRead (BatchBytes.readBatch (readAux p) (k+1) signs) tail = some batch →
    LogLayers r.late.sel.passed valid hist t.ids opened.layers ∧
    Calls valid hist (trace r.late.sel.passed t.header.size.log2) .raw packet.trace signs opened.table ∧
    Calls valid hist (auxiliary r.late.sel t.header.size.log2) .raw packet.mask signs batch

theorem stable {pre : History} (later : History)
    (one : Event.declare (NativeMerkle.pin packet.trace) ∈ pre)
    (two : Event.declare (NativeMerkle.pin packet.mask) ∈ pre) :
    rows (later ++ pre) packet r = rows pre packet r ∧
    blind (later ++ pre) packet r = blind pre packet r :=
  ⟨NativeMerkle.stable one later _ _ _ _,NativeMerkle.stable two later _ _ _ _⟩

theorem verify_paths_of_logged
    (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r)
    (proper : Proper hash) (safe : Safe hist) (logged : Logged proper hist packet r) :
    Verdict hash fuel sourceDigest compiledDigest pin active h bytes packet r
      (transcript r.late.sel.passed hist r.late.transcript)
      (rows hist packet r) (mask hist packet r) (rotated hist packet r) := by
  obtain ⟨_,_,_,_,bind,hit⟩ := sources ok
  obtain ⟨sz,initial,_,_,_,nz,_,_,_,proof,w,read,extra,mix,pre,tested⟩ := derived hit
  obtain ⟨lo,hi,power,half,cert,range⟩ := domain ok
  have low : 3 ≤ r.late.transcript.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have high : r.late.transcript.header.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro too
    have := (Nat.le_log2 (by omega : r.late.transcript.header.size ≠ 0)).mp
      (show 18 ≤ r.late.transcript.header.size.log2 by omega)
    omega
  unfold valid at tested
  obtain ⟨c,weight,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨⟨opened,tail⟩,parsed,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨batch,parsedMask,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,layers,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,table,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,blindRoot,tested⟩ := Option.bind_eq_some_iff.mp tested
  simp [guard] at layers table blindRoot tested
  obtain ⟨calls,tableCalls,maskCalls⟩ := logged proof opened tail batch read parsed parsedMask
  rw [← initial] at parsed
  obtain ⟨_,_,_,_,claim,blocks,roots,term,same⟩ := pre
  have count : r.late.transcript.roots.length = r.late.transcript.header.size.log2-1 := by
    rw [roots,List.length_cons,NativeMerkle.many_length blocks]
    omega
  obtain ⟨_,steps,last,len⟩ := NativeMerkle.agree_cells (passed:=r.late.sel.passed)
    (r:=r.late.transcript) same count claim blocks roots term parsed
  have size : opened.layers.rounds+1 = r.late.transcript.header.size.log2 := by omega
  have root : r.late.transcript.g^(2^opened.layers.rounds : Nat) = -1 := by rw [len,half,cert]
  have auth := NativeMerkle.auth safe (by omega) root nz calls layers
  rw [steps,last] at auth
  have sep := Coset.distinct root (checked_odd r.late.sel.passed) nz
  have traceHeight : (trace r.late.sel.passed r.late.transcript.header.size.log2).height =
      opened.layers.rounds+1 := (Nat.min_eq_left high).trans size.symm
  have maskHeight : (auxiliary r.late.sel r.late.transcript.header.size.log2).height =
      opened.layers.rounds+1 := (Nat.min_eq_left high).trans size.symm
  have traceMatch := NativeMerkle.calls_match (g:=r.late.transcript.g) (s:=r.late.transcript.shift)
    safe (by rw [traceHeight,Nat.pow_succ']; exact sep)
    (by rw [traceHeight]; exact paired_range _ _) tableCalls (by
      unfold BatchBytes.Proof.raw at table
      rw [NativeMerkle.trace_eq (passed:=r.late.sel.passed) proper high power.symm] at table
      rw [traceHeight]
      simpa [Kind.wrap] using table)
  have maskMatch := NativeMerkle.calls_match (g:=r.late.transcript.g) (s:=r.late.transcript.shift)
    safe (by rw [maskHeight,Nat.pow_succ']; exact sep)
    (by rw [maskHeight]; exact paired_range _ _) maskCalls (by
      have auxEq := auxiliary_eq r.late.sel proper high
      rw [power] at auxEq
      rw [auxEq] at blindRoot
      rw [maskHeight]
      simpa [Kind.wrap] using blindRoot)
  have paths := checked (a:=rows hist packet r) (M:=mask hist packet r) (U:=rotated hist packet r)
    (rot:=rotation r.late.sel (4 * NativeProjection.size (active+2049)) r.late.transcript.shift)
    auth (by rw [BatchBytes.depth_eq]; exact traceMatch)
    (by rw [BatchBytes.depth_eq]; exact maskMatch) cert range tested
  dsimp only [Verdict,Result.scale]
  rw [sz]
  exact ⟨NativeProjection.first (pinned ok).1,_,w,c,bind,extra,mix,weight,paths⟩

#print axioms auxiliary_eq
#print axioms stable
#print axioms verify_paths_of_logged
end No.GoldRotatedLate
