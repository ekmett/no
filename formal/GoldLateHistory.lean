import GoldLatePaths

/- Recover the checked paths from a sparse recorded hash history.
   No commitment to a table reconstructed in full is assumed here. -/
namespace No.GoldLate
open Encoding PrimeField MerklePrefix Merkle.Batch CheckedPaths
open NativeMerkle (Proper Calls points trace scalar LogLayers transcript)

noncomputable def rows (hist : History) (packet : Packet) (r : Result) :=
  let t := r.transcript
  points hist (trace r.sel.passed t.header.size.log2).schema .raw packet.trace t.g t.shift

noncomputable def mask (hist : History) (packet : Packet) (r : Result) :=
  let t := r.transcript
  points hist (scalar r.sel.passed t.header.size.log2).schema .raw packet.mask t.g t.shift

variable {hash : NativeFri.Suite} {fuel active h bytes : Nat} {hist : History}
    {sourceDigest compiledDigest pin : Bytes} {packet : Packet} {r : Result}

def Logged (valid : Proper hash) (hist : History) (packet : Packet) (r : Result) :=
  let t := r.transcript
  let p := r.sel.field
  ∀ opened tail blind,
    BatchBytes.proof p.q (encoding p).cast packet.initial t.betas t.ids packet.proof =
      some (opened,tail) →
    let k := opened.layers.rounds
    let signs := paired k t.ids
    BatchBytes.exactRead
      (BatchBytes.readBatch (BatchBytes.readCell p.q (encoding p).cast) (k+1) signs) tail =
        some blind →
    LogLayers r.sel.passed valid hist t.ids opened.layers ∧
    Calls valid hist (trace r.sel.passed t.header.size.log2).schema .raw packet.trace signs opened.table ∧
    Calls valid hist (scalar r.sel.passed t.header.size.log2).schema .raw packet.mask signs blind

-- Both prior tables are fixed when their respective roots are declared.
theorem stable {pre : History} (later : History)
    (one : Event.declare (NativeMerkle.pin packet.trace) ∈ pre)
    (two : Event.declare (NativeMerkle.pin packet.mask) ∈ pre) :
    rows (later ++ pre) packet r = rows pre packet r ∧
    mask (later ++ pre) packet r = mask pre packet r :=
  ⟨NativeMerkle.stable one later _ _ _ _,NativeMerkle.stable two later _ _ _ _⟩

theorem verify_paths_of_logged
    (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r)
    (proper : Proper hash) (safe : Safe hist) (logged : Logged proper hist packet r) :
    let t := r.transcript
    let n := t.header.size/4
    let f := transcript r.sel.passed hist t
    let row := rows hist packet r
    let M := mask hist packet r
    NativeProjection.First hash pin r.sel ∧
    ∃ c ws, quotientWeight hash fuel t = some c ∧
      ws.map Prod.fst = MaskedMix.columns n t.outside row t.claimAt ∧
      ws.map Prod.snd = c :: t.weights ∧ Sampling.bound f = 2*n-1 ∧
      ∀ i ∈ t.ids, Combined.Checked f (Batch.sum M ws) (t.shift*t.g^i) := by
  have initial := (header ok).2.2
  obtain ⟨selected,_,tested,_,_,derived⟩ := sources ok
  obtain ⟨_,parsedHeader,_⟩ := NativeFri.sources derived
  obtain ⟨lo,hi,power⟩ := NativeFri.parse_size parsedHeader
  obtain ⟨_,_,half,cert,nz,_⟩ := NativeFri.derived_domain derived
  have low : 3 ≤ r.transcript.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have high : r.transcript.header.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro too
    have := (Nat.le_log2 (by omega : r.transcript.header.size ≠ 0)).mp
      (show 18 ≤ r.transcript.header.size.log2 by omega)
    omega
  unfold valid at tested
  obtain ⟨c,weight,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨⟨opened,tail⟩,parsed,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨blind,parsedMask,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,layers,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,table,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,blindRoot,tested⟩ := Option.bind_eq_some_iff.mp tested
  simp [guard] at layers table blindRoot tested
  obtain ⟨calls,tableCalls,maskCalls⟩ := logged opened tail blind parsed parsedMask
  rw [← initial] at parsed
  obtain ⟨_,steps,last,len⟩ := NativeMerkle.agree_prefix derived parsed
  have size : opened.layers.rounds+1 = r.transcript.header.size.log2 := by omega
  have root : r.transcript.g^(2^opened.layers.rounds : Nat) = -1 := by rw [len,half,cert]
  have auth := NativeMerkle.auth safe (by omega) root nz calls layers
  rw [steps,last] at auth
  have range : ∀ i ∈ r.transcript.ids, i < 2*(r.transcript.header.size/4) := by
    rw [← half]
    exact picked_lt _ _
  have sep := Coset.distinct root (checked_odd r.sel.passed) nz
  have traceHeight : (trace r.sel.passed r.transcript.header.size.log2).height =
      opened.layers.rounds+1 := (Nat.min_eq_left high).trans size.symm
  have maskHeight : (scalar r.sel.passed r.transcript.header.size.log2).height =
      opened.layers.rounds+1 := (Nat.min_eq_left high).trans size.symm
  have traceMatch := NativeMerkle.calls_match (g:=r.transcript.g) (s:=r.transcript.shift)
    safe (by rw [Format.schema_height,traceHeight,Nat.pow_succ']; exact sep)
    (by rw [Format.schema_height,traceHeight]; exact paired_range _ _) tableCalls (by
      unfold BatchBytes.Proof.raw at table
      rw [NativeMerkle.trace_eq (passed:=r.sel.passed) proper high power.symm] at table
      rw [Format.schema_height,traceHeight]
      simpa [Kind.wrap] using table)
  have maskMatch := NativeMerkle.calls_match (g:=r.transcript.g) (s:=r.transcript.shift)
    safe (by rw [Format.schema_height,maskHeight,Nat.pow_succ']; exact sep)
    (by rw [Format.schema_height,maskHeight]; exact paired_range _ _) maskCalls (by
      rw [size,NativeMerkle.scalar_eq (passed:=r.sel.passed) proper high] at blindRoot
      rw [Format.schema_height,maskHeight,size]
      simpa [Kind.wrap] using blindRoot)
  obtain ⟨rate,weights,paths⟩ := checked (a:=rows hist packet r) (M:=mask hist packet r) auth
    (by rw [BatchBytes.depth_eq]; exact traceMatch)
    (by rw [BatchBytes.depth_eq]; exact maskMatch) cert range tested
  obtain ⟨cols,len⟩ := columns (a:=rows hist packet r) (c:=c) weights
  exact ⟨NativeProjection.first selected,c,_,weight,cols,len,by
    unfold transcript
    omega,paths⟩

#print axioms stable
#print axioms verify_paths_of_logged
end No.GoldLate
