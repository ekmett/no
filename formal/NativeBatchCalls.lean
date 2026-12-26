import NativeCalls
import MerkleCalls

/- Use the same byte-call interpreter as native selection and FRI.
   Calls are chronological. Merkle root declarations come only from the
   surrounding history, never from the proof's opening batches. -/
namespace No.NativeBatchCalls
open NativeCalls NativeFri Encoding PrimeField MerklePrefix
open NativeMerkle (Proper)
open NativeExposure (Declared)
open Merkle.Batch (paired)
variable {A : Type} {hash : Suite} {hist : History}

def emitted (msg : Bytes) (d : Pin) : Entry := ⟨⟨.blake,msg,32⟩,d.val⟩
def convert : Event → Option Entry
  | .digest msg d => some (emitted msg d)
  | .declare _ => none

def lift : MerkleCalls.Program A → Program (Option A)
  | .done x => .done (some x)
  | .ask msg next => .ask ⟨.blake,msg,32⟩ fun bs =>
    if len : bs.length = 32 then lift (next ⟨bs,len⟩) else .done none

theorem simulation (valid : Proper hash) (p : MerkleCalls.Program A) :
    (lift p).run hash =
      let trace := p.run (NativeMerkle.digest valid)
      (trace.1.filterMap convert,some trace.2) := by
  induction p with
  | done x => rfl
  | ask msg next ih =>
    rw [lift,Program.run,MerkleCalls.Program.run]
    simp only [Request.answer,NativeJoint.stream,dif_pos (valid msg)]
    rw [ih]
    rfl

def Includes (hist : History) (es : List Entry) :=
  ∀ msg d, emitted msg d ∈ es → Event.digest msg d ∈ hist

structure Checks (hash : Suite) (hist : History) (p : Program Bool) (b : Bool)
    (logged : Prop) : Prop where
  value : p.value hash = b
  reads : b = true → Includes hist (p.run hash).1 → logged

def chain (p : Program Bool) (next : Unit → Program Bool) : Program Bool :=
  p >>= fun passed => if passed then next () else .done false

theorem Checks.andThen {p : Program Bool} {next : Unit → Program Bool} {b c : Bool} {P Q : Prop}
    (left : Checks hash hist p b P) (right : Checks hash hist (next ()) c Q) :
    Checks hash hist (chain p next) (b && c) (P ∧ Q) := by
  constructor
  · rw [chain,Program.value_bind,left.value]
    cases b
    · rfl
    · exact right.value
  · intro passed seen
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp passed
    unfold Includes chain at seen
    rw [Program.run_bind,show (p.run hash).2 = true from left.value.trans l] at seen
    exact ⟨left.reads l (fun _ _ h => seen _ _ (List.mem_append_left _ h)),
      right.reads r (fun _ _ h => seen _ _ (List.mem_append_right _ h))⟩

def batch (f : Format A) (kind : Kind) (ids : List Nat) (p : BatchBytes.Batch A)
    (expected : Bytes) : Program Bool :=
  lift (MerkleCalls.program f kind ids p) >>= fun result => .done (result == some (some expected))

theorem batch_spec (valid : Proper hash) (f : Format A) (kind : Kind) (ids : List Nat)
    (p : BatchBytes.Batch A) (d : Bytes) :
    let oracle := NativeMerkle.digest valid
    Checks hash hist (batch f kind ids p d)
      (decide ((p.root (f.hashes oracle) f.height ids).map (kind.wrap oracle) = some d))
      (d.length = 32 → Declared hist d → NativeMerkle.Calls valid hist f kind d ids p) := by
  intro oracle
  have exactRun := simulation valid (MerkleCalls.program f kind ids p)
  change (lift _).run hash = ((MerkleCalls.collect f oracle kind ids p).1.filterMap convert,
    some (MerkleCalls.collect f oracle kind ids p).2) at exactRun
  constructor
  · rw [batch,Program.value_bind]
    simp only [Program.value,Program.run,exactRun,MerkleCalls.erase]
    apply Bool.eq_iff_iff.mpr
    simp [Format.hashes, Format.schema_height]
  · intro checked included width declared
    apply MerkleCalls.calls (f:=f.schema) valid width declared _ (of_decide_eq_true checked)
    intro e mem
    change e ∈ ((MerkleCalls.program f.schema kind ids p).run oracle).1 at mem
    obtain ⟨msg,rfl⟩ := (MerkleCalls.program f.schema kind ids p).emitted oracle _ mem
    apply included
    rw [batch,Program.run_bind,exactRun]
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)

variable {k a w fuel : Nat} {integer proof : Bytes} {statement : String}
  {passed : PrimeCheck.test k a = some w} {t : Transcript (checked passed)}

def layers (passed : PrimeCheck.test k a = some w) (ids : List Nat) :
    BatchBytes.Layers (Residue (checked passed)) → Program Bool
  | .last _ => .done true
  | .step d _ p tail =>
    chain (batch (NativeMerkle.scalar passed (tail.rounds+2)) .raw
      (paired (tail.rounds+1) ids) p d) fun _ => layers passed ids tail

private theorem layers_spec (valid : Proper hash) (head : Public) (integer : Bytes)
    (ids : List Nat) (ls : BatchBytes.Layers (Residue (checked passed))) (small : ls.rounds+1 ≤ 17) :
    Checks hash hist (layers passed ids ls)
      (ls.authenticate (commitments hash (checked passed) integer head).scalar ids)
      ((∀ pair ∈ NativeMerkle.schedule ls, pair.1.length = 32 ∧ Declared hist pair.1) →
        NativeMerkle.LogLayers passed valid hist ids ls) := by
  induction ls with
  | last => exact ⟨rfl,fun _ _ _ => trivial⟩
  | step d beta p tail ih =>
    change tail.rounds+2 ≤ 17 at small
    have height : (NativeMerkle.scalar passed (tail.rounds+2)).height = tail.rounds+2 :=
      Nat.min_eq_left small
    have root := batch_spec (hist:=hist) valid (NativeMerkle.scalar passed (tail.rounds+2))
      .raw (paired (tail.rounds+1) ids) p d
    have spec := root.andThen (next:=fun _ => layers passed ids tail) (ih (by omega))
    rw [layers,BatchBytes.Layers.authenticate,NativeMerkle.scalar_eq (passed:=passed) valid small]
    rw [height] at spec
    simp only [show Kind.raw.wrap (NativeMerkle.digest valid) = id from rfl,Option.map_id_fun] at spec
    refine ⟨spec.value,?_⟩
    intro result included declared
    obtain ⟨current,later⟩ := spec.reads result included
    obtain ⟨⟨width,issued⟩,rest⟩ := List.forall_mem_cons.mp declared
    exact ⟨current width issued,later rest⟩

def parseBatch (passed : PrimeCheck.test k a = some w)
    (t : Transcript (checked passed)) (proof : Bytes) :=
  BatchBytes.exactRead (BatchBytes.proof (checked passed).q (encoding (checked passed)).cast
    t.header.initial t.betas t.ids) proof

def authenticate (passed : PrimeCheck.test k a = some w) (integer : Bytes)
    (t : Transcript (checked passed)) (proof : Bytes) : Program Bool :=
  match parseBatch passed t proof with
  | none => .done false
  | some pack =>
    chain (layers passed t.ids pack.layers) fun _ =>
      chain (batch (NativeMerkle.trace passed t.header.size.log2)
        (NativeMerkle.kind integer t.header) (paired pack.layers.rounds t.ids) pack.table
        t.header.table) fun _ =>
      .done (CheckedPaths.check t.ids t.g t.shift (pack.layers.openings t.ids)
        (pack.table.index (paired pack.layers.rounds t.ids))
        (t.header.size/4) t.outside pack.claimAt t.weights)

def Roots {p : Modulus} (hist : History) (t : Transcript p) :=
  Declared hist t.header.table ∧ ∀ d ∈ t.roots, Declared hist d

-- Equality includes failed parses, authentication failures, and false
-- fold/composition checks. Only the log conclusion requires acceptance.
theorem authenticate_spec (valid : Proper hash)
    (derived : NativeFri.derive hash fuel passed integer statement proof = .ok t) :
    Checks hash hist (authenticate passed integer t proof) (t.valid hash integer proof)
      (Roots hist t → NativeMerkle.Logged (passed:=passed) valid hist t integer proof) := by
  have verdict : t.valid hash integer proof =
      match parseBatch passed t proof with
      | none => false
      | some pack =>
        let c := commitments hash (checked passed) integer t.header
        pack.layers.authenticate c.scalar t.ids &&
          decide ((pack.raw c t.ids).map c.wrap = some t.header.table) &&
          CheckedPaths.check t.ids t.g t.shift (pack.layers.openings t.ids)
            (pack.table.index (paired pack.layers.rounds t.ids))
            (t.header.size/4) t.outside pack.claimAt t.weights := by
    unfold Transcript.valid BatchBytes.verify parseBatch
    rw [show (commitments hash (checked passed) integer t.header).initial = t.header.initial from rfl]
    cases BatchBytes.exactRead (BatchBytes.proof (checked passed).q (encoding (checked passed)).cast t.header.initial t.betas t.ids) proof <;> rfl
  rw [verdict,authenticate]
  cases parsed : parseBatch passed t proof with
  | none => exact ⟨rfl,by intro h; contradiction⟩
  | some pack =>
    obtain ⟨width,header,_⟩ := sources derived
    obtain ⟨lo,hi,power⟩ := parse_size header
    have low : 3 ≤ t.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
    have high : t.header.size.log2 ≤ 17 := by
      apply Nat.le_of_not_gt
      intro too
      have := (Nat.le_log2 (by omega : t.header.size ≠ 0)).mp (show 18 ≤ t.header.size.log2 by omega)
      omega
    have stamped : NativeMerkle.Decodes passed t proof pack := parsed
    obtain ⟨_,steps,_,len⟩ := NativeMerkle.agree derived stamped
    have size : pack.layers.rounds+1 = t.header.size.log2 := by omega
    let fmt := NativeMerkle.trace passed t.header.size.log2
    have height : fmt.height = pack.layers.rounds+1 := (Nat.min_eq_left high).trans size.symm
    have table := batch_spec (hist:=hist) valid fmt (NativeMerkle.kind integer t.header)
      (paired pack.layers.rounds t.ids) pack.table t.header.table
    rw [height] at table
    let check := CheckedPaths.check t.ids t.g t.shift (pack.layers.openings t.ids)
      (pack.table.index (paired pack.layers.rounds t.ids))
      (t.header.size/4) t.outside pack.claimAt t.weights
    have terminal := table.andThen (next:=fun _ => .done check)
      (Q:=True) (c:=check) ⟨rfl,fun _ _ => trivial⟩
    have spec := (layers_spec (passed:=passed) valid t.header integer t.ids pack.layers
      (hist:=hist) (by omega)).andThen (next:=fun _ => _) terminal
    dsimp only
    rw [BatchBytes.Proof.raw,NativeMerkle.trace_eq valid high power.symm,
      NativeMerkle.wrap_eq valid width header, Bool.and_assoc]
    refine ⟨spec.value,?_⟩
    intro yes included roots decoded hit
    obtain rfl := Option.some.inj (stamped.symm.trans hit)
    obtain ⟨scalar,wrap,_⟩ := spec.reads yes included
    refine ⟨scalar ?_,wrap (parse_widths header).1 roots.1⟩
    rw [steps]
    intro pair mem
    have belongs : pair.1 ∈ t.roots := (List.of_mem_zip mem).1
    have lengths := (NativeAddress.framed derived).final.2.2.1
    have bs : pair.1.length = 32 := by
      have hit : (pair.1, NativeAddress.cell pair.2) ∈
          t.roots.zip (t.betas.map NativeAddress.cell) := by
        rw [← List.map_id (l:=t.roots),List.zip_map]
        exact List.mem_map.mpr ⟨pair,mem,rfl⟩
      exact (lengths _ hit).1
    exact ⟨bs,roots.2 _ belongs⟩

#print axioms simulation
#print axioms batch_spec
#print axioms authenticate_spec
end No.NativeBatchCalls
