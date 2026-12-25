import NativeRetry
import NativeAddress

/- Derive the candidate request from the digest log before the first
   counter at that pin. Neither the final file nor its verdict is an
   input to this interpretation of a candidate address. -/
namespace No.NativePrior
open Classical Record Encoding NativeFri NativeProjection NativeRetry
open PriorFixation (Pin Counter)
open ResidualSweep (Mode)
variable {p : Plan} {m : Mode} {pin : Pin} {before raw : PriorFixation.History}

-- A plan digest can itself depend on the tape. Obtain it from an opening
-- in the prefix, then use the existing recovery function at that digest.
noncomputable def recovered (p : Plan) (pin : Pin) (before : PriorFixation.History) :=
  if hit : ∃ b : WireOpening.Bounded p, (PriorFixation.Query.digest b.bytes,pin) ∈ before
  then PriorFixation.recover p ⟨hit.choose.planHash,hit.choose.hashSize⟩ pin before
  else none

theorem identify (fixed : PriorFixation.Fixed raw) (start : PriorFixation.First raw pin before)
    {r : WireOpening.Bounded p} (opened : (PriorFixation.Query.digest r.bytes,pin) ∈ raw)
    (prior : PriorFixation.recover p ⟨r.planHash,r.hashSize⟩ pin before = some r) :
    recovered p pin before = some r := by
  obtain ⟨read,unique,_⟩ := fixed pin before start p ⟨r.planHash,r.hashSize⟩ r ⟨rfl,opened⟩
  have hit : ∃ b : WireOpening.Bounded p, (PriorFixation.Query.digest b.bytes,pin) ∈ before :=
    ⟨r,read⟩
  have same : hit.choose.bytes = r.bytes := by
    apply unique
    obtain ⟨later,i,a,eq⟩ := start.1
    rw [eq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hit.choose_spec)
  unfold WireOpening.Bounded.bytes message at same
  have key := (List.append_inj (List.append_inj_right same rfl)
    (hit.choose.hashSize.trans r.hashSize.symm)).1
  rw [recovered,dif_pos hit,show (⟨hit.choose.planHash,hit.choose.hashSize⟩ : Pin) =
    ⟨r.planHash,r.hashSize⟩ from Subtype.ext key]
  exact prior

-- An unresolved pin still consumes one address. On a fixed log no such
-- pin can later be used with a valid disclosed opening.
noncomputable def request (m : Mode) (p : Plan) (pin : Pin) (before : PriorFixation.History) :
    Retry.Query (plan m p) (rows m p) (FreshDraw.Word × FreshDraw.Word) .candidate :=
  match recovered p pin before with
  | some r => .candidate r.inputs r.words
  | none => .candidate [] []

def address (pin : Pin) (i : Counter) :=
  (NativeAddress.Address.candidate pin i).key

def Candidates (raw : PriorFixation.History) (cache : History m p) :=
  ∀ pin before, PriorFixation.First raw pin before →
    ∀ i a, (PriorFixation.Query.candidate pin i,a) ∈ raw →
      Retry.Entry.issued (address pin i) (request m p pin before) (pair a.val) ∈ cache

variable {Ω : Type} {tapes : List Ω} {hashes : Ω → Suite}
  {logs : Ω → PriorFixation.History} {I C : Nat} {ω : Ω}
  {cache : History m p} {r : WireOpening.Bounded p} {s : Selection}

def calls (valid : ∀ ω, NativeMerkle.Proper (hashes ω))
    (shake : ∀ ω msg, ((hashes ω).shake msg 32).length = 32) :=
  PriorFixation.oracles (fun msg ω => NativeMerkle.digest (valid ω) msg)
    (fun msg ω => ⟨(hashes ω).shake msg 32,shake ω msg⟩)

variable {valid : ∀ ω, NativeMerkle.Proper (hashes ω)}
  {shake : ∀ ω msg, ((hashes ω).shake msg 32).length = 32}

-- Raw calls contain just pins, counters and replies. Every counter in
-- the actual scan resolves to the same pre-query assignment.
theorem scan (game : PriorFixation.Run (calls valid shake) logs tapes [] I C)
    (mem : ω ∈ tapes) (fixed : PriorFixation.Fixed (logs ω))
    (typed : Candidates (logs ω) cache)
    (sel : First (hashes ω) pin.val s)
    (committed : (hashes ω).b3 r.bytes 32 = pin.val)
    (read : ∃ a, (PriorFixation.Query.digest r.bytes,a) ∈ logs ω)
    (asked : ∀ i : Counter, i.val ≤ s.counter →
      ∃ a, (PriorFixation.Query.candidate pin i,a) ∈ logs ω) :
    ∃ before, PriorFixation.First (logs ω) pin before ∧ recovered p pin before = some r ∧
      ∀ i : Counter, i.val ≤ s.counter →
        let bs := (hashes ω).shake (PriorFixation.projection pin i) 32
        let issued := pair bs
        Retry.Entry.issued (address pin i) (.candidate r.inputs r.words) issued ∈ cache ∧
        PrimeCheck.test (Retry.decode issued).1 (Retry.decode issued).2 =
          if i.val = s.counter then some s.w else none := by
  obtain ⟨before,start,old⟩ := NativeProjection.prior (publicHash:=⟨r.planHash,r.hashSize⟩)
    game mem fixed r rfl committed rfl read sel (asked sel.counter (Nat.le_refl _))
  obtain ⟨output,digested⟩ := read
  have eq : output = pin := (game.answers mem digested).symm.trans (Subtype.ext committed)
  subst output
  have recoveredHere := identify fixed start digested old
  refine ⟨before,start,recoveredHere,?_⟩
  intro i le bs issued
  obtain ⟨a,seen⟩ := asked i le
  have answer : a.val = bs := congrArg Subtype.val (game.answers mem seen).symm
  have entry := typed pin before start i a seen
  rw [request,recoveredHere,answer] at entry
  refine ⟨entry,?_⟩
  obtain ⟨j,e,_,test⟩ := NativeAddress.candidates sel i.val le
  have : j = i := Fin.ext e
  subst j
  unfold issued
  rw [← answer,pair_eq a.property,answer]
  exact test

-- These are the four remaining challenge families. They contain no
-- candidate slot, and concern the table for the earlier recovered r.
structure Later (cache : History m p) (t : Transcript s.field) (a : Oracle m r s)
    (f : Sampling.Transcript (PrimeField.Residue s.field)) : Prop where
  point : Retry.Seen cache (.outside a) t.outside
  weights : Retry.Seen cache (.weights a t.outside) (coefficients t a.t (rows m p))
  folds : LoggedFolds cache a t.g t.shift f
  paths : Retry.Seen cache (.paths a t.outside (coefficients t a.t (rows m p)) f) (starts t)

-- For a disclosed opening the integer log needs the raw digest read
-- and counter addresses. Neither their answers nor any interpretation
-- of the candidate bytes in terms of this file is supplied here.
def Reads (source : String) (p : Plan) (file : Attempt) (hash : Suite)
    (raw : PriorFixation.History) :=
  ∀ (r : WireOpening.Bounded p) (s : Selection) (len : file.pin.length = 32),
    parseInput file.opening = some (.full r.inputs) →
    r.planHash = digest hash source → r.nonce = file.nonce →
    hash.b3 r.bytes 32 = file.pin → select hash file.pin = some s →
    (∃ a, (PriorFixation.Query.digest r.bytes,a) ∈ raw) ∧
    ∀ i : Counter, i.val ≤ s.counter →
      ∃ a, (PriorFixation.Query.candidate ⟨file.pin,len⟩ i,a) ∈ raw

def Continuation {hash : Suite} (file : Attempt) (proper : NativeMerkle.Proper hash)
    (raw : PriorFixation.History) (log : MerklePrefix.History) (cache : History m p) :=
  ∀ (len : file.pin.length = 32) before (r : WireOpening.Bounded p),
    PriorFixation.First raw ⟨file.pin,len⟩ before →
    recovered p ⟨file.pin,len⟩ before = some r →
    ∀ (s : Selection) (t : Transcript s.field)
      (read : readChecked hash file.fuel s.passed file.pin file.statement file.proof = some t)
      (link : Linked m r s t),
      select hash file.pin = some s →
      NativeMerkle.Logged (passed:=s.passed) proper log t file.pin file.proof ∧
      Later cache t (oracle read link (NativeMerkle.rows s.passed log t file.pin))
        (NativeMerkle.transcript s.passed log t)

variable {source : String} {file : Attempt} {log : MerklePrefix.History}

theorem recorded (game : PriorFixation.Run (calls valid shake) logs tapes [] I C)
    (mem : ω ∈ tapes) (fixed : PriorFixation.Fixed (logs ω))
    (typed : Candidates (logs ω) cache)
    (reads : Reads source p file (hashes ω) (logs ω))
    (next : Continuation file (valid ω) (logs ω) log cache) :
    Recorded source file (valid ω) log cache := by
  intro r s t len sel read link opening planHash nonce committed selected
  obtain ⟨digestRead,counters⟩ := reads r s len opening planHash nonce committed selected
  obtain ⟨before,start,prior,entries⟩ :=
    scan (pin:=⟨file.pin,len⟩) (r:=r) game mem fixed typed sel committed digestRead counters
  obtain ⟨auth,late⟩ := next len before r start prior s t read link selected
  exact ⟨auth,fun i le => ⟨address _ i,(entries i le).1⟩,
    late.point,late.weights,late.folds,late.paths⟩

-- Compact openings reconstruct and check all integer gates. A malformed
-- compact payload and an invalid reconstructed record both count as bad.
def Rejected (p : Plan) : PreparedProjection.Input → Prop
  | .full inputs => check p inputs = false
  | .compact data => ¬∃ inputs, Boundary.reconstruct p data = some inputs ∧ check p inputs = true

def FalseFile (p : Plan) (source : String) (m : Mode) (hash : Suite) (files : List Attempt) :=
  ∃ file ∈ files, NativeProjection.verify hash file.fuel source file.opening file.nonce
      file.pin m file.statement file.proof = true ∧
    ∃ input, parseInput file.opening = some input ∧ Rejected p input

theorem full_iff {hash files} (parsed : TextRecord.decodePlan source = some p) :
    FalseFile p source m hash files ↔ FalseAccept p source m hash files := by
  constructor
  · rintro ⟨file,mem,ok,input,opened,bad⟩
    cases input with
    | full inputs => exact ⟨file,mem,ok,inputs,opened,bad⟩
    | compact data =>
      obtain ⟨p',input,r,_,_,decoded,read,_,_,valid,_⟩ := NativeProjection.accepted ok
      obtain rfl := Option.some.inj (decoded.symm.trans parsed)
      obtain rfl := Option.some.inj (read.symm.trans opened)
      exact False.elim (bad ⟨r.inputs,valid⟩)
  · rintro ⟨file,mem,ok,inputs,read,bad⟩
    exact ⟨file,mem,ok,.full inputs,read,bad⟩

variable {files : Ω → List Attempt} {merkle : Ω → MerklePrefix.History}
  {limits : Retry.Limits} {history : Ω → History m p}

/-- Both opening formats and both layouts. The candidate interpretation
    is the same function of the earlier prefix on every tape. The three
    histories share the tapes and actual digest and SHAKE interfaces. -/
theorem sound {D R : Nat} (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (game : PriorFixation.Run (calls valid shake) logs tapes [] I C)
    (trees : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (valid ω) msg)
      merkle tapes [] D R)
    (search : Retry.Search limits tapes history)
    (typed : ∀ ω ∈ tapes, Candidates (logs ω) (history ω))
    (reads : ∀ ω ∈ tapes, ∀ file ∈ files ω, Reads source p file (hashes ω) (logs ω))
    (later : ∀ ω ∈ tapes, MerklePrefix.Safe (merkle ω) → ∀ file ∈ files ω,
      Continuation file (valid ω) (logs ω) (merkle ω) (history ω)) :
    let n := rows m p
    let b := SingleRun.standard (plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      FalseFile p source m (hashes ω) (files ω)) ≤
      (2^256 * limits.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (I*C + I*(I-1)/2))) * tapes.length := by
  intro n b
  let kept := fun ω => if PriorFixation.Fixed (logs ω) then files ω else []
  have eligible : ∀ ω ∈ tapes, MerklePrefix.Safe (merkle ω) → ∀ file ∈ kept ω,
      Recorded source file (valid ω) (merkle ω) (history ω) := by
    intro ω mem safe file selected
    unfold kept at selected
    split at selected
    · rename_i fixed
      exact recorded game mem fixed (typed ω mem) (reads ω mem file selected)
        (later ω mem safe file selected)
    · contradiction
  have linked := NativeRetry.sound room parsed valid search trees eligible
  have cover : Distance.count tapes (fun ω => FalseFile p source m (hashes ω) (files ω)) ≤
      Distance.count tapes (fun ω => FalseAccept p source m (hashes ω) (kept ω)) +
        Distance.count tapes (fun ω => ¬PriorFixation.Fixed (logs ω)) := by
    apply Nat.le_trans _ (Distance.union tapes)
    apply Distance.mono
    intro ω _ bad
    by_cases fixed : PriorFixation.Fixed (logs ω)
    · exact .inl (by rw [show kept ω = files ω from if_pos fixed]; exact (full_iff parsed).mp bad)
    · exact .inr fixed
  apply Nat.le_trans (Nat.mul_le_mul_left _ cover)
  rw [Nat.mul_add,Nat.mul_add b.N,← Nat.add_assoc,Nat.add_mul]
  apply Nat.add_le_add linked
  rw [Nat.mul_comm (2^256) b.N,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (PriorFixation.bound game)

#print axioms identify
#print axioms scan
#print axioms recorded
#print axioms full_iff
#print axioms sound
end No.NativePrior
