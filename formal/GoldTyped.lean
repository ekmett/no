import GoldPolicy
import GoldCandidateRegistry
import GoldOutsideRegistry
import GoldEarlyReader
import GoldLateReader

/- A typed observer of the two Gold protocols. The program supplies
   byte inputs, commitments, field data and public geometry. It does
   not supply any oracle-valued column or a guessed current answer. -/
namespace No.GoldTyped
open GoldJournal GoldRegistry GoldScript GoldPolicy GoldLink
open GoldProtocol (Mode)
open NativeRaw (Support)
open NativeWorld (Tape hashes pool xof)
open LinkedRetry (Stage)
open Encoding (Bytes)

inductive Request (m : Mode) (P : Record.Plan) where
  | observeOnly (keys : Support)
  | candidate (d : GoldCandidateRegistry.Descriptor m P)
  | outside (d : GoldOutsideRegistry.Descriptor m P)
  | late (d : GoldLateRegistry.Descriptor (params m P))
  | early (d : GoldEarlyRegistry.Descriptor (params m P))

variable {m : Mode} {P : Record.Plan}

def inputs : Request m P → Support
  | .observeOnly keys => keys
  | .candidate d => GoldCandidateRegistry.inputs d
  | .outside d => GoldOutsideRegistry.inputs d
  | .late d => GoldLateRegistry.inputs d
  | .early d => GoldEarlyRegistry.inputs d

def roots : Request m P → List MerklePrefix.Pin
  | .observeOnly _ => []
  | .candidate d => GoldCandidateRegistry.roots d
  | .outside d => GoldOutsideRegistry.roots d
  | .late d => GoldLateRegistry.roots d
  | .early d => GoldEarlyRegistry.roots d

noncomputable def added : Request m P → Tree → Reply → Cache (params m P)
  | .observeOnly _ => fun _ _ => []
  | .candidate d => GoldCandidateRegistry.added d
  | .outside d => GoldOutsideRegistry.added d
  | .late d => GoldLateRegistry.added d
  | .early d => GoldEarlyRegistry.added d

noncomputable def registry (m : Mode) (P : Record.Plan) : Registry (params m P) (Request m P) where
  inputs := inputs
  roots := roots
  added := added
  stable id tree r later decl := by
    cases id with
    | observeOnly => rfl
    | candidate d => exact GoldCandidateRegistry.stable d tree r later decl
    | outside d => exact GoldOutsideRegistry.stable d tree r later decl
    | late d => exact GoldLateRegistry.stable d tree r later decl
    | early d => exact GoldEarlyRegistry.stable d tree r later decl

def Valid (fuel : Nat) : Request m P → Prop
  | .observeOnly _ | .candidate _ => True
  | .outside d => GoldOutsideRegistry.Valid fuel d
  | .late d => GoldLateRegistry.Geometry fuel d
  | .early d => GoldEarlyRegistry.Geometry d

def budget : Request m P → List Stage → List Stage
  | .observeOnly _ => id
  | .candidate _ => (.candidate :: ·)
  | .outside _ => (.outside :: ·)
  | .late d => GoldLateRegistry.budget d
  | .early d => GoldEarlyRegistry.budget d

noncomputable def left : Request m P → List Stage → List Stage → Reply → List Stage
  | .observeOnly _ => fun z _ _ => z
  | .candidate _ => fun _ rest _ => rest
  | .outside d => GoldOutsideRegistry.left d
  | .late d => GoldLateRegistry.left d
  | .early d => GoldEarlyRegistry.left d

noncomputable def rules (m : Mode) (P : Record.Plan) : Rules (registry m P) where
  valid := Valid
  budget := budget
  left := left
  reader := by
    intro i tree fuel cache z rest valid new spent
    have fresh (key : GoldAgenda.Key) (hit : (key.engine,key.message) ∈ inputs i) :
        GoldReaders.FreshKey cache key := by
      intro d mem same
      apply new d mem
      rw [same]
      exact hit
    cases i with
    | observeOnly keys => exact .observeOnly keys
    | candidate d =>
      exact GoldCandidateRegistry.reader d tree (fresh _ List.mem_cons_self) spent
    | outside d =>
      exact GoldOutsideRegistry.reader d tree valid
        (fresh _ (GoldFirstDecode.member 0 (by decide))) spent
    | late d =>
      exact GoldLateRegistry.reader d tree valid (fresh _ List.mem_cons_self) spent
    | early d =>
      apply GoldEarlyRegistry.reader d tree valid _ spent
      cases d with
      | weight msg b =>
        intro a mem i _
        exact fresh (GoldWeightDecode.key msg i) List.mem_cons_self a mem
      | fold | paths => exact fresh _ List.mem_cons_self

variable {hash : NativeFri.Suite} {fuel : Nat} {source : String}
    {proof : Bytes} {v : View}

def late (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan) (source : String) (v : View) :
    (m : Mode) → List (GoldLateRegistry.Descriptor (params m P))
  | .plain =>
    GoldLateRegistry.plain _ hash fuel v.run.pin v.frame.late v.run.late
  | .padded =>
    GoldLateRegistry.padded _ hash fuel v.frame.nonce P (GoldReplay.raw hash source)
      (GoldReplay.compiled hash P) v.run.pin v.frame.late (GoldReplay.rotated v)

theorem late_covered (proper : NativeMerkle.Proper hash) (tree : Tree)
    (first : GoldSample.First GoldCubic.E) (call : GoldReplay.Routed hash fuel m P source v)
    (a : GoldAgenda.Draw (params m P))
    (hit : a ∈ (GoldReplay.late proper fuel source P tree v first m call).draws.drop 1) :
    ∃ d ∈ late hash fuel P source v m, a ∈ GoldLateRegistry.resolve hash tree d := by
  cases m with
  | plain => exact GoldLateRegistry.plain_cover (GoldProtocol.plain call).1 a hit
  | padded => exact GoldLateRegistry.padded_cover (GoldReplay.padded call) a hit

-- The outside request and both proof layers are common to the
-- single-file and multi-prime readers. Only the former samples a
-- candidate in the semantic journal.
def requestsFor (fit : Fit m P) (call : GoldReplay.Routed hash fuel m P source v) :
    List (Request m P) :=
  (Request.outside (GoldOutsideRegistry.pointAt fit call) ::
      (late hash fuel P source v m).map Request.late) ++
    (GoldEarlyRegistry.requests (params m P) hash v.keys v.packet v.run.late.context
      m.r v.spec).map Request.early

theorem servesFor (fit : Fit m P) (call : GoldReplay.Routed hash fuel m P source v)
    (opened : GoldMix.readChecked hash.b3 m.r v.spec v.run.late.context v.keys
      v.run.opening = some v.packet)
    (proper : NativeMerkle.Proper hash) (tree : Tree) :
    ∀ a ∈ (GoldReplay.layers proper tree fit call []).draws,
      ∃ id ∈ requestsFor fit call, a ∈ added id tree (observe (fun _ : Unit => hash) (inputs id) ()) := by
  intro a hit
  simp only [GoldReplay.layers,List.nil_append,List.mem_append] at hit
  simp only [requestsFor,List.mem_append,List.mem_cons]
  rcases hit with main | last
  · have split {A : Type 1} {xs : List A} {x : A} (h : x ∈ xs) :
        x ∈ xs.take 1 ∨ x ∈ xs.drop 1 :=
      List.mem_append.mp (by rw [List.take_append_drop]; exact h)
    rcases split main with point | afterPoint
    · rw [GoldOutsideRegistry.replayAt proper tree fit call] at point
      exact ⟨_,.inl (.inl rfl),point⟩
    obtain ⟨d,mem,issued⟩ := late_covered proper tree _ call a afterPoint
    exact ⟨.late d,.inl (.inr (List.mem_map_of_mem mem)),issued⟩
  obtain ⟨d,mem,issued⟩ := GoldEarlyRegistry.covered opened a last
  exact ⟨.early d,.inr (List.mem_map_of_mem mem),issued⟩

def requests (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.Decoded hash fuel m source proof v) : List (Request m P) :=
  let fit := (properties parsed read).2.2.2.1
  (GoldCandidateRegistry.requests fit v).map Request.candidate ++
    requestsFor fit (GoldReplay.routed parsed read)

theorem serves (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.Decoded hash fuel m source proof v)
    (proper : NativeMerkle.Proper hash) (tree : Tree) :
    ∀ a ∈ (GoldReplay.assemble proper tree parsed read).draws,
      ∃ id ∈ requests parsed read, a ∈ added id tree (observe (fun _ : Unit => hash) (inputs id) ()) := by
  intro a hit
  simp only [GoldReplay.assemble,GoldReplay.layers,List.append_assoc,List.mem_append] at hit
  simp only [requests,List.mem_append]
  rcases hit with first | rest
  · obtain ⟨d,mem,issued⟩ := GoldCandidateRegistry.covered _ v hash tree a first
    exact ⟨.candidate d,.inl (List.mem_map_of_mem mem),issued⟩
  obtain ⟨id,mem,issued⟩ := servesFor (properties parsed read).2.2.2.1
    (GoldReplay.routed parsed read) read.2.2.2.2 proper tree a
    (by simpa only [GoldReplay.layers,List.nil_append,List.mem_append] using rest)
  exact ⟨id,.inr mem,issued⟩

noncomputable def parser (m : Mode) (P : Record.Plan) : GoldRelease.Parser (Request m P) m P where
  reg := registry m P
  requests := requests
  serves := serves

abbrev Plan (m : Mode) (P : Record.Plan) := Command (Request m P)

-- Program outputs can be evaluated using only the exposed byte
-- streams. In particular, they do not depend on a semantic history.
noncomputable def offers (ω : Tape) : Plan m P → List Bytes
  | .send proofs => proofs
  | .declare _ next => offers ω next
  | .issue d _ next => offers ω (next (observe hashes (inputs d) ω))

noncomputable def program (cmd : Plan m P) (z : List Stage) :=
  GoldRelease.code (parser m P) (script (rules m P) cmd z)

theorem files_eq (ω : Tape) (cmd : Plan m P) (z : List Stage) :
    files (program cmd z) ω = offers ω cmd := by
  suffices ∀ x : State (params m P),
      (execute ω (compile (registry m P) (script (rules m P) cmd z) x) x).2 = offers ω cmd from
    this (start _)
  induction cmd generalizing z with
  | send => intro x; rfl
  | declare _ _ ih => intro x; exact ih _ _
  | issue d rest next ih =>
    intro x
    exact ih (observe hashes (inputs d) ω) _ _

-- Schedule all groups, including discarded attempts. Check only the
-- byte traffic and first-order registrations for each submitted file.
def Registered (parsed : TextRecord.decodePlan source = some P)
    (cmd : Plan m P) (fuel : Nat) (z : List Stage) (ω : Tape) :=
  let route := script (rules m P) cmd z
  ∀ b ∈ offers ω cmd, ∀ v, ∀ read : GoldLink.Decoded (hashes ω) fuel m source b v,
    GoldRelease.traffic (NativeJoint.proper xof ω) m v ⊆ events (registry m P) ω route [] ∧
    requests parsed read ⊆ registered (registry m P) ω route

variable {cmd : Plan m P} {support : Support} {horizon D R : Nat} {z : List Stage}

theorem prepared (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules m P) fuel support ω cmd [] [] D R z)
    (sent : ∀ ω ∈ pool support horizon, Registered parsed cmd fuel z ω)
    (ω : Tape) (hit : ω ∈ pool support horizon) :
    GoldReaders.Scheduled fuel support ω (program cmd z) (start _) D R z ∧
    GoldRelease.Issued (parser m P) (script (rules m P) cmd z) parsed fuel ω := by
  obtain ⟨scheduled,ordered⟩ := GoldPolicy.schedule (rules m P) (x:=start _) fit room rfl hit
    (by simp [Owns,start]) (by simp) (ready ω hit)
  refine ⟨scheduled,ordered,?_⟩
  intro b submitted
  change b ∈ files (program cmd z) ω at submitted
  rw [files_eq] at submitted
  exact sent ω hit b submitted

theorem submit (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules m P) fuel support ω cmd [] [] D R z)
    (sent : ∀ ω ∈ pool support horizon, Registered parsed cmd fuel z ω)
    (ω : Tape) (hit : ω ∈ pool support horizon) :
    GoldFiles.submit xof fuel m P source (offers · cmd) ω (state (program cmd z) ω) := by
  have issued := prepared parsed fit room ready sent
  rw [show (offers · cmd) = files (program cmd z) from
    funext fun a => (files_eq a cmd z).symm]
  exact GoldRelease.submit (parser m P) (script (rules m P) cmd z) parsed fit room
    (fun a h => (issued a h).1) ω hit (issued ω hit).2

theorem sound (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules m P) fuel support ω cmd [] [] D R z)
    (sent : ∀ ω ∈ pool support horizon, Registered parsed cmd fuel z ω) :
    GoldFiles.Bound hashes fuel m P source (offers · cmd) (state (program cmd z))
      (pool support horizon) D R z := by
  have issued := prepared parsed fit room ready sent
  rw [show (offers · cmd) = files (program cmd z) from
    funext fun a => (files_eq a cmd z).symm]
  exact GoldRelease.sound (parser m P) (script (rules m P) cmd z) parsed fit room
    (fun a h => (issued a h).1) (fun a h => (issued a h).2)


-- The descriptor list comes from an ordinary verifier replay.
-- Refusal contributes no obligations to the terminal audit.
def manifest (parsed : TextRecord.decodePlan source = some P)
    (hash : NativeFri.Suite) (fuel : Nat) (m : Mode) (b : Bytes) : List (Request m P) :=
  match result : GoldReplay.replay hash fuel m source b with
  | none => []
  | some _ => requests parsed (GoldReplay.replay_iff.mp result)

theorem manifest_eq (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.Decoded hash fuel m source proof v) :
    manifest parsed hash fuel m proof = requests parsed read := by
  rw [manifest]
  split
  · rename_i absent
    rw [GoldReplay.replay_iff.mpr read] at absent
    contradiction
  · rename_i computed
    obtain rfl := Option.some.inj (computed.symm.trans (GoldReplay.replay_iff.mpr read))
    rfl

theorem registered_iff (parsed : TextRecord.decodePlan source = some P)
    (cmd : Plan m P) (fuel : Nat) (z : List Stage) (ω : Tape) :
    let route := script (rules m P) cmd z
    Registered parsed cmd fuel z ω ↔
      ∀ b ∈ offers ω cmd,
        (GoldReplay.required (NativeJoint.proper xof ω) fuel m P source b []).roots ⊆
          events (registry m P) ω route [] ∧
        manifest parsed (hashes ω) fuel m b ⊆ registered (registry m P) ω route := by
  intro route
  constructor
  · intro released b mem
    cases hit : GoldReplay.replay (hashes ω) fuel m source b with
    | none =>
      rw [manifest,GoldReplay.required,dif_pos parsed]
      split <;> split <;> simp_all
    | some v =>
      have read := GoldReplay.replay_iff.mp hit
      rw [manifest_eq parsed read,GoldRelease.calls _ _ parsed read]
      exact released b mem v read
  · intro check b mem v read
    have hit := check b mem
    rw [manifest_eq parsed read,GoldRelease.calls _ _ parsed read] at hit
    exact hit

#print axioms manifest_eq
#print axioms registered_iff

#print axioms late_covered
#print axioms serves
#print axioms files_eq
#print axioms prepared
#print axioms submit
#print axioms sound
end No.GoldTyped
