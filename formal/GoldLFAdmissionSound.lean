import GoldLFAdmission
import GoldAdmissionSound
import RefinedCorrect
import MixedAdmission
import GoldRelativeSound

/- Admission changes the physical arithmetic statement. The public LF
   claim, target, and typing judgment still come from the original source. -/
namespace No.GoldLFAdmission
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open GoldModules (Claim)
open GoldProtocol (Mode)
open GoldFinish (Observer)
open NativeFri (Suite)
open NativeWorld (Tape hashes)
open Encoding (Bytes)

def Established : Source → Prop
  | .file path input => GoldRelative.Established input path
  | .modules snap => GoldModules.Established snap

def Holds : Source → Claim → Prop
  | .file path input, c => c = .relative ∧ GoldRelative.InhabitedSource input path
  | .modules snap, c => GoldModules.Holds snap c

def statement (s : Source) (mode : Mode) : Option String :=
  (compile s).bind fun pair => (GoldAdmission.select mode pair.2).map (·.text)

def monitor (s : Source) (mode : Mode) (obs : Observer) :=
  GoldSpine.monitorPlan (statement s mode) mode obs

def Accepts (s : Source) (mode : Mode) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), read s mode (hashes ω) b = true

variable {s : Source} {claim : Claim} {text : String} {mode : Mode} {obs : Observer}
    {hash : Suite} {proof : Bytes} {snap : Snapshot} {t : ModuleApplications.Target snap}

theorem source (compiled : compile s = some (claim,text)) :
    (Established s → Holds s claim) ∧
    ∃ p, TextRecord.decodePlan text = some p ∧
      (Established s ↔ ∃ xs, Record.check p xs = true) := by
  cases s with
  | file path input =>
    obtain ⟨_,chosen,eq⟩ := Option.map_eq_some_iff.mp compiled
    cases eq
    obtain ⟨_,bounded,t,built,rfl⟩ := GoldRelative.plan_iff.mp chosen
    exact ⟨fun yes => ⟨rfl,GoldRelative.inhabited yes⟩,
      _,t.decoded,GoldRelative.established_iff bounded built⟩
  | modules snap =>
    obtain ⟨t,built,eq⟩ := Option.map_eq_some_iff.mp compiled
    cases eq
    exact ⟨fun yes => GoldModules.Established.claim yes built,
      _,t.decoded,GoldModules.established_iff built⟩

theorem established_iff (chosen : statement s mode = some text) :
    ∃ p, TextRecord.decodePlan text = some p ∧
      (Established s ↔ ∃ xs, Record.check p xs = true) := by
  obtain ⟨⟨_,_⟩,compiled,sel⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp sel
  obtain ⟨p,parsed,ok⟩ := (source compiled).2
  have same := Option.some.inj (parsed.symm.trans r.parsed)
  subst p
  exact ⟨_,r.decoded,ok.trans r.exact⟩

theorem replay (pass : read s mode hash proof = true) :
    ∃ text, statement s mode = some text ∧ GoldCRTReader.verify hash 256 mode text proof = true := by
  cases built : compile s with
  | none => simp [read,prepare,built] at pass
  | some pair =>
    obtain ⟨c,t⟩ := pair
    rw [read_eq built] at pass
    cases chosen : GoldAdmission.select mode t with
    | none => rw [GoldAdmission.reader_none chosen] at pass; contradiction
    | some r =>
      rw [GoldAdmission.reader_eq chosen] at pass
      exact ⟨r.text,by simp [statement,built,chosen],pass⟩

theorem sound (s : Source) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (monitor s mode obs)
      (fun ω => Accepts s mode obs ω ∧ ¬ Established s) := by
  refine GoldSpine.soundPlan (statement s mode) mode obs (read s mode) replay ?_
  intro _ chosen
  obtain ⟨_,parsed,ok⟩ := established_iff chosen
  exact ⟨_,parsed,ok.mpr⟩

private theorem reports (s : Source) (mode : Mode) (obs : Observer)
    (P : Claim → Prop)
    (claim : ∀ {c txt}, compile s = some (c,txt) → Established s → P c) :
    GoldSpine.ObserverBound (monitor s mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c reader,
        prepare (hashes ω) 256 mode s = .ok (c,reader) ∧
        reader.run b = true ∧ ¬ P c) := by
  have bound := sound s mode obs
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,sent,c,reader,ready,pass,no⟩
  obtain ⟨_,compiled,_⟩ := prepare_iff.mp ready
  exact ⟨⟨b,sent,by rw [read,ready]; exact pass⟩,fun ok => no (claim compiled ok)⟩

theorem claim_sound (s : Source) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (monitor s mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c reader,
        prepare (hashes ω) 256 mode s = .ok (c,reader) ∧
        reader.run b = true ∧ ¬ Holds s c) :=
  reports s mode obs (Holds s) fun compiled => (source compiled).1

-- The observer's arithmetic target for an admitted relative file is
-- precisely its public tape, for either proof mode.
private theorem file_statement {path src : String} {input : ByteArray}
    {u : LFRelativeRoute.Selection path src} (raw : GoldSpine.Original input src)
    (built : LFRelativeRoute.select path src = some u) (mode : Mode)
    (admitted : ∃ r, GoldAdmission.select mode u.text = some r ∧ r.lowered = false) :
    statement (.file path input) mode = some u.text := by
  have plan : GoldRelative.plan input path = some u.text :=
    GoldRelative.plan_iff.mpr ⟨_,raw,_,built,rfl⟩
  obtain ⟨r,chosen,native⟩ := admitted
  simp [statement,compile,plan,chosen,r.native native]

theorem relative_statement {path src : String} {input : ByteArray}
    {u : LFRelative.Target src path} (raw : GoldSpine.Original input src)
    (built : LFRelativeRoute.select path src = some (.relative u)) (mode : Mode) :
    statement (.file path input) mode = some u.text :=
  file_statement raw built mode (GoldRelative.admitted u mode)

theorem relative_reports {path src : String} {input : ByteArray}
    {u : LFRelative.Target src path} (raw : GoldSpine.Original input src)
    (built : LFRelativeRoute.select path src = some (.relative u)) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some u.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c reader,
        prepare (hashes ω) 256 mode (.file path input) = .ok (c,reader) ∧
        reader.run b = true ∧ ¬ (c = .relative ∧ GoldRelative.Claim input (.relative u))) := by
  simpa only [monitor,relative_statement raw built,Holds,GoldRelative.fixed raw built]
    using claim_sound (.file path input) mode obs

theorem ground_statement {path src : String} {input : ByteArray}
    {u : LFRelative.Ground.Target src path} (raw : GoldSpine.Original input src)
    (built : LFRelativeRoute.select path src = some (.ground u)) (mode : Mode) :
    statement (.file path input) mode = some u.text :=
  file_statement raw built mode (GoldRelative.ground_admitted u mode)

theorem ground_reports {path src : String} {input : ByteArray}
    {u : LFRelative.Ground.Target src path} (raw : GoldSpine.Original input src)
    (built : LFRelativeRoute.select path src = some (.ground u)) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some u.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c reader,
        prepare (hashes ω) 256 mode (.file path input) = .ok (c,reader) ∧
        reader.run b = true ∧ ¬ (c = .relative ∧ GoldRelative.Claim input (.ground u))) := by
  simpa only [monitor,ground_statement raw built,Holds,GoldRelative.fixed raw built]
    using claim_sound (.file path input) mode obs

-- The same observer bound applies to the exact linear-use claim
-- for the open plan chosen by this source.
theorem linear_reports {path src : String} {input : ByteArray}
    {u : LFRelative.Ground.Target src path} {spec : LFRelative.Ground.Open.Spec}
    (raw : GoldSpine.Original input src)
    (built : LFRelativeRoute.select path src = some (.ground u))
    (opened : u.spec = some spec) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some u.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c reader,
        prepare (hashes ω) 256 mode (.file path input) = .ok (c,reader) ∧
        reader.run b = true ∧ ¬ (c = .relative ∧ ∃ e, GoldRelative.LinearWitness u spec e)) := by
  rw [← ground_statement raw built mode]
  apply reports (.file path input) mode obs (fun c => c = .relative ∧ ∃ e, GoldRelative.LinearWitness u spec e)
  intro c txt compiled yes
  exact ⟨((source compiled).1 yes).1,(GoldRelative.linear_exact raw built opened).mp yes⟩

#print axioms linear_reports
#print axioms ground_statement
#print axioms ground_reports
#print axioms relative_statement
#print axioms relative_reports

-- Previously accepted proofs and prepared jobs keep their original route.
theorem read_preserved (pass : (match s with
    | .file path input => GoldSpine.read input mode hash proof path
    | .modules snap => GoldModules.read snap mode hash proof) = true) :
    read s mode hash proof = true := by
  have old : ∃ c txt, compile s = some (c,txt) ∧ GoldCRTReader.verify hash 256 mode txt proof = true := by
    cases s with
    | file path input =>
      obtain ⟨txt,plan,ok⟩ := GoldSpine.verify_iff.mp pass
      exact ⟨.relative,txt,by simp [compile,(GoldRelative.previous plan).1],ok⟩
    | modules snap =>
      obtain ⟨txt,plan,ok⟩ := GoldModules.verify_iff.mp pass
      obtain ⟨u,built,rfl⟩ := GoldModules.plan_iff.mp plan
      exact ⟨GoldModules.classify u,_,by simp [compile,built],ok⟩
  obtain ⟨_,txt,compiled,ok⟩ := old
  cases ready : GoldCRTReader.prepare mode txt with
  | none => simp [GoldCRTReader.verify,ready] at ok
  | some pair =>
    obtain ⟨p,c⟩ := pair
    rw [read_eq compiled,GoldAdmission.reader_preserved ready,GoldVerifierInput.reader_eq]
    exact ok

theorem writer_preserved {fuel : Nat} {graph : ByteArray} {job : GoldWriterInput.Job}
    (ready : (match s with
      | .file path input => GoldSpineWriter.prepare hash fuel mode path input graph
      | .modules snap => GoldModulesWriter.prepare hash fuel mode snap graph) = .ok job) :
    writer hash fuel mode s graph = .ok job := by
  cases s with
  | file path input =>
    change GoldSpineWriter.prepare hash fuel mode path input graph = .ok job at ready
    unfold GoldSpineWriter.prepare at ready
    split at ready
    · contradiction
    next hit =>
      rw [writer,project,GoldRelative.previous_project hit]
      exact GoldAdmission.writer_preserved ready
  | modules snap =>
    change GoldModulesWriter.prepare hash fuel mode snap graph = .ok job at ready
    unfold GoldModulesWriter.prepare at ready
    split at ready
    · contradiction
    next hit =>
      rw [writer,project,hit]
      exact GoldAdmission.writer_preserved ready

#print axioms read_preserved
#print axioms writer_preserved

-- Admission of the framed plan alone suffices for both writer modes.
private theorem native_route (h : FlowBound.Admission t) (mode : Mode) :
    ∃ route, GoldAdmission.select mode t.text = some route ∧ route.lowered = false := by
  cases mode with
  | plain => exact GoldAdmission.select_plain t.decoded
  | padded =>
    obtain ⟨ok,size⟩ := h.sizes
    exact GoldAdmission.select_zero t.decoded
      (Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true ⟨size.native,size.early⟩⟩) h.cap

theorem refined_route (label : GoldModules.classify t = .refined) (mode : Mode) :
    ∃ route, GoldAdmission.select mode t.text = some route ∧ route.lowered = false := by
  obtain ⟨r,hit⟩ := (GoldModules.classify_refined t).mp label
  exact native_route (FlowBound.refined_admission t r hit) mode

theorem mixed_route (label : GoldModules.classify t = .mixed) (mode : Mode) :
    ∃ route, GoldAdmission.select mode t.text = some route ∧ route.lowered = false := by
  obtain ⟨m,hit⟩ := (GoldModules.classify_mixed t).mp label
  exact native_route (FlowBound.mixed_admission t m hit) mode

theorem refined_reader (built : ModuleApplications.target snap = some t)
    (label : GoldModules.classify t = .refined) (hash : Suite) (fuel : Nat) (mode : Mode) :
    prepare hash fuel mode (.modules snap) = GoldModules.prepareClaim hash fuel mode snap := by
  obtain ⟨_,sel,orig⟩ := refined_route label mode
  simp [prepare,compile,GoldModules.prepareClaim,built,GoldAdmission.reader_native sel orig]

private theorem native_writer (built : ModuleApplications.target snap = some t)
    (h : FlowBound.Admission t) (graph : ByteArray) (hash : Suite)
    (fuel : Nat) (mode : Mode) :
    writer hash fuel mode (.modules snap) graph = GoldModulesWriter.prepare hash fuel mode snap graph := by
  obtain ⟨_,sel,orig⟩ := native_route h mode
  cases ok : GoldModulesWriter.project snap graph with
  | none => rw [writer,project,GoldModulesWriter.prepare,ok]; rfl
  | some pair =>
    obtain ⟨txt,full⟩ := pair
    obtain ⟨_,_,plan,_⟩ := GoldModulesWriter.project_iff.mp ok
    have eq : txt = t.text := by simpa [ModuleApplications.planText,built,eq_comm] using plan
    subst txt
    rw [writer,project,GoldModulesWriter.prepare,ok]
    exact GoldAdmission.writer_native (GoldWire.canonical t.decoded).1 sel orig hash fuel _

theorem refined_writer (built : ModuleApplications.target snap = some t)
    (label : GoldModules.classify t = .refined) (graph : ByteArray) (hash : Suite)
    (fuel : Nat) (mode : Mode) :
    writer hash fuel mode (.modules snap) graph = GoldModulesWriter.prepare hash fuel mode snap graph := by
  obtain ⟨r,hit⟩ := (GoldModules.classify_refined t).mp label
  exact native_writer built (FlowBound.refined_admission t r hit) graph hash fuel mode

theorem mixed_writer (built : ModuleApplications.target snap = some t)
    (label : GoldModules.classify t = .mixed) (graph : ByteArray) (hash : Suite)
    (fuel : Nat) (mode : Mode) :
    writer hash fuel mode (.modules snap) graph = GoldModulesWriter.prepare hash fuel mode snap graph := by
  obtain ⟨r,hit⟩ := (GoldModules.classify_mixed t).mp label
  exact native_writer built (FlowBound.mixed_admission t r hit) graph hash fuel mode

theorem refined_monitor (built : ModuleApplications.target snap = some t)
    (label : GoldModules.classify t = .refined) (mode : Mode) (obs : Observer) :
    monitor (.modules snap) mode obs = GoldModules.monitor snap mode obs := by
  obtain ⟨r,sel,orig⟩ := refined_route label mode
  simp [monitor,statement,compile,built,sel,r.native orig,GoldModules.monitor,
    GoldModules.plan_iff.mpr ⟨t,built,rfl⟩]

theorem refined_reports {r : ModuleApplications.RefinedProgram snap t.src}
    (built : ModuleApplications.target snap = some t) (front : t.front = .refined r)
    (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (monitor (.modules snap) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c reader,
        prepare (hashes ω) 256 mode (.modules snap) = .ok (c,reader) ∧
        reader.run b = true ∧ ¬ (c = .refined ∧ RefinedCorrect.Realized r)) := by
  have label := (GoldModules.classify_refined t).mpr ⟨r,front⟩
  simpa only [refined_monitor built label,refined_reader built label]
    using RefinedCorrect.reports built front mode obs

#print axioms mixed_route
#print axioms mixed_writer
#print axioms refined_route
#print axioms refined_monitor
#print axioms refined_reports
#print axioms source
#print axioms established_iff
#print axioms replay
#print axioms sound
#print axioms claim_sound
#print axioms refined_reader
#print axioms refined_writer
end No.GoldLFAdmission
