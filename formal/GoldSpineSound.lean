import GoldSpine
import GoldBytes

/- Soundness for the checked source compiler on its actual output.
   Neither the graph used by an honest prover nor completeness of the
   planner is part of the claim. -/
namespace No.GoldSpine
open Encoding (Bytes)
open Applications (target Target)
open NativeWorld (Tape hashes pool)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldFinish (Observer)
open GoldRawRate (error maxWindows)
open GoldRawSound (world)
open Distance (count)

variable {path : String} {input : ByteArray} {source : String} {t : Target source path}

theorem read_eq (bounded : Original input source) (built : target source path = some t)
    (mode : Mode) (hash : Suite) (proof : Bytes) :
    read input mode hash proof path = GoldWire.read t.text.toUTF8 none mode hash proof :=
  (verify_eq bounded built hash 256 mode proof).trans
    (GoldWire.verdict (rel:=none) (q:=none) (GoldWire.canonical t.decoded).1 trivial
      hash mode proof).symm

-- In the core branch Valid checks the empty linear context and gives
-- Core.Has for the erased term. In the mixed branch it checks Index.verify,
-- truth under valid interpretations and the empty final usage state.
def Established (input : ByteArray) (path : String := "") :=
  ∃ src, Original input src ∧ ∃ result : Target src path, target src path = some result ∧
    ∃ words xs, Record.prepare result.program.tape words = some xs ∧
      Record.check result.program.tape words = true ∧
      result.program.Valid (Record.values xs)

theorem established_iff (bounded : Original input source) (built : target source path = some t) :
    Established input path ↔ ∃ words, Record.check t.program.tape words = true := by
  constructor
  · rintro ⟨src,incoming,result,replayed,words,_,_,checked,_⟩
    cases Option.some.inj (incoming.1.2.symm.trans bounded.1.2)
    cases Option.some.inj (replayed.symm.trans built)
    exact ⟨words,checked⟩
  · rintro ⟨words,checked⟩
    obtain ⟨xs,binding,range,_⟩ := Record.check_iff.mp checked
    have ready := Record.prepare_iff.mpr ⟨binding,range⟩
    exact ⟨source,bounded,t,built,words,xs,ready,checked,t.program.sound ready checked⟩

#print axioms read_eq
#print axioms established_iff

-- State the two judgments solely in terms of the parsed LF header.
def Evidence (h : EventText.Header) : Prop :=
  (∃ s, EventText.core h = some s ∧ ∃ e,
    Quantitative.verify s.globals (List.replicate s.globals.length .many) s.target.ty e [] = some [] ∧
      Core.Has s.globals (Core.erase e) s.target.ty) ∨
  (∃ expanded : Bool, ∃ decls goal,
    IndexEvents.profile h (if expanded then h.projections else []) = some (decls,goal) ∧
    let Γ := decls.map Index.normal
    let a := Index.normal goal
    ∃ e, Index.verify Γ a e = true ∧
      (∀ w R ρ δ μ, Index.Valid w R ρ Γ δ μ → Index.holds w R ρ a δ μ) ∧
      Usage.run (e.flow (Index.signature Γ)) [] = some [])

def InhabitedSource (input : ByteArray) (path : String := "") :=
  ∃ src code h, Original input src ∧ Literate.source path src = .ok code ∧
    EventText.header code = some h ∧ Evidence h

theorem evidence {h : EventText.Header} {p : Applications.Program source h} {v : Values}
    (valid : p.Valid v) : Evidence h := by
  cases p with
  | core s parsed c => exact .inl ⟨s,parsed,c.evidence v,valid⟩
  | mixed p => exact .inr ⟨p.expanded,p.declarations,p.target,p.source,p.evidence v,valid⟩

theorem Established.inhabited (ok : Established input path) : InhabitedSource input path := by
  obtain ⟨src,source,t,_,_,_,_,_,valid⟩ := ok
  obtain ⟨code,decoded,_,parsed⟩ := Applications.header_code t.parsed
  exact ⟨src,code,t.header,source,decoded,parsed,evidence valid⟩

variable {text : String} {P : Record.Plan} {mode : Mode} {fuel : Nat}
    {obs : Observer} {ω : Tape}

-- Count all submissions against the same plan. Even the choice among
-- source path and bytes giving that exact plan may vary with ω.
def FalseFile (text : String) (mode : Mode) (fuel : Nat) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), ∃ src path, plan src path = some text ∧
    verify (hashes ω) fuel mode src b path = true ∧ ¬Established src path

theorem rejected (parsed : TextRecord.decodePlan text = some P)
    (bad : FalseFile text mode fuel obs ω) :
    GoldCorrect.Accepts text mode fuel obs ω ∧ ∀ xs, Record.check P xs = false := by
  obtain ⟨b,sent,src,path,reader,pass,no⟩ := bad
  obtain ⟨_,bounded,t,built,rfl⟩ := plan_iff.mp reader
  cases Option.some.inj (parsed.symm.trans t.decoded)
  rw [verify_eq bounded built] at pass
  exact ⟨⟨b,sent,pass⟩,fun xs => Bool.eq_false_iff.mpr fun yes =>
    no ((established_iff bounded built).mpr ⟨xs,yes⟩)⟩

theorem raw_on {s : NativeRaw.Support} {h Q G : Nat}
    (parsed : TextRecord.decodePlan text = some P)
    (sub : (NativeManifest.plan (GoldCorrect.completed P mode fuel text obs)).support ⊆ s)
    (room : 256 ≤ h) (fit : fuel ≤ h)
    (budget : NativeIdeal.Budget (GoldCorrect.completed P mode fuel text obs) Q)
    (spent : ∀ ω ∈ pool s h,
      GoldRawWindows.charge ((GoldCorrect.completed P mode fuel text obs).run (hashes ω)).1 ≤ G) :
    2^256 * count (pool s h) (FalseFile text mode fuel obs) ≤ error Q G * (pool s h).length :=
  GoldRelation.transfer (rejected parsed) fun no =>
    GoldCorrect.raw_on parsed no sub room fit budget spent

theorem every_observer (parsed : TextRecord.decodePlan text = some P) (m : Mode)
    (fuel : Nat) (obs : Observer) :
    let prog := GoldCorrect.completed P m fuel text obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog fuel
    0 < tapes.length ∧
    2^256 * count tapes (FalseFile text m fuel obs) ≤ error q (q*maxWindows prog) * tapes.length :=
  ⟨GoldRawSound.live ..,GoldRelation.transfer (rejected parsed) fun no =>
    (GoldCorrect.every_observer parsed no m fuel obs).2⟩

-- The monitor charges the same calls as the arithmetic reader. If
-- source compilation fails, the reader rejects before asking for bytes.
def monitor (input : ByteArray) (mode : Mode) (obs : Observer) (path : String := "") :=
  match plan input path with
  | none => obs
  | some text =>
    match TextRecord.decodePlan text with
    | none => obs
    | some p => GoldCorrect.completed p mode 256 text obs

def Accepts (input : ByteArray) (mode : Mode) (obs : Observer) (path : String) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), read input mode (hashes ω) b path = true

theorem sound (input : ByteArray) (mode : Mode) (obs : Observer) (path : String := "") :
    let prog := monitor input mode obs path
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog 256
    0 < tapes.length ∧
    2^256 * count tapes (fun ω => Accepts input mode obs path ω ∧ ¬Established input path) ≤
      error q (q*maxWindows prog) * tapes.length := by
  refine ⟨GoldRawSound.live ..,?_⟩
  cases chosen : plan input path with
  | none =>
    rw [Distance.count_zero,Nat.mul_zero]
    · exact Nat.zero_le _
    rintro _ _ ⟨⟨b,_,pass⟩,_⟩
    obtain ⟨_,yes,_⟩ := verify_iff.mp pass
    rw [chosen] at yes
    contradiction
  | some t =>
    obtain ⟨_,_,p,_,rfl⟩ := plan_iff.mp chosen
    rw [show monitor input mode obs path = GoldCorrect.completed p.program.tape mode 256 p.text obs by
      simp only [monitor,chosen,p.decoded]]
    apply Nat.le_trans _ (every_observer p.decoded mode 256 obs).2
    apply Nat.mul_le_mul_left
    apply Distance.mono
    exact fun _ _ ⟨⟨b,sent,ok⟩,bad⟩ => ⟨b,sent,input,path,chosen,ok,bad⟩

theorem inhabitation (input : ByteArray) (mode : Mode) (obs : Observer) {path : String}
    (empty : ¬InhabitedSource input path) :
    let prog := monitor input mode obs path
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog 256
    0 < tapes.length ∧
    2^256 * count tapes (Accepts input mode obs path) ≤
      error q (q*maxWindows prog) * tapes.length := by
  have no : ¬Established input path := fun yes => empty yes.inhabited
  simpa only [no,not_false_eq_true,and_true] using sound input mode obs path

-- Reuse a shared population with an existing producer and observer,
-- preserving its call and window budgets for this exact target.
theorem wire {s : NativeRaw.Support} {h Q G : Nat}
    (parsed : TextRecord.decodePlan text = some P)
    (law : GoldWire.Sound P text text.toUTF8 obs mode s h)
    (budget : NativeIdeal.Budget (GoldCorrect.completed P mode 256 text obs) Q)
    (spent : ∀ ω ∈ pool s h,
      GoldRawWindows.charge ((GoldCorrect.completed P mode 256 text obs).run (hashes ω)).1 ≤ G) :
    2^256 * count (pool s h) (FalseFile text mode 256 obs) ≤ error Q G * (pool s h).length := by
  apply Nat.le_trans _ (law Q G budget spent)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨b,sent,src,path,reader,pass,no⟩
  obtain ⟨_,bounded,t,built,rfl⟩ := plan_iff.mp reader
  cases Option.some.inj (parsed.symm.trans t.decoded)
  refine ⟨b,sent,none,(read_eq bounded built mode (hashes ω) b) ▸ pass,?_⟩
  rintro ⟨_|_,decode,ok⟩
  · exact no ((established_iff bounded built).mpr ok)
  · contradiction

#print axioms evidence
#print axioms Established.inhabited
#print axioms rejected
#print axioms raw_on
#print axioms every_observer
#print axioms sound
#print axioms inhabitation
#print axioms wire
end No.GoldSpine
