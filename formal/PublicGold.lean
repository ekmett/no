import PublicStatement
import GoldBytes

/- The verifier receives the original plan, relation and public
   case. It derives the reduced plan before any oracle calls.
   Only that one public statement indexes the probability bound. -/
namespace No.PublicGold
open Encoding (Bytes)
open GoldProtocol (Mode)
open NativeFri (Suite)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldVerifierInput (Relation)
open GoldFinish (Observer)
open NativeCalls (Program Entry)
open PublicStatement (Statement Satisfied read compile prepare)
open GoldShared (Eventually PlainSource PaddedSource)
open Distance (count)
open SimulationVerify (after accepted View)
noncomputable section
set_option exponentiation.threshold 520

variable {plan claims : ByteArray} {relation : Relation ByteArray}
    {d : Statement} {text : String} {s : Support} {h : Nat} {A B : Type}
    {before : Program B} {probe : List Entry × B → RawPrivacy.Observer A}
    {obs : Observer} {history : List Bytes} {Q N : Nat}
    {early : NativeIdeal.Budget before Q} {later : SimulationVerify.ProbeBudget before probe N}

def accepts (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (mode : Mode) (hash : Suite) (bytes : Bytes) :=
  match prepare hash 256 mode plan relation claims with
  | .error _ => false
  | .ok reader => reader.run bytes

def Invalid (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (mode : Mode) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), accepts plan relation claims mode (hashes ω) b = true ∧
    ¬ Satisfied plan relation claims

theorem unavailable
    (missing : ¬ ∃ d text, read plan relation claims = some d ∧
      d.render = some text)
    (mode : Mode) (hash : Suite) (b : Bytes) : accepts plan relation claims mode hash b = false := by
  unfold accepts
  split
  · rfl
  rename_i ok
  obtain ⟨d,hit,sent,_⟩ := PublicStatement.prepared ok
  exact False.elim (missing ⟨_,_,hit,sent⟩)

variable (hit : read plan relation claims = some d)
    (sent : d.render = some text)

include hit sent in
theorem reader (mode : Mode) (hash : Suite) (b : Bytes) :
    accepts plan relation claims mode hash b =
      GoldWire.read text.toUTF8 none mode hash b := by
  have decoded : TextRecord.decodePlan text = some d.plan := (PublicStatement.render_ok sent).2.2.1
  rw [accepts,PublicStatement.ready hit sent,GoldWire.read,
    GoldVerifierInput.plain_plan (GoldValues.plan_size decoded)]
  exact GoldVerifierInput.reader_eq ..

include hit sent in
theorem rejected {ω : Tape} {mode : Mode} (bad : Invalid plan relation claims mode obs ω) :
    GoldWire.FalseFile text d.plan text.toUTF8 mode obs ω := by
  obtain ⟨b,offered,yes,no⟩ := bad
  refine ⟨b,offered,none,(reader hit sent mode _ _).symm.trans yes,?_⟩
  rintro ⟨_|_,decoded,truth⟩
  · exact no ((PublicStatement.exact hit).mpr truth)
  contradiction

def Sound (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (d : Statement) (text : String) (mode : Mode) (obs : Observer) (s : Support) (h : Nat) :=
  let prog := GoldCorrect.completed d.plan mode 256 text obs
  ∀ calls windows, NativeIdeal.Budget prog calls →
    (∀ ω ∈ pool s h, GoldRawWindows.charge (prog.run (hashes ω)).1 ≤ windows) →
    2^256 * count (pool s h) (Invalid plan relation claims mode obs) ≤
      GoldRawRate.error calls windows * (pool s h).length

include hit sent in
theorem sound (law : GoldWire.Correct history before probe obs early later text.toUTF8 d.plan text s h)
    (mode : Mode) : Sound plan relation claims d text mode obs s h := by
  intro calls windows used spent
  apply Nat.le_trans _ (law.sound mode _ _ used spent)
  apply Nat.mul_le_mul_left
  exact Distance.mono fun _ _ => rejected hit sent

theorem automatic {mode : Mode} (law : Sound plan relation claims d text mode obs s h) :
    let prog := GoldCorrect.completed d.plan mode 256 text obs
    let calls := (NativeManifest.plan prog).queries
    2^256 * count (pool s h) (Invalid plan relation claims mode obs) ≤
      GoldRawRate.error calls (calls*GoldRawRate.maxWindows prog) * (pool s h).length :=
  law _ _ (NativeIdeal.automatic _) (fun ω _ => GoldRawRate.windows _ (NativeIdeal.automatic _) ω)

include hit sent in
theorem source :
    Satisfied plan relation claims ↔
      ∃ input values, PublicStatement.compile plan relation claims (some input) =
        .ok (.files text.toUTF8 (some values)) := by
  rw [PublicStatement.exact hit]
  constructor
  · rintro ⟨xs,checked⟩
    obtain ⟨input,done⟩ := PublicStatement.realize hit sent checked
    exact ⟨input,_,done⟩
  · rintro ⟨input,values,done⟩
    obtain ⟨_,checked,_⟩ := PublicStatement.compiled hit sent done
    exact ⟨_,checked⟩

-- Assignment conversion includes any extra publication arithmetic.
-- The projected record recovers the very inputs parsed from the full
-- record, and the extended physical vector retains its original prefix.
include hit sent in
theorem original {input values}
    (given : PublicStatement.compile plan relation claims (some input) =
      .ok (.files text.toUTF8 (some values))) :
    ∃ base xs ys ws, GoldWriterInput.parse plan input = .ok (base,xs) ∧
      d.project xs = some ys ∧ d.restore ys = some xs ∧
      Record.check d.base xs = true ∧ Record.check d.plan ys = true ∧
      Record.prepare d.base xs = some (ws.take d.base.slots.length) ∧
      Record.prepare d.plan ys = some ws ∧ PublicValues.Matches d.pins ws ∧
      values = GoldValues.encode ys := by
  obtain ⟨base,xs,ys,parsed,out,rfl⟩ := (PublicStatement.compile_iff hit sent).mp given
  obtain ⟨back,pass⟩ := (PublicStatement.project_iff hit).mp out
  obtain ⟨other,same,yes,ws,old,ready,agree⟩ := (PublicStatement.restored hit).mp pass
  have identical := Option.some.inj (same.symm.trans back)
  subst other
  exact ⟨base,xs,ys,ws,parsed,out,back,yes,pass,old,ready,agree,rfl⟩

include hit sent in
theorem assignment {input values}
    (given : PublicStatement.compile plan relation claims (some input) =
      .ok (.files text.toUTF8 (some values))) :
    GoldWire.Assignment text.toUTF8 text d.plan values := by
  obtain ⟨_,_,ys,_,_,_,_,_,checked,_,_,_,rfl⟩ := original hit sent given
  have parsed : TextRecord.decodePlan text = some d.plan := (PublicStatement.render_ok sent).2.2.1
  exact ⟨ys,GoldValues.accepted (GoldValues.plan_size parsed) (Utf8.roundtrip text) parsed checked,checked⟩

def Delivered (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (text : String) (values : ByteArray) (mode : Mode) (hash : Suite) (tape : Bytes) :=
  ∃ b, GoldProducer.issue hash mode text.toUTF8 values tape = some b ∧
    accepts plan relation claims mode hash b = true

include hit sent in
theorem delivered {mode : Mode} {hash : Suite} {tape : Bytes} {values : ByteArray} :
    Delivered plan relation claims text values mode hash tape ↔
      GoldWire.Issued text.toUTF8 values none mode hash tape := by
  simp only [Delivered,GoldWire.Issued,reader hit sent]

structure Fixed (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (d : Statement) (text : String) (history : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) (obs : Observer)
    (early : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N)
    (s : Support) (h : Nat) : Prop where
  derived : read plan relation claims = some d
  rendered : d.render = some text
  common : GoldShared.Correct obs history before probe early later d.plan text s h

namespace Fixed
variable (ok : Fixed plan relation claims d text history before probe obs early later s h)

include ok in
theorem marks :
    ∃ q base shown, PublicStatement.decode plan relation claims = some (q,base,shown) ∧
      PublicStatement.Declared q base shown :=
  PublicStatement.marks ok.derived

include ok in
theorem wire :
    GoldWire.Correct history before probe obs early later text.toUTF8 d.plan text s h := by
  have parsed : TextRecord.decodePlan text = some d.plan :=
    (PublicStatement.render_ok ok.rendered).2.2.1
  exact GoldWire.transfer history before probe obs early later
    (GoldWire.canonical parsed).1 parsed ok.common

include ok in
theorem receivers (mode : Mode) : Sound plan relation claims d text mode obs s h :=
  sound ok.derived ok.rendered ok.wire mode

include ok in
theorem plain (src : PlainSource d.plan text) :
    let r := GoldTrial.cap d.plan + 1
    let trials := GoldPlainRate.worlds r (pool s h)
    0 < trials.length ∧
    ∀ input values, PublicStatement.compile plan relation claims (some input) = .ok (.files text.toUTF8 (some values)) →
      count trials (fun z => ¬Delivered plan relation claims text values .plain
        (hashes z.2) z.1.flatten) ≤
      r * GoldSelection.misses^NativeProjection.limit * trials.length /
        (2^256)^NativeProjection.limit +
          (GoldPlainRate.pairs r + GoldPlainRate.memberLoss r) * trials.length / 2^256 := by
  have active := ok.wire.plain src
  refine ⟨active.1,?_⟩
  intro input values done
  have good := assignment ok.derived ok.rendered done
  simp only [delivered ok.derived ok.rendered]
  exact active.2 none none trivial src.val.parsed values (by rw [src.property]; exact good)

def Seen (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (src : SingleRelease.Source d.plan) (probe : List Entry × B → RawPrivacy.Observer A) (v : View B A) :=
  ∃ hash, NativeJoint.Xof hash ∧ v.2.2 = (after src probe v.1 v.2.1).run hash ∧
    accepted v = (v.2.1.map (accepts plan relation claims .padded hash)).getD false

include ok in
theorem padded (src : PaddedSource d.plan text) :
    ∃ space : SingleRelease.Space d.plan, space.support = s ∧ space.blocks = h ∧
      let f := SimulationVerify.profile src.val before probe early later
      let worlds := pool s h
      let trials := GoldPaddedRate.population d.plan worlds
      let sim := SimulationDemand.ideal f.N before (after src.val probe) src.val space
      let err := GoldWriterRelease.cost history f 256
      let refuse := GoldPaddedRate.price worlds.length (2^20+68)
      Satisfied plan relation claims →
        0 < sim.length ∧
        (∀ v ∈ sim, Seen (d:=d) plan relation claims src.val probe v) ∧
        2^512 * worlds.length * count sim (fun v => accepted v = false) ≤
          (2^256 * refuse + err * worlds.length) * sim.length ∧
        ∀ input values, PublicStatement.compile plan relation claims (some input) =
            .ok (.files text.toUTF8 (some values)) →
          let out := GoldWire.observations src.val before probe text.toUTF8 values none space
          0 < out.length ∧ out.length = trials.length ∧
          2^256 * worlds.length * count trials
            (fun z => ¬ Delivered plan relation claims text values .padded (hashes z.1) z.2) ≤
            refuse * trials.length ∧
          LateMask.Close 1 err out sim ∧
          ∀ v ∈ out, Seen (d:=d) plan relation claims src.val probe v ∧
            accepted v = SimulationVerify.emitted v := by
  obtain ⟨space,keys,blocks,all⟩ := ok.wire.padded src
  refine ⟨space,keys,blocks,?_⟩
  intro f worlds trials sim err refuse sat
  have certain := all none none trivial src.val.parsed ((PublicStatement.exact ok.derived).mp sat)
  have seen {v} (trace : GoldWire.Replayed src.val probe text.toUTF8 none v) :
      Seen (d:=d) plan relation claims src.val probe v := by
    obtain ⟨hash,xof,run,yes⟩ := trace
    refine ⟨hash,xof,run,?_⟩
    rw [funext (reader ok.derived ok.rendered .padded hash)]
    exact yes
  refine ⟨certain.1,fun _ mem => seen (certain.2.1 _ mem),certain.2.2.1,?_⟩
  intro input values done out
  obtain ⟨live,len,rate,near,trace⟩ := certain.2.2.2 values (by
    rw [src.property.1]; exact assignment ok.derived ok.rendered done)
  refine ⟨live,len,?_,near,fun v mem => ⟨seen (trace v mem).1,(trace v mem).2⟩⟩
  simp only [delivered ok.derived ok.rendered]
  exact rate
end Fixed


def Refuses (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray) :=
  ∀ mode hash b, accepts plan relation claims mode hash b = false

-- These cases precede all random choices and depend only on the
-- original public files. No proof branch can choose its own pins.
def Result (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (history : List Bytes) (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)
    (obs : Observer) (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) : Prop :=
  match read plan relation claims with
  | none => Refuses plan relation claims
  | some d =>
    (Satisfied plan relation claims ↔ ∃ ys, Record.check d.plan ys = true) ∧
    if d.plan.gates = [] then
      PublicStatement.compile plan relation claims none = .ok .direct ∧
      Satisfied plan relation claims ∧ Refuses plan relation claims
    else
      match d.render with
      | none => Refuses plan relation claims
      | some text =>
        PublicStatement.compile plan relation claims none = .ok (.files text.toUTF8 none) ∧
        (Satisfied plan relation claims ↔ ∃ input values, PublicStatement.compile plan relation claims (some input) =
          .ok (.files text.toUTF8 (some values))) ∧
        Eventually (Fixed plan relation claims d text history before probe obs early later)

theorem bounded (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (history : List Bytes) (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)
    (obs : Observer) (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    Result plan relation claims history before probe obs early later := by
  unfold Result
  cases hit : read plan relation claims with
  | none =>
    apply unavailable
    rintro ⟨_,_,yes,_⟩
    rw [hit] at yes
    contradiction
  | some d =>
    refine ⟨PublicStatement.exact hit,?_⟩
    by_cases empty : d.plan.gates = []
    · rw [if_pos empty]
      have done := PublicStatement.direct_result.mpr ⟨rfl,d,hit,empty⟩
      refine ⟨done,PublicStatement.direct done,?_⟩
      apply unavailable
      rintro ⟨_,_,yes,sent⟩
      cases Option.some.inj (yes.symm.trans hit)
      exact (PublicStatement.render_ok sent).1 empty
    · rw [if_neg empty]
      cases sent : d.render with
      | none =>
        apply unavailable
        rintro ⟨_,_,yes,compiled⟩
        cases Option.some.inj (yes.symm.trans hit)
        rw [sent] at compiled
        contradiction
      | some text =>
        refine ⟨PublicStatement.exported hit sent,source hit sent,?_⟩
        have parsed : TextRecord.decodePlan text = some d.plan := (PublicStatement.render_ok sent).2.2.1
        obtain ⟨a,n,ready⟩ := GoldShared.bounded obs history before probe early later parsed
        refine ⟨a,n,?_⟩
        intro s h sub room
        exact ⟨hit,sent,ready sub room⟩

/-- Fix all three public files before sampling. The case may disclose
    selected values from a checked assignment. Its bytes are fixed
    before the first oracle call and before drawing proof randomness.
    When no equation remains the exact check needs no random stream. -/
theorem correct (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (history : List Bytes) (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)
    (obs : Observer) :
    let limits := SimulationVerify.budgets before probe (RawManifest.plan before probe)
    Result plan relation claims history before probe obs limits.1 limits.2 :=
  let limits := SimulationVerify.budgets before probe (RawManifest.plan before probe)
  bounded plan relation claims history before probe obs limits.1 limits.2

#print axioms reader
#print axioms sound
#print axioms automatic
#print axioms source
#print axioms original
#print axioms Fixed.marks
#print axioms Fixed.wire
#print axioms Fixed.receivers
#print axioms Fixed.plain
#print axioms Fixed.padded
#print axioms bounded
#print axioms correct
end
end No.PublicGold
