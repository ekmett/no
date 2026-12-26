import GoldRelative
import GoldSpineProducer
import GoldAdmissionSound
import LFRelativeTapeSound
import LFGroundLinkSound
import LFRelativeRouteSound
import LFRelativeLimits

/- Recover the claim for the public route. A source-only opening
   supplies an inhabitant. A projected record also retains the exact
   graph supplied to the writer and its application evidence. -/
namespace No.GoldRelative
set_option autoImplicit false
open GoldSpine (Original)
open LFRelativeRoute (Selection select legacy_iff)

variable {input : ByteArray} {path src text full dag : String} {t : Selection path src}
    {xs : List Nat}

-- The kind of judgment is determined by the source compiler. It is
-- fixed before sampling and cannot be weakened by a proof submission.
def RelativeClaim (path src code : String) (s : LFRelative.Source) :=
  Literate.source path src = .ok code ∧ LFRelative.Parsed code s ∧
    LFRelative.ValidSource s ∧ ∃ term flow,
      LFRelative.Derives s.signature term s.goal flow ∧ Usage.run flow [] = some []

def Claim (input : ByteArray) : Selection path src → Prop
  | .legacy _ => GoldSpine.InhabitedSource input path
  | .relative u => RelativeClaim path src u.code u.s
  | .ground u => RelativeClaim path src u.code u.s

def InhabitedSource (input : ByteArray) (path : String) :=
  ∃ src, Original input src ∧ ∃ t : Selection path src,
    select path src = some t ∧ Claim input t

-- Retain the exact evidence read back from the satisfying assignment.
def Evidence : Selection path src → List Nat → Prop
  | .legacy u, xs => ∃ cells, Record.prepare u.program.tape xs = some cells ∧
      u.program.Valid (Record.values cells)
  | .relative u, xs => ∃ term, u.read xs = some term ∧ LFRelative.Solution u term
  | .ground u, xs => ∃ term, u.read xs = some term ∧ LFRelative.Ground.Solution u term

def Established (input : ByteArray) (path : String) :=
  ∃ src, Original input src ∧ ∃ t : Selection path src,
    select path src = some t ∧ ∃ xs, Record.check t.tape xs = true ∧ Evidence t xs

theorem inhabited (ok : Established input path) : InhabitedSource input path := by
  obtain ⟨_,raw,t,built,xs,checked,proof⟩ := ok
  refine ⟨_,raw,_,built,?_⟩
  cases t with
  | legacy u =>
    obtain ⟨cells,ready,valid⟩ := proof
    exact GoldSpine.Established.inhabited
      ⟨_,raw,u,legacy_iff.mp built,xs,cells,ready,checked,valid⟩
  | relative u | ground u =>
    obtain ⟨term,_,solution⟩ := proof
    obtain ⟨flow,typed,run⟩ := solution.checked
    exact ⟨u.loaded,LFRelative.parse_iff.mp u.parsed,u.validSource,term,flow,
      LFRelative.derive typed,run⟩

theorem fixed (raw : Original input src) (built : select path src = some t) :
    InhabitedSource input path ↔ Claim input t := by
  constructor
  · rintro ⟨_,other,_,selected,claim⟩
    cases Option.some.inj (other.1.2.symm.trans raw.1.2)
    cases Option.some.inj (selected.symm.trans built)
    exact claim
  · exact fun claim => ⟨_,raw,_,built,claim⟩

theorem established_iff (raw : Original input src) (built : select path src = some t) :
    Established input path ↔ ∃ xs, Record.check t.tape xs = true := by
  constructor
  · rintro ⟨_,other,_,selected,xs,checked,_⟩
    cases Option.some.inj (other.1.2.symm.trans raw.1.2)
    cases Option.some.inj (selected.symm.trans built)
    exact ⟨xs,checked⟩
  · rintro ⟨xs,pass⟩
    refine ⟨_,raw,_,built,xs,pass,?_⟩
    cases t with
    | legacy u =>
      obtain ⟨cells,bind,fit,_⟩ := Record.check_iff.mp pass
      have ready := Record.prepare_iff.mpr ⟨bind,fit⟩
      exact ⟨cells,ready,u.program.sound ready pass⟩
    | relative u | ground u => exact u.extract pass

-- Keep the occurrence accounting and the LF derivation on the same
-- term. A type-correct open tree may omit or duplicate a linear local.
def LinearWitness (u : LFRelative.Ground.Target src path) (spec : LFRelative.Ground.Open.Spec)
    (e : Explicit.Raw) :=
  ∃ body uses flow,
    LFRelative.Ground.Open.Paid u.rs spec.cut u.g (LFRelative.Ground.height u.ss) body uses ∧
    uses.Perm (List.range spec.locals.length) ∧ LFRelative.Ground.Open.close spec body = e ∧
    LFRelative.Derives u.s.signature e u.s.goal flow ∧ Usage.run flow [] = some []

theorem linear_record {u : LFRelative.Ground.Target src path} {spec : LFRelative.Ground.Open.Spec}
    {e : Explicit.Raw} (opened : u.spec = some spec) :
    (∃ ws, Record.check u.tape ws = true ∧ u.read ws = some e) ↔ LinearWitness u spec e := by
  constructor
  · intro accepted
    obtain ⟨body,uses,paid,each,rfl⟩ := (u.open_iff opened).mp (u.represented.mp accepted)
    obtain ⟨flow,typed,usage⟩ := u.replay opened paid
    exact ⟨body,uses,flow,paid,each,rfl,LFRelative.derive typed,usage.mpr each⟩
  · rintro ⟨body,uses,_,paid,each,same,_⟩
    exact u.represented.mpr ((u.open_iff opened).mpr ⟨body,uses,paid,each,same⟩)

theorem linear_exact {u : LFRelative.Ground.Target src path} {spec : LFRelative.Ground.Open.Spec}
    (raw : Original input src) (built : select path src = some (.ground u))
    (opened : u.spec = some spec) :
    Established input path ↔ ∃ e, LinearWitness u spec e := by
  rw [established_iff raw built]
  constructor
  · rintro ⟨ws,checked⟩
    obtain ⟨e,read,_⟩ := u.extract checked
    exact ⟨e,(linear_record opened).mp ⟨ws,checked,read⟩⟩
  · rintro ⟨_,witness⟩
    obtain ⟨ws,checked,_⟩ := (linear_record opened).mpr witness
    exact ⟨ws,checked⟩

-- When the admitted height covers the shortening bound,
-- impossibility on this plan excludes paid trees of arbitrary height.
theorem linear_full {u : LFRelative.Ground.Target src path} {spec : LFRelative.Ground.Open.Spec}
    (raw : Original input src) (built : select path src = some (.ground u))
    (opened : u.spec = some spec)
    (enough : LFRelative.Ground.Open.bound u.rs spec.locals.length ≤ LFRelative.Ground.height u.ss) :
    Established input path ↔
      ∃ d body uses, LFRelative.Ground.Open.Paid u.rs spec.cut u.g d body uses ∧
        uses.Perm (List.range spec.locals.length) :=
  (established_iff raw built).trans (u.full_iff opened enough)

-- A closed plan already establishes inhabitation by reachability.
-- An open plan needs an assignment satisfying the usage constraints.
theorem ground_established {u : LFRelative.Ground.Target src path}
    (raw : Original input src) (built : select path src = some (.ground u)) (closed : u.closed) :
    Established input path ∧ Claim input (.ground u) := by
  have yes := (established_iff raw built).mpr (u.inhabited closed)
  exact ⟨yes,(fixed raw built).mp (inhabited yes)⟩

theorem previous_claim (ok : GoldSpine.plan input path = some text) :
    (Established input path ↔ GoldSpine.Established input path) ∧
    (InhabitedSource input path ↔ GoldSpine.InhabitedSource input path) := by
  obtain ⟨_,raw,t,chosen,_⟩ := GoldSpine.plan_iff.mp ok
  have built := legacy_iff.mpr chosen
  exact ⟨(established_iff raw built).trans (GoldSpine.established_iff raw chosen).symm,
    fixed raw built⟩

#print axioms inhabited
#print axioms fixed
#print axioms established_iff
#print axioms linear_record
#print axioms linear_exact
#print axioms linear_full
#print axioms ground_established
#print axioms previous_claim

def Projection (dag full : String) : Selection path src → List Nat → Prop
  | .legacy u, xs => GoldSpine.Projection dag full u xs
  | .relative u, xs =>
    u.record dag = some full ∧ full = GoldValues.render xs ∧ Record.check u.tape xs = true ∧
    u.link u.text full (some dag) = true ∧ LFRelative.verify u.code dag = true ∧
    ∃ g, LFRelative.read u.s dag = some g ∧ u.read xs = some g.term ∧ LFRelative.Solution u g.term
  | .ground u, xs =>
    u.record dag = some full ∧ full = GoldValues.render xs ∧ Record.check u.tape xs = true ∧
    u.link u.text full (some dag) = true ∧ LFRelative.verify u.code dag = true ∧
    ∃ g, LFRelative.read u.s dag = some g ∧ u.read xs = some g.term ∧ LFRelative.Ground.Solution u g.term

theorem projected (built : select path src = some t) (ok : t.record dag = some full) :
    ∃ xs, Projection dag full t xs := by
  cases t with
  | legacy u =>
    have chosen := legacy_iff.mp built
    have values : Applications.valuesText dag src path = some full := by
      rw [Applications.valuesText,chosen]
      exact ok
    obtain ⟨_,xs,cert⟩ := GoldSpine.projected values
    cases Option.some.inj (cert.built.symm.trans chosen)
    exact ⟨xs,cert⟩
  | relative u | ground u =>
    obtain ⟨g,xs,read,spelling,checked,caller,solution,verified⟩ := u.exact_record ok
    exact ⟨xs,ok,spelling,checked,u.graph_record ok,verified,g,read,caller,solution⟩

theorem Projection.checked (p : Projection dag full t xs) :
    GoldWriterInput.parse t.text.toUTF8 full.toUTF8 = .ok (t.text,xs) ∧
    Record.check t.tape xs = true := by
  cases t with
  | legacy u =>
    change GoldSpine.Projection dag full u xs at p
    exact ⟨p.parsed,p.checked⟩
  | relative u | ground u =>
    obtain ⟨_,rfl,checked,_⟩ := p
    have fit := (GoldWire.canonical u.decoded).1
    exact ⟨GoldValues.accepted fit.1 fit.2 u.decoded checked,checked⟩

#print axioms projected
#print axioms Projection.checked

-- Admission and frame recovery use the original source, including
-- any literate prose. Neither proof mode requires a change of plan.
theorem public_words (u : LFRelative.Target src path) :
    LFRelative.SourceFrame.recover u.tape.slots = some (src,path.endsWith ".lno") := by
  rw [u.slots]
  exact LFRelative.SourceFrame.roundtrip _ _ _

theorem native_route {text : String} {tape : Record.Plan}
    (decoded : TextRecord.decodePlan text = some tape)
    (bounds : Compare.supported tape = true ∧ ProtectedSetup.Limits tape ∧ GoldTrial.cap tape = 0)
    (mode : GoldProtocol.Mode) :
    ∃ r, GoldAdmission.select mode text = some r ∧ r.lowered = false := by
  cases mode with
  | plain => exact GoldAdmission.select_plain decoded
  | padded =>
    obtain ⟨ok,limits,cap⟩ := bounds
    exact GoldAdmission.select_zero decoded
      (Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true ⟨limits.native,limits.early⟩⟩) cap

theorem relative_bounds (u : LFRelative.Target src path) :
    Compare.supported u.tape = true ∧ ProtectedSetup.Limits u.tape ∧ GoldTrial.cap u.tape = 0 :=
  LFRelative.Select.admission u.built u.slots u.gates u.width
    (by rw [← u.rendered]; exact u.decoded)

theorem admitted (u : LFRelative.Target src path) (mode : GoldProtocol.Mode) :
    ∃ r, GoldAdmission.select mode u.text = some r ∧ r.lowered = false :=
  native_route u.decoded (relative_bounds u) mode

theorem ground_admitted (u : LFRelative.Ground.Target src path) (mode : GoldProtocol.Mode) :
    ∃ r, GoldAdmission.select mode u.text = some r ∧ r.lowered = false :=
  native_route u.decoded u.admission mode

#print axioms relative_bounds
#print axioms native_route
#print axioms ground_admitted
#print axioms public_words
#print axioms admitted
end No.GoldRelative
