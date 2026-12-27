import GoldOpenLawRelease
import GoldSourceStream

/- The padded LF reader selects a single public statement. Keep the
   original requests and their exact dispatcher, including preparation
   failures, when transferring the link to a sequence of attempts. -/
namespace No.Series.Adaptive.Stream.Dispatch
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open NativeFri (Suite)
open GoldLFAdmission (Source)
open GoldLFSearchPrivacy (Request)
open GoldOpenLaw (writeSource readSource)
open GoldSpineDispatch (Previous choose Claim Comparison PermutationPlan sequenceAssignment)
open GoldAdmissionStream (Prepared)
open LinkedBatch (Link)

inductive Case where
  | previous (d : GoldLFAdaptive.Case) (old : Previous d.source)
  | sequence {source path : String} {input : ByteArray}
      (t : LFSequencePlan.Dispatch.Selected source path) (raw : GoldSpine.decode input = some source)
  | laws {snap : Snapshot} (p : GoldOpenLaw.Plan snap)
  | comparison {snap : Snapshot} (p : Comparison snap)
  | permutation {snap : Snapshot} (p : PermutationPlan snap) (supported : p.Supported .padded)

namespace Case
variable (c : Case) {q : Request}

def source : Case → Source
  | .previous d _ => d.source
  | @sequence _ path input _ _ => .file path input
  | @laws snap _ | @comparison snap _ | @permutation snap .. => .modules snap

def claim : Case → Claim
  | .previous d _ => .existing d.claim
  | .sequence .. => .sequence
  | .laws .. | .comparison .. | .permutation .. => .openLaws

-- The earlier file comparison retains its path and original bytes.
-- The snapshot includes the consulted modules in their original order.
def Public : Case → Type
  | .previous .. => Source × GoldModules.Claim
  | .sequence .. => String × ByteArray
  | .laws .. | .comparison .. | .permutation .. => Snapshot

def publicData : (d : Case) → d.Public
  | .previous d _ => (d.source,d.claim)
  | @sequence _ path input _ _ => (path,input)
  | @laws snap _ => snap
  | @comparison snap _ => snap
  | @permutation snap _ _ => snap

noncomputable def base : Case → Link
  | .previous d _ => GoldLFSearchPrivacy.link d
  | .sequence t _ => GoldSpineDispatch.Sequence.link t
  | .laws p => p.link
  | .comparison p => p.link
  | .permutation p support => p.link support

-- The record is private. Its value only indexes the existing link.
def record : Case → Request → Option ByteArray
  | .previous d _,r => (GoldLFSearchPrivacy.prepare d.source r).map fun x => x.2.toUTF8
  | .sequence t _,r => (sequenceAssignment t r).toOption.map GoldValues.encode
  | .laws p,r => (p.assignment r).map GoldValues.encode
  | .comparison p,r => (p.assignment r).toOption.map GoldValues.encode
  | .permutation p _,r => (p.assignment r).toOption.map GoldValues.encode

def Eligible : Case → Request → Prop
  | .previous d _,r => (GoldLFSearchPrivacy.prepare d.source r).isSome
  | .sequence t _,r => ∃ xs, sequenceAssignment t r = .ok xs
  | .laws p,r => (p.assignment r).isSome
  | .comparison p,r => ∃ xs, p.assignment r = .ok xs
  | .permutation p _,r => ∃ xs, p.assignment r = .ok xs

private theorem previous_job {s : Source} (old : Previous s) (request : Request) :
    writeSource s request = fun h => GoldLFSearchPrivacy.job s h request := by
  funext h
  cases request with
  | none => exact GoldSpineDispatch.search_unchanged h .padded old
  | some g => exact GoldSpineDispatch.graph_unchanged h .padded old g

theorem ready_iff (h : Suite) :
    c.Eligible q ↔ ∃ j, writeSource c.source q h = .ok j := by
  cases c with
  | previous d old =>
    rw [source,previous_job old]
    exact GoldLFSearchPrivacy.ready_iff d h
  | sequence t raw => exact (GoldSpineDispatch.Sequence.ready_iff t raw h .padded q).symm
  | laws p =>
    rw [source,writeSource,(GoldSpineDispatch.picked h .padded p q).2]
    exact (p.ready h .padded q).symm
  | comparison p => exact (p.ready_iff h .padded q).symm
  | permutation p support =>
    exact (and_iff_right support).symm.trans
      (p.ready_iff h .padded q).symm

theorem assignment (ok : c.Eligible q) :
    ∃ v, c.record q = some v ∧ Prepared c.base v (writeSource c.source q) (readSource c.source) := by
  cases c with
  | previous d old =>
    obtain ⟨_,full,hit,done⟩ := GoldAdmissionStream.spine d (request:=q) ok
    refine ⟨full.toUTF8,by rw [record,hit]; rfl,?_⟩
    rw [source,previous_job old]
    have same : readSource d.source =
        fun h => (GoldLFAdmission.prepare h 256 .padded d.source).map Prod.snd := by
      funext h
      rw [readSource,GoldSpineDispatch.reader_unchanged h .padded old]
      cases GoldLFAdmission.prepare h 256 .padded d.source <;> rfl
    rw [same]
    exact done
  | sequence t raw =>
    obtain ⟨ws,hit⟩ := ok
    exact ⟨_,by rw [record,hit]; rfl,GoldSpineDispatch.Sequence.prepared t raw hit⟩
  | laws p =>
    obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,by rw [record,hit]; rfl,p.prepared hit⟩
  | comparison p =>
    obtain ⟨ws,hit⟩ := ok
    exact ⟨_,by rw [record,hit]; rfl,p.prepared hit⟩
  | permutation p support =>
    obtain ⟨ws,hit⟩ := ok
    exact ⟨_,by rw [record,hit]; rfl,p.prepared support hit⟩

private theorem admitted (h : Suite) {text : String}
    (hit : ∃ r, GoldAdmission.select .padded text = some r) :
    GoldAdmission.prepareReader h 256 .padded text =
      GoldVerifierInput.reader h 256 .padded hit.choose.text := by
  conv => lhs; rw [GoldAdmission.prepareReader,hit.choose_spec]

-- This exact claim and reader apply even if every request fails.
theorem report (h : Suite) :
    (choose c.source).prepare h .padded =
      .ok (c.claim,GoldVerifierInput.reader h 256 .padded c.base.text) := by
  cases c with
  | previous d old =>
    have ok : GoldLFAdmission.prepare h 256 .padded d.source =
        .ok (d.claim,GoldVerifierInput.reader h 256 .padded d.route.text) :=
      GoldLFAdmission.prepare_iff.mpr ⟨_,d.built,by rw [GoldAdmission.prepareReader,d.selected]⟩
    rw [source,GoldSpineDispatch.reader_unchanged h .padded old,ok]
    rfl
  | sequence t raw =>
    rw [source,GoldSpineDispatch.Sequence.reader t raw]
    exact congrArg (fun r => Except.ok (Claim.sequence,r))
      (admitted h (GoldSpineDispatch.Sequence.admitted t .padded))
  | laws p =>
    rw [source,(GoldSpineDispatch.picked h .padded p none).1]
    exact congrArg (fun r => Except.ok (Claim.openLaws,r))
      (admitted h ⟨_,(p.native .padded).choose_spec.1⟩)
  | comparison p =>
    rw [source,p.source]
    exact congrArg (fun r => Except.ok (Claim.openLaws,r))
      (admitted h ⟨_,(p.native .padded).choose_spec.1⟩)
  | permutation p support =>
    rw [source,p.source]
    exact congrArg (fun r => Except.ok (Claim.openLaws,r))
      (admitted h (Option.isSome_iff_exists.mp ((p.available .padded).mpr support)))

private theorem previous_case {s : Source} (old : Previous s) {h : Suite} {j}
    (ready : writeSource s q h = .ok j) : ∃ c : Case, c.source = s := by
  rw [previous_job old] at ready
  change GoldLFSearchPrivacy.job s h q = .ok j at ready
  cases result : GoldLFSearchPrivacy.prepare s q with
  | none =>
    obtain ⟨_,bad⟩ := (GoldLFSearchPrivacy.early result).1
    rw [bad h] at ready
    contradiction
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨⟨claim,built⟩,_,writer⟩ := GoldLFSearchPrivacy.projected result
    cases selected : GoldAdmission.select .padded text with
    | none =>
      obtain ⟨_,decoded,_⟩ := (GoldLFAdmission.source built).2
      have bound := (GoldWire.canonical decoded).1
      have actual := (writer h).symm.trans ready
      simp [GoldAdmission.prepareWriter,GoldVerifierInput.decode_iff.mpr bound,
        GoldAdmission.routeBytes,selected] at actual
    | some r =>
      let d : GoldLFAdaptive.Case := ⟨s,claim,text,built,r,selected⟩
      exact ⟨.previous d old,rfl⟩

-- Exhaust the genuine dispatch, including rejection of public callers,
-- conflicting requests and layouts without a padded admission.
private theorem of_job {s : Source} {h : Suite} {j}
    (hit : writeSource s q h = .ok j) : ∃ c : Case, c.source = s := by
  by_cases old : Previous s
  · exact previous_case old hit
  unfold writeSource at hit
  cases s with
  | file path input =>
    cases raw : GoldSpine.decode input with
    | none => exact (old (by simp [Previous,raw])).elim
    | some src =>
      cases choice : LFSequencePlan.Dispatch.select src path with
      | none => exact (old (by simp [Previous,raw,choice])).elim
      | some plan =>
        cases plan with
        | none =>
          rw [(GoldSpineDispatch.sequence_refused h .padded raw choice q).2.2] at hit
          contradiction
        | some t => exact ⟨.sequence t raw,rfl⟩
  | modules snap =>
    cases choice : OpenLawRoute.decide snap with
    | none => exact (old (.inl choice)).elim
    | some decision =>
      cases decision with
      | previous prior =>
        cases prior with
        | ordinary t =>
          have active := OpenLawRoute.dispatch_ordinary_iff.mp
            (OpenLawRoute.decide_previous_iff.mp choice)
          exact (old (GoldSpineDispatch.previous active)).elim
        | laws v =>
          cases active : v.target with
          | none =>
            rw [(GoldSpineDispatch.direct_refused h .padded v active q).2] at hit
            contradiction
          | some t => exact ⟨.laws ⟨v,t,active⟩,rfl⟩
      | comparison v =>
        cases active : v.target with
        | none =>
          rw [GoldSpineDispatch.singleton v active] at hit
          split at hit <;> contradiction
        | some t => exact ⟨.comparison ⟨v,t,active⟩,rfl⟩
      | permutation v =>
        cases active : v.target with
        | none =>
          rw [(GoldSpineDispatch.permutation_refused h .padded v active q).2.2] at hit
          contradiction
        | some t =>
          let p : PermutationPlan snap := ⟨v,t,active⟩
          exact ⟨.permutation p ((p.ready_iff h .padded q).mp ⟨j,hit⟩).1,rfl⟩

-- Exact coverage of the ordinary writer. A rejected route cannot
-- be used to justify a scheduled attempt by another assignment.
theorem jobs_iff (s : Source) (q : Request) (h : Suite) :
    (∃ j, writeSource s q h = .ok j) ↔
      ∃ c : Case, c.source = s ∧ c.Eligible q := by
  constructor
  · rintro ⟨j,ok⟩
    obtain ⟨c,rfl⟩ := of_job ok
    exact ⟨c,rfl,(c.ready_iff h).mpr ⟨_,ok⟩⟩
  · rintro ⟨c,rfl,ok⟩
    exact (c.ready_iff h).mp ok

private def selected : Case → GoldSpineDispatch.Route
  | .previous d _ => GoldSpineDispatch.choose d.source
  | .sequence t _ => .sequence t
  | .laws p => .laws p
  | .comparison p => .comparison p
  | .permutation p _ => .permutation p

private theorem selected_eq (d : Case) :
    GoldSpineDispatch.choose d.source = d.selected := by
  cases d with
  | previous => rfl
  | sequence t raw => exact GoldSpineDispatch.Sequence.sequence_file t raw
  | laws p => exact GoldSpineDispatch.selected p
  | comparison p => exact GoldSpineDispatch.comparison p
  | permutation p _ => exact GoldSpineDispatch.permutation p

-- A public source fixes its case, even if two eligible requests
-- prepare different assignments or use different input methods.
theorem unique (h : Suite) {a b : Case} (same : a.source = b.source) : a = b := by
  have lhs := a.report h
  rw [same,b.report] at lhs
  have claims := (Prod.mk.inj (Except.ok.inj lhs)).1.symm
  clear lhs
  have route := congrArg GoldSpineDispatch.choose same
  rw [a.selected_eq,b.selected_eq] at route
  cases a <;> cases b <;> simp only [source,claim,selected] at same claims route <;>
    first | contradiction | skip
  case previous.previous x _ y _ =>
    have exactCase := x.roundtrip
    rw [same,y.roundtrip] at exactCase
    cases Option.some.inj exactCase
    rfl
  case sequence.sequence =>
    cases route
    cases same
    rfl
  all_goals cases route; rfl

#print axioms unique
#print axioms jobs_iff
#print axioms ready_iff
#print axioms assignment
#print axioms report
end Case
end No.Series.Adaptive.Stream.Dispatch
