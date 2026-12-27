import LFRelativeJoint
import LFRelativeChainSound
import ModuleFrameRound
import CharSplit

/- Composition from the combined integer assignment to the ordered
   prefix judgments. Each usage obligation applies to the term in
   the corresponding original graph binding. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Usage (Flow)

theorem frame_injective {dag code dag' code'} (same : frame dag code = frame dag' code') :
    dag = dag' ∧ code = code' := by
  have eq := congrArg String.data same
  exact ModuleFrame.fields_injective (List.append_cancel_left eq)

variable {s : Schedule} {dag code rows record : String}
    {r : Reading s dag} {t : Target s dag code} {words : List Nat}

theorem Reading.certificate (view : Reading s dag) (src : parse code = some s)
    (ok : paid view.flows) : Certificate code dag s view.roots view.flows :=
  ⟨parse_iff.mp src,view.inspected,authenticated view.inspected,(derive_ok view.typed).2,by
    simpa [paid,List.all_eq_true] using ok⟩

theorem validate_sound (src : parse code = some s) (ok : validate s rows dag = true) :
    ∃ rs us, Certificate code dag s rs us ∧ Events.render rs us = some rows := by
  unfold validate at ok
  split at ok <;> try contradiction
  rename_i r _
  exact ⟨_,_,r.certificate src (Bool.and_eq_true_iff.mp ok).1,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2⟩

theorem Target.paid (ok : Record.check t.block.tape words = true) :
    paid t.block.reading.flows := by
  rw [t.block.layout,t.block.joined] at ok
  exact joint_ok (EventProof.accepted ok).2

theorem observed {t : Target s dag code} (hit : target s dag code = some t) :
    reading s dag = some t.block.reading := by
  unfold target at hit
  obtain ⟨_,found,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at more
  split at more <;> cases more
  exact found

#print axioms frame_injective
#print axioms validate_sound
#print axioms Target.paid
end No.LFRelative.Sequence

namespace No.EventRoute
set_option autoImplicit false
open LFRelative.Sequence (target Schedule)
variable {s : Schedule} {dag code rows text record : String} {p : Record.Plan}

theorem planned (parsed : LFRelative.Sequence.parse code = some s) :
    planText dag code = some text ↔ ∃ t, target s dag code = some t ∧ t.text = text := by
  simp [planText,stage,parsed,Option.map_eq_some_iff]

theorem emitted (ok : planText dag code = some text) :
    ∃ p, TextRecord.decodePlan text = some p := by
  cases parsed : LFRelative.Sequence.parse code with
  | none =>
    rw [planText,stage_single parsed,EventProof.stage_plan] at ok
    obtain ⟨_,_,_,_,_,decoded⟩ := EventProof.emitted ok
    exact ⟨_,decoded⟩
  | some s =>
    obtain ⟨t,_,rfl⟩ := (planned parsed).mp ok
    exact ⟨_,t.decoded⟩

theorem link_iff (hit : planText dag code = some text) (decoded : TextRecord.decodePlan text = some p) :
    linkText dag code text record = true ↔
      ∃ xs, Boundary.record p record = some xs ∧ Record.check p xs = true := by
  cases parsed : LFRelative.Sequence.parse code with
  | none =>
    rw [planText,stage_single parsed,EventProof.stage_plan] at hit
    simp [EventProof.planText,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,got,ok,rfl⟩ := hit
    cases Option.some.inj (ok.symm.trans decoded)
    simp [linkText,parsed,EventProof.linkText,guard,got,ok,Option.bind_eq_some_iff]
  | some s =>
    obtain ⟨t,found,rfl⟩ := (planned parsed).mp hit
    cases Option.some.inj (t.decoded.symm.trans decoded)
    simp [linkText,parsed,guard,found,Option.bind_eq_some_iff]

def Holds (dag code : String) :=
  match LFRelative.Sequence.parse code with
  | some s => ∃ rs us, LFRelative.Sequence.Certificate code dag s rs us
  | none => ∃ h g j, EventText.header code = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ EventText.manifest h g = some j.payload ∧ j.valid

theorem sound (ok : linkText dag code text record = true) : Holds dag code := by
  unfold Holds
  cases parsed : LFRelative.Sequence.parse code with
  | none =>
    rw [linkText,parsed] at ok
    obtain ⟨h,g,j,src,graph,read,manifest,_,_,valid⟩ := EventProof.linked_manifest ok
    exact ⟨h,g,j,src,graph,read,manifest,valid⟩
  | some s =>
    simp [linkText,parsed,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨t,_,_,_,_,pass⟩ := ok
    exact ⟨_,_,t.block.reading.certificate parsed (LFRelative.Sequence.Target.paid pass)⟩

theorem produced (ok : valuesText rows dag code = some record) :
    validate rows dag code = true ∧ ∃ text p xs, planText dag code = some text ∧
      linkText dag code text record = true ∧ TextRecord.decodePlan text = some p ∧
      Record.check p xs = true ∧ record = Compare.words xs ++ "\n" := by
  cases parsed : LFRelative.Sequence.parse code with
  | none =>
    rw [valuesText,stage_single parsed,EventProof.stage_values] at ok
    obtain ⟨t,seen,linked⟩ := EventProof.produced ok
    obtain ⟨h,st,_,_,src,atGraph,_,read,_⟩ := EventProof.values_evidence ok
    have pass : IndexEvents.validate rows dag code = true := by
      simp [IndexEvents.validate_witness,src,atGraph,read]
    simp [EventProof.valuesText,EventProof.fromRows,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,p,obl,dec,_,_,xs,_,valid,_,rfl⟩ := ok
    have same : Compare.render p = t := by simpa [EventProof.planText,obl,dec,guard] using seen
    refine ⟨by simpa [validate,parsed],t,p,xs,?_,?_,same ▸ dec,valid,rfl⟩
    · rwa [planText,stage_single parsed,EventProof.stage_plan]
    · simpa only [linkText,parsed] using linked
  | some s =>
    simp [valuesText,stage,parsed,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,⟨t,found,rfl,rfl⟩,actual⟩ := ok
    simp [LFRelative.Sequence.Target.values,guard,Option.bind_eq_some_iff] at actual
    obtain ⟨trace,paid,back,rfl⟩ := actual
    have generated := (planned (dag:=dag) (text:=t.text) parsed).mpr ⟨_,found,rfl⟩
    refine ⟨?_,t.text,_,_,generated,(link_iff generated t.decoded).mpr ⟨_,back,paid⟩,
      t.decoded,paid,rfl⟩
    simp [validate,parsed,LFRelative.Sequence.validate,LFRelative.Sequence.observed found,
      trace,LFRelative.Sequence.Target.paid paid]

-- The original single-binding event layout also has a last variable
-- followed by public words. The type tags may extend that public tail.
private theorem lines (cs : List Char) :
    ∃ line rest, cs = CharSplit.join '\n' (line::rest) ∧ ∀ s ∈ line::rest, '\n' ∉ s.data := by
  induction cs with
  | nil => exact ⟨"",[],rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨s,lines,rfl,clean⟩ := ih
    by_cases eq : c = '\n'
    · subst c
      exact ⟨"",s::lines,rfl,List.forall_mem_cons.mpr ⟨by simp,clean⟩⟩
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp clean
    refine ⟨String.mk (c::s.data),lines,?_,List.forall_mem_cons.mpr ⟨?_,more⟩⟩
    · cases lines <;> rfl
    · simp [Ne.symm eq,first]

private theorem header {h g} (ok : EventText.readGraph h dag = some g) :
    "NO-LF-1\n".data <+: dag.data := by
  obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rows,got,_⟩ := Option.bind_eq_some_iff.mp read
  have good := TextRecord.framed_iff.mp got
  have split := good.2.2
  obtain ⟨s,rest,eq,clean⟩ := lines dag.data
  rw [TextRecord.lines,if_pos good.2.1,
    show dag = String.mk (CharSplit.join '\n' (s::rest)) from congrArg String.mk eq,
    CharSplit.split_join _ (by simp) clean] at split
  cases rest with
  | nil => contradiction
  | cons x xs =>
    rw [List.dropLast_cons₂] at split
    cases (List.cons.inj split).1
    exact ⟨_,by rw [eq,CharSplit.join]; rfl⟩

private theorem header_ne {payload code' dag'} {h g}
    (ok : EventText.readGraph h dag = some g) :
    ¬ (Compare.publicWords (EventText.frame dag payload) <+:
       Compare.publicWords (LFRelative.Sequence.frame dag' code')) := by
  intro h
  have pre := ModuleFrame.public_prefix h
  obtain ⟨tail,eq⟩ := pre
  change List.flatMap String.utf8EncodeChar _ ++ tail = List.flatMap String.utf8EncodeChar _ at eq
  rw [LFRelative.Sequence.frame,EventText.frame] at eq
  split at eq
  · obtain ⟨suffix,read⟩ := header ok
    rw [← read] at eq
    simp only [List.flatMap_append,List.append_assoc] at eq
    have marker := congrArg (fun bytes => bytes["NO-LF-".utf8ByteSize]?) eq
    exact (by decide : (some '1'.toNat.toUInt8) ≠ some 'S'.toNat.toUInt8) marker
  · simp only [String.data_append,List.flatMap_append,List.append_assoc] at eq
    have marker := congrArg (fun bytes => bytes["NO-LF-".utf8ByteSize]?) eq
    exact (by decide : (some 'C'.toNat.toUInt8) ≠ some 'S'.toNat.toUInt8) marker

def frameWords (slots : Record.Slots) :=
  (slots.reverse.takeWhile Option.isSome).reverse

private theorem end_of (front rest : Record.Slots) (all : ∀ k ∈ rest, Option.isSome k) :
    frameWords (front ++ none::rest) = rest := by
  unfold frameWords
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,
    List.takeWhile_append_of_pos (by simpa using all : ∀ k ∈ rest.reverse, Option.isSome k)]
  simp


private theorem layout (dag : String) (f : Usage.Flow) (tags : EventTyping.Tags) :
    frameWords (EventProof.compile dag f tags).slots =
      Compare.publicWords dag ++ EventTyping.literals (EventTyping.ordered tags) := by
  let n := max 1 (EventProof.powers f)
  let ks := (List.range n).map fun i => some (2^i)
  let rest := EventTyping.literals (EventTyping.ordered tags)
  let front := some 0 :: (ks ++ List.replicate (EventProof.cells f - 1) none)
  have all : ∀ xs, ∀ k ∈ EventTyping.literals xs, Option.isSome k := by
    intro xs
    induction xs with
    | nil => simp [EventTyping.literals]
    | cons x xs ih => rcases x with ⟨_,_⟩; simpa [EventTyping.literals] using ih
  have pos (u : Usage.Flow) : 0 < EventProof.cells u := by
    induction u <;> simp [EventProof.cells] <;> omega
  have sep : List.replicate (EventProof.cells f) (none : Option Nat) =
      List.replicate (EventProof.cells f - 1) none ++ [none] := by
    have := pos f
    cases count : EventProof.cells f with
    | zero => omega
    | succ k =>
      rw [← List.reverse_replicate (n:=k+1),List.replicate_succ,List.reverse_cons,
        List.reverse_replicate,Nat.add_sub_cancel]
  have eq : (EventProof.compile dag f tags).slots = front ++ none :: (Compare.publicWords dag ++ rest) := by
    simp [front,rest,EventProof.compile,n,ks,sep]
  rw [eq,end_of]
  exact List.forall_mem_append.mpr ⟨by simp [Compare.publicWords],all _⟩

theorem framed (chosen : LFRelative.Sequence.parse code = some s)
    (ok : planText dag code = some text) (decoded : TextRecord.decodePlan text = some p) :
    frameWords p.slots = Compare.publicWords (LFRelative.Sequence.frame dag code) := by
  obtain ⟨t,_,rfl⟩ := (planned chosen).mp ok
  cases Option.some.inj (t.decoded.symm.trans decoded)
  have empty : EventTyping.ordered ∅ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp [EventTyping.ordered]
  rw [t.block.layout,layout,empty,EventTyping.literals,List.append_nil]

theorem bound (chosen : LFRelative.Sequence.parse code = some s)
    (ok : planText dag code = some text) (decoded : TextRecord.decodePlan text = some p) :
    ∃ front, p.slots = front ++ Compare.publicWords (LFRelative.Sequence.frame dag code) := by
  rw [← framed chosen ok decoded]
  exact ⟨(p.slots.reverse.dropWhile Option.isSome).reverse, by
    rw [frameWords,←List.reverse_append,List.takeWhile_append_dropWhile,List.reverse_reverse]⟩

theorem recover (chosen : LFRelative.Sequence.parse code = some s)
    (ok : planText dag code = some text) (decoded : TextRecord.decodePlan text = some p) :
    ModuleFrame.readWords (frameWords p.slots) = some (LFRelative.Sequence.frame dag code) := by
  rw [framed chosen ok decoded,ModuleFrame.words_roundtrip]

-- Compare just the original public slots. Equality forces the other
-- selection to be a sequence as well, with the exact DAG and code.
theorem same {dag' code' text' : String} {q : Record.Plan}
    (chosen : LFRelative.Sequence.parse code = some s)
    (one : planText dag code = some text) (left : TextRecord.decodePlan text = some p)
    (two : planText dag' code' = some text') (right : TextRecord.decodePlan text' = some q)
    (eq : p.slots = q.slots) : dag = dag' ∧ code = code' := by
  cases other : LFRelative.Sequence.parse code' with
  | some _ =>
    have src := recover chosen one left
    rw [eq,recover other two right] at src
    exact LFRelative.Sequence.frame_injective (Option.some.inj src).symm
  | none =>
    rw [planText,stage_single other,EventProof.stage_plan] at two
    obtain ⟨_,j,_,seen,_,tape⟩ := EventProof.emitted two
    obtain ⟨_,graph,_⟩ := (EventProof.interpreted seen).2
    have into := (framed chosen one left).symm
    rw [eq,Option.some.inj (right.symm.trans tape),EventProof.Judgment.tape,layout] at into
    exact (header_ne (payload:=j.payload) (dag':=dag) (code':=code) graph
      (by rw [into]; exact List.prefix_append ..)).elim

theorem unique {xs ys} (hit : planText dag code = some text) (decoded : TextRecord.decodePlan text = some p)
    (left : Record.check p xs) (right : Record.check p ys) : xs = ys := by
  cases src : LFRelative.Sequence.parse code with
  | none =>
    rw [planText,stage_single src,EventProof.stage_plan] at hit
    exact EventProof.plan_unique hit decoded left right
  | some s =>
    obtain ⟨t,_,rfl⟩ := (planned src).mp hit
    cases Option.some.inj (t.decoded.symm.trans decoded)
    rw [t.block.layout] at left right
    exact (EventProof.assignment_eq left).trans (EventProof.assignment_eq right).symm

#print axioms recover
#print axioms same
#print axioms unique


#print axioms emitted
#print axioms link_iff
#print axioms produced
#print axioms bound
#print axioms sound
end No.EventRoute
