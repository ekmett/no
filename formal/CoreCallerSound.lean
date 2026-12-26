import CoreCaller
import LFProducerRecoverySound

/- Both directions use the same projection of the caller. In particular
   the exact evidence includes the grades and types omitted by Raw. -/
namespace No.LFProducer.CoreCaller
set_option autoImplicit false
open Explicit (Raw)
open Applications (Target Program)
open Record (values)
variable {source path : String} {old : Target source path}
    {ws xs : List Nat} {t : Raw} {e : Core.Evidence}

structure Assignment (old : Target source path) (ws xs : List Nat) (t : Raw)
    (e : Core.Evidence) : Prop where
  ready : Record.prepare old.program.tape ws = some xs
  checked : Record.check old.program.tape ws = true
  valid : old.program.Valid (values xs)
  shape : Recovery.Shape Recovery.additive 0 e t
  graph : ∃ g, EventText.sourceGraph old.header t = some g ∧
    (∃ o, old.program.openGraph g = some o ∧ o.words = ws ∧ o.xs = xs) ∧
    old.program.Reads g (values xs) ∧ old.program.Annotated g (values xs)

def Exact (old : Target source path) (ws : List Nat) (t : Raw) (e : Core.Evidence) : Prop :=
  ∃ xs, Assignment old ws xs t e ∧
    ∃ s parsed c, old.program = .core s parsed c ∧ c.evidence (values xs) = e

def Origin (old : Target source path) (ws : List Nat) (t : Raw) : Prop :=
  ∃ e, Exact old ws t e ∧ project old e = some ws

private theorem assignment (hit : reopen old e = some (t,ws,xs)) :
    Assignment old ws xs t e := by
  simp only [reopen,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨raw,_⟩,walk,g,sourceGraph,o,opened,done⟩ := hit
  cases done
  exact ⟨o.ready,o.checked,old.program.sound o.ready o.checked,Recovery.walk_sound walk,
    g,sourceGraph,⟨o,opened,rfl,rfl⟩,o.origin,old.program.annotation opened⟩

private theorem core {h : EventText.Header} {p : Program source h} {decode : Values → Core.Evidence}
    (found : decoder p = some decode) (v : Values) :
    ∃ s parsed c, p = .core s parsed c ∧ c.evidence v = decode v := by
  cases p with
  | mixed _ => cases found
  | core s parsed c =>
    rw [decoder] at found
    split at found <;> cases found
    exact ⟨s,parsed,c,rfl,rfl⟩

theorem project_exact (hit : project old e = some ws) :
    ∃ t, recover old ws = some t ∧ Exact old ws t e := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨decode,found,⟨term,words,cells⟩,opened,ok⟩ := hit
  simp [guard] at ok
  obtain ⟨same,rfl⟩ := ok
  have a := assignment opened
  have checked := Record.checkedValues_iff.mpr ⟨cells,a.ready,a.checked,rfl⟩
  subst e
  refine ⟨term,?_,cells,a,core found _⟩
  change reopen old (decode fun i => cells.toArray[i]?.getD 0) = some (term,words,cells) at opened
  simp only [recover,found,checked,Option.bind_eq_bind,Option.bind_some,opened]
  simp [guard]

theorem project_ok (hit : project old e = some ws) :
    Record.check old.program.tape ws = true ∧ (recover old ws).isSome := by
  obtain ⟨t,read,_,a,_⟩ := project_exact hit
  exact ⟨a.checked,by simp [read]⟩

theorem recovered (hit : recover old ws = some t) : Origin old ws t := by
  simp only [recover,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨decode,found,cells,filled,⟨term,words,ys⟩,opened,ok⟩ := hit
  simp [guard] at ok
  obtain ⟨rfl,rfl⟩ := ok
  obtain ⟨xs,ready,_,rfl⟩ := Record.checkedValues_iff.mp filled
  have a := assignment opened
  have eq := Option.some.inj (ready.symm.trans a.ready)
  subst ys
  refine ⟨decode (values xs),⟨xs,a,core found _⟩,?_⟩
  change reopen old (decode (values xs)) = some (term,words,xs) at opened
  simp [project,found,opened,guard]

-- The original graph projector is a function of this header and
-- this caller. Two different assignments cannot print as one term.
theorem unique_words {other : List Nat} (l : Origin old ws t) (r : Origin old other t) :
    ws = other := by
  obtain ⟨_,⟨_,a,_⟩,_⟩ := l
  obtain ⟨_,⟨_,b,_⟩,_⟩ := r
  obtain ⟨_,hg,⟨_,ho,left,_⟩,_⟩ := a.graph
  obtain ⟨_,hk,⟨_,hp,right,_⟩,_⟩ := b.graph
  cases Option.some.inj (hg.symm.trans hk)
  cases Option.some.inj (ho.symm.trans hp)
  exact left.symm.trans right

#print axioms unique_words
#print axioms project_exact
#print axioms project_ok
#print axioms recovered
end No.LFProducer.CoreCaller
