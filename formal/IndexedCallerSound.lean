import IndexedCaller
import LFProducerRecoverySound

/- Graph projection pins the annotations of the mixed proof. The
   accepting assignment supplies its typing and resource check. -/
namespace No.LFProducer.IndexedCaller
set_option autoImplicit false
open Explicit (Raw)
open Applications (Target Program)
open Index (Proof)
open Record (values)
variable {source path : String} {old : Target source path} {ws : List Nat} {t : Raw}

structure Assignment (old : Target source path) (ws xs : List Nat) (t : Raw)
    (e : Proof) : Prop where
  ready : Record.prepare old.program.tape ws = some xs
  checked : Record.check old.program.tape ws = true
  valid : old.program.Valid (values xs)
  shape : Recovery.Shape view 0 (.proof [] e) t
  graph : ∃ g, EventText.sourceGraph old.header t = some g ∧
    (∃ o, old.program.openGraph g = some o ∧ o.words = ws ∧ o.xs = xs) ∧
    old.program.Reads g (values xs) ∧ old.program.Annotated g (values xs)

def Origin (old : Target source path) (ws : List Nat) (t : Raw) : Prop :=
  ∃ xs e, Assignment old ws xs t e ∧
    ∃ c, old.program = .mixed c ∧ c.evidence (values xs) = e

private theorem mixed {h : EventText.Header} {p : Program source h} {decode : Values → Proof}
    (found : decoder p = some decode) (v : Values) :
    ∃ c, p = .mixed c ∧ c.evidence v = decode v := by
  cases p with
  | core _ _ _ => cases found
  | mixed c => cases found; exact ⟨c,rfl,rfl⟩

theorem recovered (hit : recover old ws = some t) : Origin old ws t := by
  simp only [recover,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨decode,found,cells,filled,⟨term,_⟩,walk,g,graph,o,opened,ok⟩ := hit
  simp [guard] at ok
  obtain ⟨same,rfl⟩ := ok
  obtain ⟨xs,ready,checked,rfl⟩ := Record.checkedValues_iff.mp filled
  have eq := Option.some.inj (ready.symm.trans (same ▸ o.ready))
  refine ⟨xs,decode (values xs),⟨ready,checked,old.program.sound ready checked,
    Recovery.walk_sound walk,g,graph,⟨o,opened,same,eq.symm⟩,?_⟩,mixed found _⟩
  rw [eq]
  exact ⟨o.origin,old.program.annotation opened⟩

theorem unique_words {other : List Nat} (l : Origin old ws t) (r : Origin old other t) :
    ws = other := by
  obtain ⟨_,_,a,_⟩ := l
  obtain ⟨_,_,b,_⟩ := r
  obtain ⟨_,hg,⟨_,ho,left,_⟩,_⟩ := a.graph
  obtain ⟨_,hk,⟨_,hp,right,_⟩,_⟩ := b.graph
  cases Option.some.inj (hg.symm.trans hk)
  cases Option.some.inj (ho.symm.trans hp)
  exact left.symm.trans right

#print axioms recovered
#print axioms unique_words
end No.LFProducer.IndexedCaller
