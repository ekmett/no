import ClassReadback
import GoldModulesSound

/- The displayed caller is re-elaborated without a submitted graph
   or a record. Agreement includes grades, de Bruijn indices, carrier
   slots, ordered dictionaries, and the original syntactic form. -/
namespace No.ClassReadback
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target)
open Index (Proof)
variable {snap : Snapshot} {t : Target snap} {ws : List Nat} {out : String}

theorem replayed (hit : render t ws = some out) :
    ∃ d xs e, context t = some d ∧ Record.prepare t.program.tape ws = some xs ∧
      d.program.evidence (Record.values xs) = e ∧ recover d out = some (e,ws) ∧
      out.utf8ByteSize ≤ 262144 := by
  simp only [render,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨values,found,d,made,⟨term,_⟩,_,text,shown,_,ok,rfl⟩ := hit
  obtain ⟨xs,ready,_,rfl⟩ := Record.checkedValues_iff.mp found
  exact ⟨d,xs,_,made,ready,rfl,by simpa [guard,Record.values] using ok,(ClassSurface.read_show shown).2⟩

inductive Caller (t : Target snap) (ws : List Nat) (e : Proof) : Prop where
  | unary {c : ModuleApplications.ClassProgram snap t.src} {xs : List Nat} :
      t.front = .classes c → Record.prepare t.program.tape ws = some xs →
      c.program.evidence (Record.values xs) = e →
      GoldModules.ClassEvidence c.assembly c.certificate e c.contextual → Caller t ws e
  | grouped {c : ModuleApplications.GroupedProgram snap t.src} {xs : List Nat} :
      t.front = .grouped c → Record.prepare t.program.tape ws = some xs →
      c.program.evidence (Record.values xs) = e →
      ModuleGroupedEvidence.Evidence c.assembly c.certificate e → Caller t ws e

theorem exact_caller (hit : render t ws = some out) :
    ∃ e, interpret t out = some e ∧ Caller t ws e := by
  have pass := t.checked.mp (checked hit)
  obtain ⟨d,xs,e,ctx,ready,term,replay,_⟩ := replayed hit
  refine ⟨e,by simp [interpret,ctx,replay],?_⟩
  have prepared := ready
  unfold context at ctx
  unfold Target.program at prepared pass
  cases front : t.front <;> rw [front] at ctx prepared pass <;> try contradiction
  · rename_i c
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ctx
    obtain ⟨_,_,_,_,rfl⟩ := ctx
    subst e
    exact .unary front ready rfl
      (GoldModules.class_evidence (frame := ModuleFrame.frame snap) c.typed prepared pass)
  · rename_i g
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ctx
    obtain ⟨_,_,rfl⟩ := ctx
    subst e
    exact .grouped front ready rfl
      (ModuleGroupedEvidence.evidence (frame := ModuleFrame.frame snap) g.typed prepared pass)

theorem same_words {other : List Nat} (left : render t ws = some out)
    (right : render t other = some out) : ws = other := by
  obtain ⟨d,_,_,ctx,_,_,a,_⟩ := replayed left
  obtain ⟨d',_,_,ctx',_,_,b,_⟩ := replayed right
  cases Option.some.inj (ctx.symm.trans ctx')
  exact (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2

#print axioms replayed
#print axioms exact_caller
#print axioms same_words
end No.ClassReadback
