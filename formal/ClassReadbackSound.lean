import ClassReadback
import GoldModulesSound
import RefinedReadbackSemantics
import ClassReadNamesSound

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

  | mixed {m : ModuleApplications.MixedProgram snap t.src} {xs : List Nat} :
      t.front = .mixed m → Record.prepare t.program.tape ws = some xs →
      m.program.evidence (Record.values xs) = e →
      GoldModules.MixedEvidence m.request m.certificate m.inventory e (ModuleClassPath.erase 0 e) →
      Caller t ws e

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

  · rename_i m
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ctx
    obtain ⟨_,_,rfl⟩ := ctx
    subst e
    exact .mixed front ready rfl
      (GoldModules.mixed_evidence (frame := ModuleFrame.frame snap) m prepared pass)

theorem same_words {other : List Nat} (left : render t ws = some out)
    (right : render t other = some out) : ws = other := by
  obtain ⟨d,_,_,ctx,_,_,a,_⟩ := replayed left
  obtain ⟨d',_,_,ctx',_,_,b,_⟩ := replayed right
  cases Option.some.inj (ctx.symm.trans ctx')
  exact (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2

-- Both the anonymous binders and the evidence tree are checked
-- before the class caller is interpreted at its original scope.
private theorem unwrapped {tag t x} (ok : unwrap tag t = some x) : t = wrap tag x := by
  unfold unwrap at ok
  split at ok <;> try contradiction
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i same
  cases ok
  rw [same]
  rfl

private theorem recovered {d : Context} {e : Proof} (ok : recover d out = some (e,ws)) :
    ∃ body, ClassSurface.read out = some (d.names.goal,wrap d.proof body) ∧
      elaborate d body = some e ∧ d.program.tree.inputs e = some ws := by
  simp only [recover,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨⟨goal,t⟩,read,_,name,body,parsed,_,typed,_,words,done⟩ := ok
  cases done
  have eq : goal = d.names.goal := by simpa [guard] using name
  exact ⟨body,by rw [←eq,←unwrapped parsed]; exact read,typed,words⟩

open ModuleApplications (MixedProgram)
open RefinedReadback (canonical Script)
open ModuleClassPath (erase)

-- The emitted tree has exactly the written product grouping. Its
-- independent identity proofs are erased in the assignment.
def Displayed (t : Target snap) (m : MixedProgram snap t.src)
    (ws : List Nat) (out : String) (e : Proof) : Prop :=
  let q := m.request
  ∃ d term, context t = some d ∧
    ClassSurface.read out = some (q.draft.claim.name,wrap (some (witnesses q.keys)) term) ∧
    elaborate d term = some e ∧ m.program.tree.inputs e = some ws ∧
    (canonical q.points).termAt (ClassEvaluation.Grouped.keys q.assembly.bundle) q.domain
      q.codomain (erase 0 e) = (Script.church (erase 0 e) (Script.evidence q.keys),[]) ∧
    MixedClosed.Typed q (canonical q.points) (erase 0 e)

theorem mixed {m : MixedProgram snap t.src}
    (front : t.front = .mixed m) (hit : render t ws = some out) :
    ∃ xs e, Record.prepare t.program.tape ws = some xs ∧
      m.program.evidence (Record.values xs) = e ∧ Displayed t m ws out e := by
  have pass := t.checked.mp (checked hit)
  obtain ⟨d,xs,e,made,ready,term,replay,_⟩ := replayed hit
  obtain ⟨body,read,elaborated,back⟩ := recovered replay
  refine ⟨xs,e,ready,?_⟩
  have ctx := made
  rw [context,front] at ctx
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ctx
  obtain ⟨ns,_,rfl⟩ := ctx
  have payload : m.program.evidence (Record.values xs) = e := term
  rw [Target.program,front] at ready pass
  have typed := GoldModules.mixed_evidence (frame := ModuleFrame.frame snap) m ready pass
  change GoldModules.MixedEvidence _ _ _ _ (erase 0 (m.program.evidence (Record.values xs))) at typed
  rw [payload] at typed
  rw [ns.goalName,m.request.goalName] at read
  exact ⟨payload,_,body,made,read,elaborated,back,
    RefinedReadback.canonical_term_at m.request.keys _ _ _ typed.path.closed,typed.typed _⟩

#print axioms mixed
#print axioms replayed
#print axioms exact_caller
#print axioms same_words
end No.ClassReadback
