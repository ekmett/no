import IndexedDerivation
import ClassCertificate

/- The same judgment applies to the root and to every separately checked
   declaration. Only the root uses the complete declaration table. -/
namespace No
set_option autoImplicit false
open EventText Index IndexEvents IndexPositive

namespace IndexEvents

structure ClosedJudgment (h : Header) (s : Statement) (p : Program s) : Prop
    extends Judgment s.graph s.globals s.graph.root p.term s.goal where
  profile : IndexEvents.model h s.graph = some s
  annotated : program s = some p
  valid : ∀ v R ρ δ μ, Index.Valid (atoms (interpretation h v R))
    (families (interpretation h v R)) ρ s.globals δ μ

namespace ClosedJudgment
variable {h : Header} {s : Statement} {p : Program s} (c : ClosedJudgment h s p)
include c

theorem target : readTy [] h.target = some s.target := by
  have built := c.profile
  simp [IndexEvents.model,IndexEvents.profile,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,⟨_,read⟩,eq⟩ := built
  exact read.trans (congrArg (fun x => some x.target) eq)

-- Any further derivation from these assumptions, including a body
-- checked in a strict prefix, uses the same interpretation.
theorem consequence {g : Graph} {Γ : List Ty} {k : Nat} {t : Proof} {a : Ty}
    (sub : Γ ⊆ s.globals) (der : Derives g [] Γ k t a) (v R ρ δ μ) :
    Meaning h v R ρ a δ μ :=
  Index.soundIn der.check _ _ _ _ _ fun b mem => c.valid v R ρ δ μ b (sub mem)

theorem meaning (v R ρ δ μ) : Meaning h v R ρ s.goal δ μ :=
  c.consequence (fun _ mem => mem) c.derivation v R ρ δ μ

-- Account for both representations of the empty type. Indexed graph
-- types use the erased type binder. The embedded Core uses its own binder.
theorem consistent {a : Ty} (mem : a ∈ s.goal :: s.globals) :
    a ≠ .allTy (.tvar 0) ∧ a ≠ .base .void ∧ blocked h a = false := by
  have truth : Meaning h (fun _ => False) (fun _ _ => False) (fun _ => 0) a
      (fun _ => False) noMotives := by
    rcases List.mem_cons.mp mem with rfl | present
    · exact c.meaning ..
    · exact c.valid _ _ _ _ _ a present
  refine ⟨?_,?_,Bool.eq_false_iff.mpr fun bad => no_blocked bad truth⟩
  · rintro rfl
    exact truth False
  · rintro rfl
    exact truth False

theorem not_void : s.goal ≠ .allTy (.tvar 0) :=
  (c.consistent List.mem_cons_self).1

theorem not_blocked : blocked h s.goal = false :=
  (c.consistent List.mem_cons_self).2.2

-- This covers the written target, all source declarations, generated
-- objects and the selected projections appended after them.
theorem registered {n : String} {f : Form}
    (mem : (n,f) ∈ (h.name,h.target) :: (h.objects ++ h.extra s.graph)) :
    ∃ a, readTy [] f = some a ∧ normal a ∈ s.goal :: s.globals := by
  rcases List.mem_cons.mp mem with eq | present
  · cases eq
    exact ⟨_,c.target,List.mem_cons_self⟩
  obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨a,read,slot⟩ := CaseFlow.profile_read c.profile hit
  exact ⟨a,read,List.mem_cons_of_mem _ (List.mem_of_getElem? slot)⟩

theorem no_empty_form (n : String) (hidden : Bool) :
    (n,Form.all hidden (.bound 0)) ∉ (h.name,h.target) :: (h.objects ++ h.extra s.graph) := by
  intro mem
  obtain ⟨a,read,present⟩ := c.registered mem
  have empty : readTy [] (.all hidden (.bound 0)) = some (.allTy (.tvar 0)) := rfl
  cases Option.some.inj (read.symm.trans empty)
  exact (c.consistent present).1 rfl

end ClosedJudgment
end IndexEvents

namespace EventText.DefinitionChain

theorem Definition.judgment {h : Header} {s : Statement} {d : SourceBody} {g : Graph} {k : Nat}
    (b : Definition h s d g k) :
    Judgment g (s.globals.take d.slot) k b.term.term (normal b.target) :=
  judgment_iff.mpr ⟨b.term.source,b.verified⟩

theorem HeaderCertificate.judgment {dag : String} (c : HeaderCertificate dag) :
    ClosedJudgment c.header c.state c.caller :=
  ⟨c.caller.judgment c.verified,c.profile,c.annotated,c.valid⟩

end EventText.DefinitionChain

namespace EventText.Classes

theorem EntryDefinition.judgment {ds : List Ty} {entry : Nat × Explicit.Raw} {g : Graph} {k : Nat}
    (b : EntryDefinition ds entry g k) :
    Judgment g ((ds.map normal).take entry.1) k b.term.term (normal b.target) :=
  judgment_iff.mpr ⟨b.term.source,b.verified⟩

theorem View.judgment {r : Registration} {g : Graph} {sites : List BodySite}
    (c : View r g sites) : ClosedJudgment r.header c.state c.checked.caller :=
  ⟨c.checked.caller.judgment c.checked.verified,c.graph.symm ▸ c.profile,c.checked.read,
    c.checked.toLayout.valid c.profile c.unpack (fun _ => c.checked.definition)⟩

end EventText.Classes

#print axioms IndexEvents.ClosedJudgment.target
#print axioms IndexEvents.ClosedJudgment.consequence
#print axioms IndexEvents.ClosedJudgment.meaning
#print axioms IndexEvents.ClosedJudgment.consistent
#print axioms IndexEvents.ClosedJudgment.not_void
#print axioms IndexEvents.ClosedJudgment.not_blocked
#print axioms IndexEvents.ClosedJudgment.registered
#print axioms IndexEvents.ClosedJudgment.no_empty_form
#print axioms EventText.DefinitionChain.Definition.judgment
#print axioms EventText.DefinitionChain.HeaderCertificate.judgment
#print axioms EventText.Classes.EntryDefinition.judgment
#print axioms EventText.Classes.View.judgment
end No
