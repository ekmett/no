import DefinitionPrefix
import CaseModel

/- Interpret definitions in declaration order. The type of a body
   follows from checks in its strict prefix. An opaque object still
   requires a meaning unless its declaration is generated from data. -/
namespace No.IndexPositive
open EventText Index

variable {h : Header} {g : Graph} {s : IndexEvents.Statement}
  {v : Props} {R : Relations} {ρ : Env} {δ : Props} {μ : Motives}

def Accounted (h : Header) (s : IndexEvents.Statement) (stop : Nat) (v R ρ δ μ) :=
  ∀ j a, j < stop → s.globals[j]? = some a → ¬ Generated h j →
    (∃ e, Index.verify (s.globals.take j) a e) ∨ Meaning h v R ρ a δ μ

-- This applies to any number of bodies, with generated constructors
-- and eliminators interspersed. Projections beyond the source table
-- are already interpreted by the declaration-order model.
theorem valid_with_bodies (built : IndexEvents.model h g = some s)
    (entries : Accounted h s h.objects.length v R ρ δ μ) :
    Index.Valid (atoms (interpretation h v R)) (families (interpretation h v R))
      ρ s.globals δ μ := by
  apply valid built
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro a source slot other
    rcases entries j a source slot other with ⟨e,ok⟩ | assumed
    · apply (Index.verifiedIn ok).1
      intro t member
      obtain ⟨k,earlier⟩ := List.mem_iff_getElem?.mp member
      rw [List.getElem?_take] at earlier
      split at earlier <;> try contradiction
      rename_i lt
      by_cases data : Generated h k
      · exact generated built earlier data v R ρ δ μ
      exact ih k lt t (Nat.lt_trans lt source) earlier data
    · exact assumed

#print axioms valid_with_bodies
end No.IndexPositive

namespace No.EventText.Delta
open Index IndexPositive

variable {real raw source dag bodySource bodyDag tape record bodyTape bodyRecord : String}
  {v : Props} {R : Relations} {ρ : Env} {δ : Props} {μ : Motives}

-- Both links are checked using their own graph and event plan. The
-- declaration reader ties them to the same source and body, including
-- the actual definition node of the caller's transparent graph.
theorem Declaration.meaning (d : Declaration real raw source dag bodySource bodyDag)
    (caller : EventProof.linkText dag source tape record)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord)
    (prior : Accounted d.caller.header d.caller.state d.slot v R ρ δ μ) :
    Meaning d.caller.header v R ρ d.caller.state.goal δ μ := by
  apply (Index.verifiedIn (d.caller.checked caller)).1
  apply valid_with_bodies d.caller.model.2
  intro j a sourceSlot slot external
  by_cases latest : j = d.slot
  · subst j
    obtain rfl := Option.some.inj (slot.symm.trans d.declared)
    exact .inl ⟨_,(d.body_before caller body).1⟩
  exact prior j a (by rw [← d.newest] at sourceSlot; omega) slot external

def checkClosed (real raw source dag bodySource bodyDag tape record bodyTape bodyRecord : String) :
    Option Ty := do
  let d ← declaration real raw source dag bodySource bodyDag
  guard (dataBefore d.caller.header d.slot)
  guard (EventProof.linkText dag source tape record)
  guard (EventProof.linkText bodyDag bodySource bodyTape bodyRecord)
  return d.caller.state.goal

variable {goal : Ty}

theorem checked (ok : checkClosed real raw source dag bodySource bodyDag
    tape record bodyTape bodyRecord = some goal) :
    ∃ d, declaration real raw source dag bodySource bodyDag = some d ∧
      dataBefore d.caller.header d.slot ∧ d.caller.state.goal = goal ∧
      Index.verify (d.caller.state.globals.take d.slot) d.callee.state.goal d.callee.proof.term ∧
      Index.verify d.caller.state.globals goal d.caller.proof.term ∧
      Usage.run d.caller.proof.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning d.caller.header v R ρ goal δ μ) ∧
      blocked d.caller.header goal = false := by
  simp [checkClosed,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,got,data,caller,body,rfl⟩ := ok
  have closed := fun v R ρ δ μ => d.meaning (v:=v) (R:=R) (ρ:=ρ) (δ:=δ) (μ:=μ) caller body
    (fun _ _ lt _ external => (external (generated_before data lt)).elim)
  have verified := d.caller.checked caller
  refine ⟨d,got,data,rfl,(d.body_before caller body).1,verified,(Index.verifiedIn verified).2,closed,?_⟩
  exact Bool.eq_false_iff.mpr fun bad => no_blocked bad
    (closed (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives)

theorem reject_void :
    checkClosed real raw source dag bodySource bodyDag tape record bodyTape bodyRecord ≠
      some (.allTy (.tvar 0)) := by
  intro ok
  obtain ⟨_,_,_,_,_,_,_,meaning,_⟩ := checked ok
  exact meaning (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives False

#print axioms Declaration.meaning
#print axioms checked
#print axioms reject_void
end No.EventText.Delta
