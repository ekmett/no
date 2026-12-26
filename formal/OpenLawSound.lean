import OpenLawClosed
import OpenLawTyping
import ClosedDerivation

namespace No.OpenLaw
set_option autoImplicit false
open EventText hiding Signature
open EventText.Subject.Replay (Has)
open Explicit (Raw)
open Eliminators (Signature products)

private theorem introduced {σ : Signature} {t a : Raw} {u}
    (hit : Subject.Replay.under {} σ a t = some u) : Has σ t a u := by
  induction t generalizing σ a u with
  | lam body ih =>
    obtain ⟨⟨_,_⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases a <;> rw [Signature.under] at ok <;> try contradiction
    obtain ⟨⟨_,_⟩,head,endAt⟩ := Option.bind_eq_some_iff.mp ok
    cases endAt
    exact .lam (ih (Option.map_eq_some_iff.mpr ⟨_,head,rfl⟩))
  | _ =>
    obtain ⟨⟨_,_⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [Signature.under.eq_3 _ _ _ _ (by simp)] at ok
    obtain ⟨_,typed,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact Subject.Replay.checked typed

variable {q : Request} {dag : String} (r : Reading q dag)

def Reading.after (r : Reading q dag) :=
  install q.layout.signature r.expanded.dataRaw r.raw.term

theorem Reading.judgment :
    IndexEvents.ClosedJudgment {q.layout.header with target := r.expanded} r.state r.program := by
  have same : r.state.graph = r.graph := by
    have h := r.model
    simp [IndexEvents.model,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,eq⟩ := h
    rw [← eq]
  refine ⟨r.program.judgment r.checked,by rw [same]; exact r.model,r.annotated,?_⟩
  rw [r.closed]
  simp [Index.Valid]

theorem Reading.source :
    Subject.AliasRead q.layout.header (q.layout.aliases.map Alias.binding) dag r.raw r.graph :=
  Subject.readAliases_ok r.exactGraph

theorem Reading.caller :
    ∃ u, Has q.layout.signature r.raw.term q.layout.header.target.dataRaw u ∧
      Has q.layout.signature r.raw.term r.expanded.dataRaw u ∧ Usage.run u [] = some [] := by
  obtain ⟨u,typed,paid⟩ := r.rawChecked
  have term := introduced typed
  exact ⟨u,.convert term ⟨_,.refl,r.exposed⟩,term,paid⟩

theorem Reading.installed :
    r.after.env.body callerKey = some r.raw.term ∧
      r.after.globals callerKey = some r.expanded.dataRaw ∧
      Foundation.Installed keys r.after.env ∧
      ∀ op, r.after.globals (keys.key op) = some (Foundation.decl keys op).1.1 := by
  refine ⟨rfl,rfl,fun op => ?_,fun op => ?_⟩
  · cases op <;> rfl
  · have noObjects := r.source.empty.1
    cases op <;> simp [after,install,Layout.signature,Foundation.symbols,noObjects,keys,
      Foundation.Keys.key,callerKey,objectKey,Foundation.decl]

theorem Reading.equations (a : Claim) (mem : a ∈ q.claims) :
    (∃ ds, Proven r.after keys (a.equation ds) ∧
      ∃ u, Has ((a.equation ds).locals r.after)
        (Foundation.equal keys a.carrier a.lhs a.rhs) .universe u ∧
        ∀ rest, Usage.run u rest = some rest) ∧
    ∃ u, Has r.after (closeLams a.bs.length (Foundation.witness keys a.carrier a.witness))
      (products a.bs (Foundation.equal keys a.carrier a.lhs a.rhs)) u ∧ Usage.run u [] = some [] := by
  obtain ⟨ds,proof⟩ := r.proved a mem
  exact ⟨⟨ds,proof,proof.goalUnder (r.installed.2.2.2 .eq)⟩,proof.typed⟩

theorem accepted {src : ModuleSource.Source} (ok : check src dag = true) :
    ∃ q, parse src = some q ∧ ∃ r : Reading q dag, read q dag = some r := by
  unfold check at ok
  split at ok <;> try contradiction
  exact ⟨_,by assumption,Option.isSome_iff_exists.mp ok⟩

#print axioms Reading.judgment
#print axioms Reading.caller
#print axioms Reading.source
#print axioms Reading.installed
#print axioms Reading.equations
#print axioms accepted
end No.OpenLaw
