import Scrutinee
import CaseOpen

/- Follow saturated eliminations through their scrutinees. The first
   demanded operator determines both the raw rule and the context
   entry. A second graph only identifies the output term. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

def observesDemand (source dag after : String) : Bool :=
  (do
    let s ← header source
    let g ← readGraph s dag
    let r ← readGraph s after
    let rhs ← r.expand 256 r.root
    return decide (g.demandStep s = some rhs)) == some true

-- Extend the ordinary registry by the one projected declaration at
-- the demand head. Existing rules take precedence. The new entry
-- must agree with the source's projected table at its exact slot.
def projectedPrefix (s : Header) (p : Projection) : Prefix :=
  let base := installed s.data
  {base with elim := fun op =>
    match base.elim op with
    | some prior => some prior
    | none =>
      if op = objectKey p.slot ∧ s.objects.length ≤ p.slot ∧
          (s.objects ++ s.projections)[p.slot]? = some (p.owner.operatorName p.mode,p.form)
      then some (p.owner.family,p.mode) else none}

theorem projected_prior {s : Header} {op rule} (p : Projection)
    (old : (installed s.data).elim op = some rule) :
    (projectedPrefix s p).elim op = some rule := by
  simp [projectedPrefix,old]

theorem projected_registration {s dag g j p} (graph : readGraph s dag = some g)
    (hit : g.projection j = some p) :
    (installed s.data).elim (objectKey p.slot) = none ∧
    (projectedPrefix s p).elim (objectKey p.slot) = some (p.owner.family,p.mode) := by
  obtain ⟨code,_,bound,entry⟩ := read_projection graph hit
  have active : s.extra g = s.projections :=
    if_pos (List.any_eq_true.mpr ⟨_,read_global graph code,decide_eq_true bound⟩)
  rw [active] at entry
  have fresh : (installed s.data).elim (objectKey p.slot) = none := by
    cases before : (installed s.data).elim (objectKey p.slot) with
    | none => rfl
    | some old =>
      obtain ⟨d,found,_⟩ := Option.map_eq_some_iff.mp before
      have declared := (s.history.slots _ (List.mem_of_find?_eq_some found)).caseAt
      have earlier := (List.getElem?_eq_some_iff.mp declared).choose
      have same : objectKey d.caseSlot = objectKey p.slot := by simpa using List.find?_some found
      unfold objectKey at same
      omega
  exact ⟨fresh,by simp [projectedPrefix,fresh,bound,entry]⟩

namespace Operator

def registry (s : Header) : Operator → Prefix
  | .simple _ _ => installed s.data
  | .projected _ p => projectedPrefix s p

def declaration (s : Header) (g : Graph) : Operator → Prop
  | .simple _ d => s.objects[d.caseSlot]? = some (d.name ++ "_case",d.caseType)
  | .projected j p =>
      g.projection j = some p ∧ g.code j = some (.global p.slot) ∧
      s.objects.length ≤ p.slot ∧
      (s.objects ++ s.extra g)[p.slot]? = some (p.owner.operatorName p.mode,p.form) ∧
      p.raw = generated p.owner.family p.mode ∧ eraseSubject p.raw = some p.form.dataRaw

theorem registration {s g op dag} (graph : readGraph s dag = some g)
    (reg : Registered s g op) :
    declaration s g op ∧
      (registry s op).elim (objectKey op.slot) = some (op.owner.family,op.mode) := by
  cases op with
  | simple _ _ => exact ⟨(s.history.slots _ reg.2).caseAt,case_present s.history.order reg.2⟩
  | projected j p =>
    obtain ⟨_,hit,_⟩ := reg
    obtain ⟨code,_,bound,entry⟩ := read_projection graph hit
    refine ⟨⟨hit,code,bound,entry,p.exact,?_⟩,(projected_registration graph hit).2⟩
    rw [p.exact]
    exact DataBlock.projected_raw p.checked

end Operator

-- The complete route records every enclosing subject position. The
-- final step retains the exact method syntax and constructor arguments.
def Demanded (s : Header) (g : Graph) (op : Operator) (rhs : Raw) : Prop :=
  op.Registered s g ∧ op.owner ∈ selected s g ∧ op.declaration s g ∧
    ∃ n fs t u exact, Demand.Route s g fs ∧
      g.expand 256 g.root = some (closeLams n (Demand.plug fs t)) ∧
      rhs = closeLams n (Demand.plug fs u) ∧ op.Principal t u ∧
      Converted op.owner.family (generated op.owner.family) op.mode (objectKey op.slot) t u ∧
      CaseReduction (op.registry s) (closeLams n (Demand.plug fs t))
        (closeLams n (Demand.plug fs exact)) rhs

theorem linked_demand {source dag tape record}
    (link : EventProof.linkText dag source tape record = true) :
    ∃ s g j, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧
      ∀ rhs, g.demandStep s = some rhs ↔ j.payload.isEmpty = false ∧
        ∃ op, Demanded s g op rhs ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,bytes,_,reachable,valid⟩ := EventProof.linked_manifest link
  refine ⟨s,g,j,src,graph,built,valid,?_⟩
  intro rhs
  constructor
  case mpr =>
    rintro ⟨_,op,⟨reg,_,_,n,fs,t,u,_,route,exp,rfl,principal,_⟩,_⟩
    exact (Graph.demandStep_iff graph).mpr
      ⟨n,_,_,exp,rfl,op,fs,t,u,reg,route,rfl,rfl,principal⟩
  intro result
  obtain ⟨n,_,_,expanded,rfl,op,fs,t,u,reg,route,rfl,rfl,principal⟩ := Graph.demandStep_some result
  have done := Operator.fire_iff.mpr principal
  have exactCall := done
  rw [Operator.fire_eq] at exactCall
  obtain ⟨decl,entry⟩ := Operator.registration graph reg
  obtain ⟨exact,step⟩ := converted_forward entry exactCall
  have owned : op.owner ∈ selected s g := by
    cases op with
    | simple i d =>
      exact (reachable d reg.2 i d.caseSlot reg.1 (by rw [(s.history.slots _ reg.2).caseAt]; rfl)).1
    | projected _ _ => exact projected_used graph reg.2.1
  have payload : j.payload.isEmpty = false := by
    cases empty : j.payload.isEmpty with
    | false => rfl
    | true => rw [(manifest_empty bytes).mp empty] at owned; contradiction
  refine ⟨payload,op,⟨reg,owned,decl,n,fs,t,u,exact,route,expanded,rfl,principal,
    checked_conversion op.owner.valid_products exactCall,
    (Demand.reduction step fs).close n⟩,?_⟩
  cases op with
  | simple _ _ => exact typed_under graph built valid reg.2 expanded done
  | projected _ _ => exact typed_projected graph built valid reg.2.1 reg.2.2 expanded done

theorem observed_demand {source dag after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesDemand source dag after = true) :
    ∃ s g j r op rhs, header source = some s ∧
      readGraph s dag = some g ∧ EventProof.interpret s dag = some j ∧ j.valid ∧
      readGraph s after = some r ∧ r.expand 256 r.root = some rhs ∧
      Demanded s g op rhs ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,valid,checked⟩ := linked_demand link
  simp [observesDemand,src,graph,Option.bind_eq_some_iff] at seen
  obtain ⟨r,result,rhs,afterOK,fired⟩ := seen
  obtain ⟨_,op,step,typed⟩ := (checked rhs).mp fired
  exact ⟨s,g,j,r,op,rhs,src,graph,built,valid,result,afterOK,step,typed⟩

#print axioms projected_prior
#print axioms projected_registration
#print axioms linked_demand
#print axioms observed_demand
end No.EventText
