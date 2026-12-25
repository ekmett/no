import Scrutinee
import CaseOpen

/- Follow saturated eliminations through their scrutinees. The first
   demanded operator determines both the raw rule and the context
   entry. A second graph only identifies the output term. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

def observesDemand (source dag reached after : String) : Bool :=
  (do
    let s ← header source
    let g ← readGraph s dag
    let q ← readGraph s reached
    let atCall ← q.expand 256 q.root
    let r ← readGraph s after
    let rhs ← r.expand 256 r.root
    return decide (g.demandStep s = some (atCall,rhs))) == some true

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

theorem projected_registration_at {s : Header} {p : Projection}
    (bound : s.objects.length ≤ p.slot)
    (entry : (s.objects ++ s.projections)[p.slot]? = some (p.owner.operatorName p.mode,p.form)) :
    (installed s.data).elim (objectKey p.slot) = none ∧
    (projectedPrefix s p).elim (objectKey p.slot) = some (p.owner.family,p.mode) := by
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

theorem projected_registration {s dag g j p} (graph : readGraph s dag = some g)
    (hit : g.projection j = some p) :
    (installed s.data).elim (objectKey p.slot) = none ∧
    (projectedPrefix s p).elim (objectKey p.slot) = some (p.owner.family,p.mode) := by
  obtain ⟨code,_,bound,entry⟩ := read_projection graph hit
  have active : s.extra g = s.projections :=
    if_pos (List.any_eq_true.mpr ⟨_,read_global graph code,decide_eq_true bound⟩)
  rw [active] at entry
  exact projected_registration_at bound entry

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
def Demanded (s : Header) (g : Graph) (op : Operator) (reached rhs : Raw) : Prop :=
  op.Registered s g ∧ op.owner ∈ selected s g ∧ op.declaration s g ∧
    ∃ n fs raw t m u exact, Demand.Route s g fs ∧ Demand.Path raw fs t ∧
      g.expand 256 g.root = some (closeLams n raw) ∧
      reached = closeLams n (Demand.plug fs m) ∧ rhs = closeLams n (Demand.plug fs u) ∧
      op.Exposes t m u ∧
      Forward (op.registry s) (closeLams n raw) reached ∧
      Converted op.owner.family (generated op.owner.family) op.mode (objectKey op.slot) m u ∧
      CaseReduction (op.registry s) reached (closeLams n (Demand.plug fs exact)) rhs

-- Projecting the subject and then dispatching the selected method is
-- one case reduction from the original graph, up to index conversion.
theorem Demanded.composed {s g op reached rhs} (path : Demanded s g op reached rhs) :
    ∃ before exact, g.expand 256 g.root = some before ∧
      CaseReduction (op.registry s) before exact rhs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,input,_,_,_,selected,_,⟨mid,l,r⟩,step⟩ := path
  exact ⟨_,_,input,⟨mid,.trans selected l,r⟩,step⟩

private theorem preserve_visit {op : Operator} {s g j dag t u raw fs n}
    (graph : readGraph s dag = some g) (built : EventProof.interpret s dag = some j)
    (valid : j.valid) (reg : op.Registered s g)
    (expanded : g.expand 256 g.root = some (closeLams n raw))
    (path : Demand.Path raw fs t) (visit : CaseVisit op.fire t u) : TypedReduct g j (closeLams n (Demand.plug fs u)) := by
  apply typed_registered graph built valid expanded path
  cases op with
  | simple _ _ => exact .simple reg.2 visit
  | projected _ _ => exact .projected reg.2.1 reg.2.2 visit

theorem close_forward {env x y} (step : Forward env x y) (n) :
    Forward env (closeLams n x) (closeLams n y) := by
  induction n with
  | zero => exact step
  | succ _ ih => exact .lam ih

-- Registration and the actual input occurrence determine a demand
-- independently of how the caller's annotation was certified.
theorem demand_at {s g dag n raw op t m u fs} (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (route : Demand.Route s g fs)
    (path : Demand.Path raw fs t) (expanded : g.expand 256 g.root = some (closeLams n raw))
    (visit : op.Exposes t m u) :
    Demanded s g op (closeLams n (Demand.plug fs m)) (closeLams n (Demand.plug fs u)) := by
  have exactCall := Operator.fire_iff.mpr visit.principal
  rw [Operator.fire_eq] at exactCall
  obtain ⟨decl,entry⟩ := Operator.registration graph reg
  obtain ⟨exact,step⟩ := converted_forward entry exactCall
  have owned : op.owner ∈ selected s g := by
    cases op with
    | simple i d =>
      exact ordinary_used graph reg.2 reg.1 (by rw [(s.history.slots _ reg.2).caseAt]; rfl)
    | projected _ _ => exact projected_used graph reg.2.1
  exact ⟨reg,owned,decl,n,fs,_,t,m,u,exact,route,path,expanded,rfl,rfl,visit,
    close_forward (.trans (path.forward _) (Demand.map_forward (visit.forward _) fs)) n,
    checked_conversion op.owner.valid_products exactCall,(Demand.reduction step fs).close n⟩

theorem linked_demand {source dag tape record}
    (link : EventProof.linkText dag source tape record = true) :
    ∃ s g j, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧
      ∀ reached rhs, g.demandStep s = some (reached,rhs) ↔ j.payload.isEmpty = false ∧
        ∃ op, Demanded s g op reached rhs ∧ TypedReduct g j reached ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,bytes,_,_,valid⟩ := EventProof.linked_manifest link
  refine ⟨s,g,j,src,graph,built,valid,?_⟩
  intro reached rhs
  rw [Graph.demandStep_iff graph]
  constructor
  case mpr =>
    rintro ⟨_,op,⟨reg,_,_,n,fs,raw,t,m,u,_,route,path,exp,rfl,rfl,visit,_⟩,_⟩
    exact ⟨n,_,_,_,exp,rfl,rfl,op,fs,t,m,u,reg,route,path,rfl,rfl,visit⟩
  rintro ⟨n,_,_,_,expanded,rfl,rfl,op,fs,t,m,u,reg,route,path,rfl,rfl,visit⟩
  have seen := demand_at graph reg route path expanded visit
  have owned := seen.2.1
  have payload : j.payload.isEmpty = false := by
    cases empty : j.payload.isEmpty with
    | false => rfl
    | true => rw [(manifest_empty bytes).mp empty] at owned; contradiction
  exact ⟨payload,op,seen,
    preserve_visit graph built valid reg expanded path visit.visit.1,
    preserve_visit graph built valid reg expanded path visit.visit.2⟩

-- The two observed graphs identify the exact terms by expansion. The
-- only event opening is the one for the original input.
theorem observed_demand {source dag reached after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesDemand source dag reached after = true) :
    ∃ s g j q r op mid rhs, header source = some s ∧
      readGraph s dag = some g ∧ EventProof.interpret s dag = some j ∧ j.valid ∧
      readGraph s reached = some q ∧ q.expand 256 q.root = some mid ∧
      readGraph s after = some r ∧ r.expand 256 r.root = some rhs ∧
      Demanded s g op mid rhs ∧ TypedReduct g j mid ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,valid,checked⟩ := linked_demand link
  simp [observesDemand,src,graph,Option.bind_eq_some_iff] at seen
  obtain ⟨q,entry,mid,actual,r,result,rhs,afterOK,fired⟩ := seen
  obtain ⟨_,op,step,typed,out⟩ := (checked mid rhs).mp fired
  exact ⟨s,g,j,q,r,op,mid,rhs,src,graph,built,valid,entry,actual,result,afterOK,step,typed,out⟩

#print axioms projected_prior
#print axioms projected_registration
#print axioms Demanded.composed
#print axioms linked_demand
#print axioms observed_demand
end No.EventText
