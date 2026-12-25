import ProjectedStep
import CaseOpen

/- A dependent step is anchored to the projected operator reached by
   the input graph. Its motive can mention the natural indices but not
   the erased subject. A second graph only identifies the output term. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

def observesProjected (source dag after : String) : Bool :=
  (do
    let s ← header source
    let g ← readGraph s dag
    let r ← readGraph s after
    let rhs ← r.expand 256 r.root
    return decide (g.projectedStep = some rhs)) == some true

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

def ProjectedUnder (s : Header) (g : Graph) (p : Projection) (rhs : Raw) : Prop :=
  (∃ j, g.demandHead 256 g.root true = some (j,p.slot) ∧
    g.projection j = some p ∧ g.code j = some (.global p.slot)) ∧
  p.mode = .dependent ∧ p.owner ∈ selected s g ∧
  s.objects.length ≤ p.slot ∧
  (s.objects ++ s.extra g)[p.slot]? = some (p.owner.operatorName p.mode,p.form) ∧
  p.raw = generated p.owner.family .dependent ∧ eraseSubject p.raw = some p.form.dataRaw ∧
  ∃ n fs t u exact, g.expand 256 g.root = some (closeLams n (Demand.plug fs t)) ∧
    rhs = closeLams n (Demand.plug fs u) ∧ p.fire t = some u ∧
    Converted p.owner.family (generated p.owner.family) .dependent (objectKey p.slot) t u ∧
    CaseReduction (projectedPrefix s p) (closeLams n (Demand.plug fs t))
      (closeLams n (Demand.plug fs exact)) rhs

theorem linked_projected {source dag tape record}
    (link : EventProof.linkText dag source tape record = true) :
    ∃ s g j, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧
      ∀ rhs, g.projectedStep = some rhs → j.payload.isEmpty = false ∧
        ∃ p, ProjectedUnder s g p rhs ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,bytes,_,_,valid⟩ := EventProof.linked_manifest link
  refine ⟨s,g,j,src,graph,built,valid,?_⟩
  intro rhs result
  obtain ⟨i,p,n,fs,t,u,head,hit,mode,expanded,rfl,done⟩ := Graph.projectedStep_some result
  obtain ⟨code,_,bound,entry⟩ := read_projection graph hit
  have owned := projected_used graph hit
  have payload : j.payload.isEmpty = false := by
    cases empty : j.payload.isEmpty with
    | false => rfl
    | true => rw [(manifest_empty bytes).mp empty] at owned; contradiction
  have registered := (projected_registration graph hit).2
  rw [mode] at registered
  obtain ⟨exact,step⟩ := converted_forward registered done
  refine ⟨payload,p,?_,typed_projected graph built valid hit mode expanded done⟩
  refine ⟨⟨i,head,hit,code⟩,mode,owned,bound,entry,mode ▸ p.exact,?_,n,fs,t,u,exact,expanded,
    rfl,done,checked_conversion p.owner.valid_products done,(Demand.reduction step fs).close n⟩
  rw [p.exact]
  exact DataBlock.projected_raw p.checked

theorem observed_projected {source dag after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesProjected source dag after = true) :
    ∃ s g j r p rhs, header source = some s ∧
      readGraph s dag = some g ∧ EventProof.interpret s dag = some j ∧ j.valid ∧
      readGraph s after = some r ∧ r.expand 256 r.root = some rhs ∧
      ProjectedUnder s g p rhs ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,valid,checked⟩ := linked_projected link
  simp [observesProjected,src,graph,Option.bind_eq_some_iff] at seen
  obtain ⟨r,result,rhs,afterOK,fired⟩ := seen
  obtain ⟨_,p,step,typed⟩ := checked rhs fired
  exact ⟨s,g,j,r,p,rhs,src,graph,built,valid,result,afterOK,step,typed⟩

#print axioms projected_prior
#print axioms projected_registration
#print axioms linked_projected
#print axioms observed_projected
end No.EventText
