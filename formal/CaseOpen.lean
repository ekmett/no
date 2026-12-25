import CaseReduct

/- A case below a prefix of lambdas keeps every operand in its original
   scope. Only the input needs a proof. A separate evaluator graph can
   then identify the certified result by expansion alone. -/
namespace No.EventText
open Eliminators Usage
open Explicit (Raw)

def Graph.stepUnder (g : Graph) (s : Header) :=
  (g.expand 256 g.root).bind (underLams s.demandCase)

def observesUnder := observesBy (fun s => underLams s.demandCase)

-- The lambda prefix specifies the body being inspected. Inside that
-- body only eliminations demanding the head lead to the registered case.
-- The same frames and sibling terms surround both sides of the step.
def CaseUnder (s : Header) (g : Graph) (d : DataBlock) (rhs : Raw) : Prop :=
  d ∈ selected s g ∧ ∃ n fs t u exact,
    g.expand 256 g.root = some (closeLams n (Demand.plug fs t)) ∧
    rhs = closeLams n (Demand.plug fs u) ∧ d.fire t = some u ∧
    Converted d.family (generated d.family) .simple (objectKey d.caseSlot) t u ∧
    CaseReduction (installed s.data) (closeLams n (Demand.plug fs t)) (closeLams n (Demand.plug fs exact)) rhs

private theorem head_under {d : DataBlock} {t u} (done : d.fire t = some u)
    (fs : List Demand) (n depth : Nat) :
    Ref.global (objectKey d.caseSlot) ∈ refs depth (closeLams n (Demand.plug fs t)) := by
  induction n generalizing depth with
  | zero => exact Demand.occurs done fs depth
  | succ _ ih => exact ih (depth+1)

theorem linked_under {source dag tape record}
    (link : EventProof.linkText dag source tape record = true) :
    ∃ s g j, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧
      ∀ rhs, g.stepUnder s = some rhs → j.payload.isEmpty = false ∧
        ∃ d, CaseUnder s g d rhs ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,_,_,reachable,valid⟩ := EventProof.linked_manifest link
  refine ⟨s,g,j,src,graph,built,valid,?_⟩
  intro rhs result
  obtain ⟨_,beforeOK,fired⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨n,_,_,rfl,rfl,found⟩ := underLams_some fired
  obtain ⟨d,mem,fs,t,u,_,rfl,rfl,done⟩ := Header.demanded_iff.mp found
  obtain ⟨op,atOp⟩ := Graph.origin beforeOK (head_under done fs n 0)
  obtain ⟨sel,_,_,_,_,payload⟩ := reachable d mem op _ atOp
    (by rw [(s.history.slots d mem).caseAt]; rfl)
  obtain ⟨e,step⟩ := converted_forward (case_present s.history.order mem) done
  exact ⟨payload,d,⟨sel,n,fs,t,u,e,beforeOK,rfl,done,
    checked_conversion d.valid_products done,(Demand.reduction step fs).close n⟩,
    typed_under graph built valid mem beforeOK done⟩

theorem observed_under {source dag after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesUnder source dag after = true) :
    ∃ s g j r d rhs, header source = some s ∧
      readGraph s dag = some g ∧ EventProof.interpret s dag = some j ∧ j.valid ∧
      readGraph s after = some r ∧ r.expand 256 r.root = some rhs ∧
      CaseUnder s g d rhs ∧ TypedReduct g j rhs := by
  obtain ⟨s,g,j,src,graph,built,valid,checked⟩ := linked_under link
  simp [observesUnder,observesBy,src,graph,Option.bind_eq_some_iff] at seen
  obtain ⟨r,result,y,afterOK,x,beforeOK,fired⟩ := seen
  obtain ⟨_,d,step,typed⟩ := checked y (Option.bind_eq_some_iff.mpr ⟨_,beforeOK,fired⟩)
  exact ⟨s,g,j,r,d,y,src,graph,built,valid,result,afterOK,step,typed⟩

-- A separately linked output provides an independent check at the same
-- source goal. Its root resource run agrees with the input's on all budgets.
theorem compared_under {source dag after tape record output rows}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesUnder source dag after = true)
    (checked : EventProof.linkText after source output rows = true) :
    ∃ s g j r k d rhs, header source = some s ∧
      readGraph s dag = some g ∧ EventProof.interpret s dag = some j ∧ j.valid ∧
      readGraph s after = some r ∧ EventProof.interpret s after = some k ∧ k.valid ∧
      r.expand 256 r.root = some rhs ∧ CaseUnder s g d rhs ∧
      TypedReduct g j rhs ∧ run k.flow = run j.flow := by
  obtain ⟨s,g,j,r,d,rhs,src,graph,built,valid,result,exp,step,typed⟩ := observed_under link seen
  obtain ⟨s',k,_,src',parsed,_,_,_,ok⟩ := EventProof.text_evidence checked
  obtain rfl := Option.some.inj (src.symm.trans src')
  have beforeUsed := (CaseFlow.root graph built valid).2
  have afterUsed := (CaseFlow.root result parsed ok).2
  exact ⟨s,g,j,r,k,d,rhs,src,graph,built,valid,result,parsed,ok,exp,step,typed,
    Footprint.Uses.run_eq ((Footprint.exhausts 0 _).mp afterUsed)
      ((Footprint.exhausts 0 _).mp beforeUsed)⟩

#print axioms linked_under
#print axioms observed_under
#print axioms compared_under
end No.EventText
