import CaseReduct

/- A case below a prefix of lambdas keeps every operand in its original
   scope. A second opening can independently certify the output graph. -/
namespace No.EventText
open Eliminators Usage
open Explicit (Raw)

def observesUnder := observesBy (fun s => underLams s.fireCase)

-- The same number of outer binders occurs on both graphs. Inside them
-- the registered case selects its exact operands and branch. Lifting
-- the conversion and directed reduction preserves those binders.
def CaseUnder (s : Header) (g r : Graph) (d : DataBlock) : Prop :=
  d ∈ selected s g ∧ ∃ n t u exact,
    g.expand 256 g.root = some (closeLams n t) ∧
    r.expand 256 r.root = some (closeLams n u) ∧
    d.fire t = some u ∧
    Converted d.family (generated d.family) .simple (objectKey d.caseSlot) t u ∧
    CaseReduction (installed s.data) (closeLams n t) (closeLams n exact) (closeLams n u)

private theorem head_under {t : Raw} {slot} (hit : (spine t).1 = .atom (objectKey slot))
    (n depth : Nat) : Ref.global (objectKey slot) ∈ refs depth (closeLams n t) := by
  induction n generalizing depth with
  | zero => exact CaseFlow.head_ref hit depth
  | succ _ ih => exact ih (depth+1)

theorem observed_under {source dag after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesUnder source dag after = true) :
    ∃ s g j r d, header source = some s ∧
      readGraph s dag = some g ∧ EventProof.interpret s dag = some j ∧ j.valid ∧
      readGraph s after = some r ∧ j.payload.isEmpty = false ∧ CaseUnder s g r d := by
  obtain ⟨s,g,j,src,graph,built,_,_,reachable,valid⟩ := EventProof.linked_manifest link
  simp [observesUnder,observesBy,src,graph,Option.bind_eq_some_iff] at seen
  obtain ⟨r,result,y,afterOK,x,beforeOK,fired⟩ := seen
  obtain ⟨n,t,u,rfl,rfl,found⟩ := underLams_some fired
  obtain ⟨d,hit,done⟩ := Option.bind_eq_some_iff.mp found
  have mem := List.mem_of_find?_eq_some hit
  have key : (spine t).1 = .atom (objectKey d.caseSlot) := by
    simpa using List.find?_some hit
  obtain ⟨op,atOp⟩ := Graph.origin beforeOK (head_under key n 0)
  obtain ⟨sel,_,_,_,_,payload⟩ := reachable d mem op _ atOp
    (by rw [(s.history.slots d mem).caseAt]; rfl)
  obtain ⟨e,step⟩ := converted_forward (case_present s.history.order mem) done
  exact ⟨s,g,j,r,d,src,graph,built,valid,result,payload,sel,n,t,u,e,beforeOK,afterOK,
    done,checked_conversion d.valid_products done,step.close n⟩

-- Both openings use the same header and hence agree on the goal.
theorem linked_under {source dag after tape record output rows}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesUnder source dag after = true)
    (checked : EventProof.linkText after source output rows = true) :
    ∃ s g j r k d, header source = some s ∧
      readGraph s dag = some g ∧ EventProof.interpret s dag = some j ∧ j.valid ∧
      readGraph s after = some r ∧ EventProof.interpret s after = some k ∧ k.valid ∧
      CaseUnder s g r d ∧ run k.flow = run j.flow := by
  obtain ⟨s,g,j,r,d,src,graph,built,valid,result,_,step⟩ := observed_under link seen
  obtain ⟨s',k,_,src',parsed,_,_,_,ok⟩ := EventProof.text_evidence checked
  obtain rfl := Option.some.inj (src.symm.trans src')
  have beforeUsed := (CaseFlow.root graph built valid).2
  have afterUsed := (CaseFlow.root result parsed ok).2
  exact ⟨s,g,j,r,k,d,src,graph,built,valid,result,parsed,ok,step,
    Footprint.Uses.run_eq ((Footprint.exhausts 0 _).mp afterUsed)
      ((Footprint.exhausts 0 _).mp beforeUsed)⟩

#print axioms observed_under
#print axioms linked_under
end No.EventText
