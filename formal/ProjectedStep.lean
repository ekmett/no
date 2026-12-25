import CaseDemand
import CaseMotive

/- The declaration graph carries a full dependent case product. Its
   slot in the extended context is distinct from the ordinary case slot.
   Reduce only a saturated call at the operator actually being demanded. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

def Projection.fire (p : Projection) (lhs : Raw) :=
  stepBy (List.map indexKey) p.owner.family .dependent (objectKey p.slot) lhs

theorem Demand.projected_occurs {p lhs rhs} (done : Projection.fire p lhs = some rhs)
    (fs : List Demand) (n : Nat) :
    Ref.global (objectKey p.slot) ∈ refs n (Demand.plug fs lhs) :=
  Demand.step_occurs done fs n

-- The converted declaration retains the subject in the motive, even
-- though the indexed event model uses its subject-independent projection.
def ProjectedAt (s : Header) (g : Graph) (p : Projection) (rhs : Raw)
    (fuel := 256) (k := g.root) : Prop :=
  (∃ j, g.projection j = some p ∧ g.code j = some (.global p.slot)) ∧
  p.mode = .dependent ∧ p.owner ∈ s.data ∧
  (s.objects ++ s.extra g)[p.slot]? = some (p.owner.operatorName p.mode,p.form) ∧
  ∃ (i : Nat) (name : String) (ty : Form) (motive hnd : Raw) (xs is : List Raw) (method : Raw),
    let d := p.owner
    let c := (objectKey (d.first+i),ty.dataRaw)
    let subject := apps (.atom c.1) xs
    let branch := arm .dependent d.family.id d.family.indices.length
    let redex := apps (.atom (objectKey p.slot)) ([motive] ++ is ++ [subject,hnd])
    g.expand fuel k = some redex ∧
    is.length = d.params.length ∧
    is.map indexKey = (indicesAt c xs).map indexKey ∧
    Converted d.family (generated d.family) .dependent (objectKey p.slot) redex rhs ∧
    (∃ con, g.code con = some (.global (d.first+i))) ∧
    d.ctors[i]? = some (name,ty) ∧ s.objects[d.first+i]? = some (name,ty) ∧
    xs.length = (telescope ty.dataRaw).1.length ∧
    Eliminators.project hnd i (d.family.ctors.map branch) = some (method,branch c) ∧
    rhs = apps method xs

theorem Graph.projected_at_node {h dag g j p fuel k lhs rhs}
    (graph : readGraph h dag = some g) (hit : g.projection j = some p)
    (mode : p.mode = .dependent) (got : g.expand fuel k = some lhs)
    (done : p.fire lhs = some rhs) : ProjectedAt h g p rhs fuel k := by
  obtain ⟨code,mem,_,entry⟩ := read_projection graph hit
  have cert := checked_conversion p.owner.valid_products done
  obtain ⟨i,c,motive,hnd,xs,method,is,slot,arity,rfl,count,same,_,selected,out,_⟩ :=
    checked_conversion p.owner.valid_products done
  obtain ⟨name,ty,row,rfl⟩ := actual_slot slot
  refine ⟨⟨j,hit,code⟩,mode,mem,entry,i,name,ty,motive,hnd,xs,is,method,
    got,count.trans p.owner.indexCount,same,cert,?_,row,
    (h.history.slots _ mem).ctorAt row,arity,selected,?_⟩
  · apply Graph.origin (d:=0) got
    rw [refs_apps]
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨apps (.atom (objectKey (p.owner.first+i))) xs,by simp,?_⟩
    rw [refs_apps]
    exact List.mem_append_left _ (by simp [refs])
  · have noChildren (f c) : children .dependent f c = [] := simple_children f c
    simpa [arguments,noChildren] using out

-- Follow exactly the graph edges that can expose an operator. A
-- lambda is transparent only in the initial abstraction prefix.
def Graph.demandHead (g : Graph) : Nat → Nat → Bool → Option (Nat × Nat)
  | 0,_,_ => none
  | n+1,k,outer =>
    match g.code k with
    | some (.global slot) => some (k,slot)
    | some (.lam b) => if outer then g.demandHead n b true else none
    | some (.app f _) | some (.proj _ f) | some (.cases f _ _) => g.demandHead n f false
    | _ => none

def Graph.projectedStep (g : Graph) : Option Raw := do
  let (j,slot) ← g.demandHead 256 g.root true
  let p ← g.projection j
  guard (p.slot = slot ∧ p.mode = .dependent)
  let lhs ← g.expand 256 g.root
  let reduce := fun t => Demand.atArity (p.owner.params.length+3) p.fire (Demand.path t [])
  underLams reduce lhs

theorem Graph.projectedStep_some {g : Graph} {rhs} (ok : g.projectedStep = some rhs) :
    ∃ j, ∃ p : Projection, ∃ n fs t u, g.demandHead 256 g.root true = some (j,p.slot) ∧
      g.projection j = some p ∧ p.mode = .dependent ∧
      g.expand 256 g.root = some (closeLams n (Demand.plug fs t)) ∧
      rhs = closeLams n (Demand.plug fs u) ∧ p.fire t = some u := by
  simp [projectedStep,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨j,_,head,p,hit,⟨rfl,mode⟩,_,exp,found⟩ := ok
  obtain ⟨n,_,_,rfl,rfl,done⟩ := underLams_some found
  obtain ⟨fs,t,u,rfl,rfl,reduced⟩ := Demand.atArity_some done
  exact ⟨j,p,n,fs,t,u,head,hit,mode,exp,rfl,reduced⟩

theorem Graph.projectedStep_wrong_slot {g : Graph} {j slot p}
    (head : g.demandHead 256 g.root true = some (j,slot))
    (hit : g.projection j = some p) (wrong : p.slot ≠ slot) : g.projectedStep = none := by
  simp [projectedStep,head,hit,guard,wrong]

#print axioms Demand.projected_occurs
#print axioms Graph.projected_at_node
#print axioms Graph.projectedStep_some
#print axioms Graph.projectedStep_wrong_slot
end No.EventText
