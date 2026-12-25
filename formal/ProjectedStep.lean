import CaseDemand
import CaseMotive

/- The declaration graph carries a dependent case or induction product. Its
   slot in the extended context is distinct from the ordinary case slot.
   Reduce only a saturated call at the operator actually being demanded. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

def Projection.fire (p : Projection) (lhs : Raw) :=
  stepBy (List.map indexKey) p.owner.family p.mode (objectKey p.slot) lhs

theorem Demand.projected_occurs {p lhs rhs} (done : Projection.fire p lhs = some rhs)
    (fs : List Demand) (n : Nat) :
    Ref.global (objectKey p.slot) ∈ refs n (Demand.plug fs lhs) :=
  Demand.step_occurs done fs n

-- The converted declaration retains the subject in the motive, even
-- though the indexed event model uses its subject-independent projection.
def ProjectedAt (s : Header) (g : Graph) (p : Projection) (rhs : Raw)
    (fuel := 256) (k := g.root) : Prop :=
  (∃ j, g.projection j = some p ∧ g.code j = some (.global p.slot)) ∧
  p.owner ∈ s.data ∧
  (s.objects ++ s.extra g)[p.slot]? = some (p.owner.operatorName p.mode,p.form) ∧
  ∃ (i : Nat) (name : String) (ty : Form) (motive hnd : Raw) (xs is : List Raw) (method : Raw),
    let d := p.owner
    let c := (objectKey (d.first+i),ty.dataRaw)
    let subject := apps (.atom c.1) xs
    let branch := arm p.mode d.family.id d.family.indices.length
    let redex := apps (.atom (objectKey p.slot)) ([motive] ++ is ++ [subject,hnd])
    g.expand fuel k = some redex ∧
    is.length = d.params.length ∧
    is.map indexKey = (indicesAt c xs).map indexKey ∧
    Converted d.family (generated d.family) p.mode (objectKey p.slot) redex rhs ∧
    (∃ con, g.code con = some (.global (d.first+i))) ∧
    d.ctors[i]? = some (name,ty) ∧ s.objects[d.first+i]? = some (name,ty) ∧
    xs.length = (telescope ty.dataRaw).1.length ∧
    Eliminators.project hnd i (d.family.ctors.map branch) = some (method,branch c) ∧
    rhs = apps method (arguments p.mode d.family.id (objectKey p.slot) c motive hnd xs)

theorem Graph.projected_at_node {h dag g j p fuel k lhs rhs}
    (graph : readGraph h dag = some g) (hit : g.projection j = some p)
    (got : g.expand fuel k = some lhs)
    (done : p.fire lhs = some rhs) : ProjectedAt h g p rhs fuel k := by
  obtain ⟨code,mem,_,entry⟩ := read_projection graph hit
  rw [Projection.fire] at done
  have cert := checked_conversion p.owner.valid_products done
  obtain ⟨i,c,motive,hnd,xs,method,is,slot,arity,rfl,count,same,_,selected,out,_⟩ :=
    checked_conversion p.owner.valid_products done
  obtain ⟨name,ty,row,rfl⟩ := actual_slot slot
  refine ⟨⟨j,hit,code⟩,mem,entry,i,name,ty,motive,hnd,xs,is,method,
    got,count.trans p.owner.indexCount,same,cert,?_,row,
    (h.history.slots _ mem).ctorAt row,arity,selected,out⟩
  · apply Graph.origin (d:=0) got
    rw [refs_apps]
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨apps (.atom (objectKey (p.owner.first+i))) xs,by simp,?_⟩
    rw [refs_apps]
    exact List.mem_append_left _ (by simp [refs])

#print axioms Demand.projected_occurs
#print axioms Graph.projected_at_node
end No.EventText
