import ClassCheck
import ClassMeaning
import DefinitionChain

/- Interpret the same declaration slots the reader used, including
   every reached method and every full, canonical dictionary. The
   unpacker uses its single-constructor law at a type argument. -/
namespace No.EventText.Classes
open Index IndexEvents IndexPositive

variable {r : Registration} {g : Graph} {s : Statement} {sites : List BodySite}

-- A given carrier determines one declaration across distinct methods
-- and at arbitrary depths in the same caller.
theorem Selected.unique {i j m n c x y : Nat}
    (left : Selected r i m c x) (right : Selected r j n c y) :
    x - i = y - j := by
  obtain ⟨a,first,rfl⟩ := Option.map_eq_some_iff.mp left.2
  obtain ⟨b,second,rfl⟩ := Option.map_eq_some_iff.mp right.2
  obtain rfl := Option.some.inj (first.symm.trans second)
  simp

theorem Selected.registered {n m c d : Nat} (hit : Selected r n m c d) :
    ∃ j e, (c,j,e) ∈ r.instances ∧ d = n + j := by
  obtain ⟨⟨j,e⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit.2
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp found
  exact ⟨j,e,by simp [rows],rfl⟩

theorem Checked.declared (c : Checked r s sites) {e} (mem : e ∈ (r.reached sites).entries) :
    ∃ k ∈ sites, Nonempty (Body s e k) := by
  have len : (r.reached sites).entries.length = (DefinitionChain.ordered sites).length := by
    simpa [DefinitionChain.ordered] using c.count
  rw [← List.map_fst_zip (Nat.le_of_eq len)] at mem
  obtain ⟨⟨_,k⟩,hit,rfl⟩ := List.mem_map.mp mem
  refine ⟨k,?_,c.bodies _ hit⟩
  have h := List.mem_map_of_mem (f:=Prod.snd) hit
  rw [List.map_snd_zip (Nat.le_of_eq len.symm)] at h
  exact (List.mergeSort_perm sites _).mem_iff.mp h

-- Reordering the live entries never permits an omitted declaration
-- to escape the source check. There is a typed body at every slot.
theorem Checked.definition (c : Checked r s sites) {e} (mem : e ∈ r.entries) :
    ∃ g i, Nonempty (Definition s e g i) := by
  by_cases live : e ∈ (r.reached sites).entries
  · obtain ⟨k,_,⟨b⟩⟩ := c.declared live
    exact ⟨s.graph,k.body,⟨b.toDefinition⟩⟩
  have missed : e ∈ r.omitted sites := by
    rcases List.mem_append.mp mem with earlier | later
    · exact False.elim (live (List.mem_append_left _ earlier))
    obtain ⟨d,hit,rfl⟩ := List.mem_map.mp later
    apply List.mem_filterMap.mpr
    refine ⟨d,hit,?_⟩
    split
    · rename_i present
      exact False.elim (live (List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨hit,present⟩))))
    · rfl
  obtain ⟨b⟩ := c.others e missed
  exact ⟨b.graph,b.graph.root,⟨b.checked⟩⟩

theorem View.meaning (c : View r g sites) (v R ρ δ μ) :
    Meaning r.header v R ρ c.state.goal δ μ := by
  apply (Index.verifiedIn c.checked.verified).1
  apply valid_with_bodies c.profile
  intro j a sourceSlot slot external
  have lower : r.unpack ≤ j :=
    Nat.le_of_not_gt fun early => external (generated_before c.checked.leading early)
  by_cases atUnpack : j = r.unpack
  · subst j
    exact .inr (unpack_meaning c.profile slot c.unpack v R ρ δ μ)
  have mem : j ∈ r.entries.map Prod.fst := by
    rw [c.checked.order, List.mem_range']
    have size := c.checked.extent
    exact ⟨j - (r.unpack+1),by omega,by simp; omega⟩
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,⟨b⟩⟩ := c.checked.definition found
  obtain rfl : a = normal b.target := Option.some.inj (slot.symm.trans (by
    simp [Statement.globals,b.declared]))
  exact .inl ⟨_,b.verified⟩

#print axioms Checked.definition
#print axioms View.meaning

structure Certificate (src dag : String) where
  input : Probe
  names : List String
  registration : Registration
  graph : Graph
  sites : List BodySite
  source : read src = some input
  selection : selected dag = some names
  registered : lower input names = some registration
  decoded : readGraph registration dag = some (graph,sites)
  verified : View registration graph sites
  ordered : ∃ fields dicts, Lowered input names registration fields dicts
  privateRows : Generated registration dag graph

variable {src dag : String} {t : Ty}

theorem certificate (ok : check src dag = some t) :
    ∃ c : Certificate src dag, c.verified.state.goal = t := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨p,source,n,projection,r,registered,⟨g,sites⟩,graph,c,valid,rfl⟩ := ok
  exact ⟨⟨p,n,r,g,sites,source,projection,registered,graph,c,
    lowered registered,generated graph⟩,rfl⟩

private theorem origin {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {b : β}
    (ok : xs.mapM f = some ys) (hit : b ∈ ys) : ∃ a ∈ xs, f a = some b := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨y,first,_,rest,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨x,List.mem_cons_self,first⟩
    obtain ⟨a,mem,h⟩ := ih rest later
    exact ⟨a,List.mem_cons_of_mem _ mem,h⟩

-- The getter uses the class position even when earlier accessors were
-- absent from the graph. The evidence in the caller selects the body
-- of the equation at that position in the matching source instance.
theorem Certificate.dispatch (c : Certificate src dag) {n m key d}
    (hit : Selected (c.registration.reached c.sites) n m key d) :
    ∃ i method inst f field payload,
      c.input.methods[i]? = some method ∧
      method.1 ∈ c.names ∧ inst ∈ c.input.instances ∧
      c.input.header.atoms[key]? = some inst.carrier ∧ inst.fields[i]? = some f ∧
      fieldBody (c.input.header.objects.map Prod.fst)
        (c.input.header.objects.map Prod.snd).toArray method f = some field ∧
      (∃ site ∈ c.sites, Nonempty (Body c.verified.state
        (m-n,getter c.registration.unpack c.input.methods.length i) site)) ∧
      (∃ site ∈ c.sites, Nonempty (Body c.verified.state
        (d-n,.app (.app (.atom (objectKey c.input.header.objects.length))
          (Form.atom key).dataRaw) payload) site)) ∧
      ∀ p : Eliminators.Prefix, Eliminators.Forward p (project c.input.methods.length i payload) field := by
  obtain ⟨_,_,reg⟩ := c.ordered
  obtain ⟨j,t,stored,rfl⟩ := hit.registered
  obtain ⟨⟨k,u⟩,method,rfl⟩ := hit.1
  have getterSite := c.verified.checked.declared (List.mem_append_left _ method)
  have instanceSite := c.verified.checked.declared
    (List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.snd) stored))
  change (k,u) ∈ c.registration.methods at method
  have registered : (key,j,t) ∈ c.registration.instances := (List.mem_filter.mp stored).1
  rw [reg.getters] at method
  obtain ⟨⟨entry,slot⟩,atGetter,eq⟩ := List.mem_map.mp method
  obtain ⟨name,ty,i,read,selected,rfl⟩ := accessor_iff.mp (List.fst_mem_of_mem_zipIdx atGetter)
  cases eq
  rw [reg.terms] at registered
  obtain ⟨⟨⟨carrier,e⟩,pos⟩,atInstance,eq⟩ := List.mem_map.mp registered
  cases eq
  obtain ⟨inst,mem,decl⟩ := origin reg.instances (List.fst_mem_of_mem_zipIdx atInstance)
  obtain ⟨same,_,f,field,payload,chosen,body,built,reduce⟩ := dictionary_method decl read
  refine ⟨i,(name,ty),inst,f,field,payload,read,selected,mem,same,chosen,body,?_,?_,reduce⟩
  · simpa using getterSite
  · simpa [built] using instanceSite

#print axioms Certificate.dispatch

theorem checked (ok : check src dag = some t) :
    ∃ c : Certificate src dag, c.verified.state.goal = t ∧
      Coherent (c.registration.reached c.sites) 0 c.verified.checked.caller.term ∧
      Usage.run c.verified.checked.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning c.registration.header v R ρ t δ μ) ∧
      blocked c.registration.header t = false := by
  obtain ⟨c,rfl⟩ := certificate ok
  refine ⟨c,rfl,c.verified.checked.canonical,
    (Index.verifiedIn c.verified.checked.verified).2,c.verified.meaning,?_⟩
  exact Bool.eq_false_iff.mpr fun bad => no_blocked bad
    (c.verified.meaning (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives)

#print axioms checked
end No.EventText.Classes

namespace No.EventText.Closed
open Index IndexPositive
variable {path text dag : String} {t : Ty}

-- Both branches certify the header, the goal and the usage flow of the
-- actual evidence. The class certificate also exposes source registration
-- and the exact generated eliminator and unpacking rows.
inductive Accepted (src dag : String) : Header → Ty → Usage.Flow → Prop where
  | definitions (c : DefinitionChain.Certificate src dag) :
      Accepted src dag c.header c.state.goal c.caller.flow
  | classes (c : Classes.Certificate src dag) :
      Accepted src dag c.registration.header c.verified.state.goal c.verified.checked.caller.flow

theorem sound (accepted : file path text dag = some t) :
    ∃ src h flow, Literate.source path text = .ok src ∧
      Accepted src dag h t flow ∧ Usage.run flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning h v R ρ t δ μ) ∧ blocked h t = false := by
  obtain ⟨src,got,choice⟩ := file_iff.mp accepted
  rcases choice with ordinary | ⟨_,classes⟩
  · obtain ⟨c,rfl,used,meaning,clear⟩ := DefinitionChain.checked ordinary
    exact ⟨src,_,_,got,.definitions c,used,meaning,clear⟩
  · obtain ⟨c,rfl,_,used,meaning,clear⟩ := Classes.checked classes
    exact ⟨src,_,_,got,.classes c,used,meaning,clear⟩

theorem reject_void : file path text dag ≠ some (.allTy (.tvar 0)) := by
  intro ok
  obtain ⟨_,_,_,_,_,_,meaning,_⟩ := sound ok
  exact meaning (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives False

#print axioms sound
#print axioms reject_void
end No.EventText.Closed
