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
theorem Selects.unique {as bs} {i j m n c x y : Nat}
    (left : Selects r as i m c x) (right : Selects r bs j n c y) :
    x - i = y - j := by
  obtain ⟨a,first,rfl⟩ := Option.map_eq_some_iff.mp left.2
  obtain ⟨b,second,rfl⟩ := Option.map_eq_some_iff.mp right.2
  obtain rfl := Option.some.inj (first.symm.trans second)
  simp

theorem Selects.registered {targets} {n m c d : Nat} (hit : Selects r targets n m c d) :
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
    refine List.mem_filter.mpr ⟨mem,?_⟩
    by_cases keep : (Std.HashSet.ofList (sites.map BodySite.slot)).contains e.1
    case neg => simp [keep]
    apply False.elim
    apply live
    have same : (r.reached sites).entries =
        r.entries.filter (fun e => (Std.HashSet.ofList (sites.map BodySite.slot)).contains e.1) := by
      simp [Registration.reached,Registration.entries,List.filter_append,List.filter_map,Function.comp_def]
    rw [same]
    exact List.mem_filter.mpr ⟨mem,keep⟩
  obtain ⟨b⟩ := c.others e missed
  exact ⟨b.graph,b.graph.root,⟨b.checked⟩⟩

-- A checked declaration table suffices for validity, independently of
-- how its entries were indexed and whether a caller has been supplied.
theorem Layout.valid (c : Layout r) (profile : IndexEvents.model r.header g = some s)
    (unpack : validUnpack r.header r.block r.unpack)
    (definitions : ∀ e ∈ r.entries, ∃ graph i, Nonempty (Definition s e graph i)) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation r.header v R)) (families (interpretation r.header v R))
      ρ s.globals δ μ := by
  apply valid_with_bodies profile
  intro j a sourceSlot slot external
  have lower : r.unpack ≤ j :=
    Nat.le_of_not_gt fun early => external (generated_before c.leading early)
  by_cases atUnpack : j = r.unpack
  · subst j
    exact .inr (unpack_meaning profile slot unpack v R ρ δ μ)
  have mem : j ∈ r.entries.map Prod.fst := by
    rw [c.order, List.mem_range']
    have size := c.extent
    exact ⟨j - (r.unpack+1),by omega,by simp; omega⟩
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,⟨b⟩⟩ := definitions e found
  obtain rfl : a = normal b.target := Option.some.inj (slot.symm.trans (by
    simp [Statement.globals,b.declared]))
  exact .inl ⟨_,b.verified⟩

theorem View.meaning (c : View r g sites) (v R ρ δ μ) :
    Meaning r.header v R ρ c.state.goal δ μ := by
  apply (Index.verifiedIn c.checked.verified).1
  exact c.checked.toLayout.valid c.profile c.unpack (fun _ => c.checked.definition) v R ρ δ μ

#print axioms Layout.valid
#print axioms Checked.definition
#print axioms View.meaning

-- Both class readers check this exact probe against the supplied graph.
-- Only the single-file reader must also exhibit a successful read.
structure ProbeCertificate (dag : String) where
  input : Probe
  registration : Registration
  graph : Graph
  sites : List BodySite
  registered : lower input = some registration
  decoded : readGraph registration dag = some (graph,sites)
  verified : View registration graph sites
  ordered : ∃ fields helpers dicts, Lowered input registration fields helpers dicts
  privateRows : Generated registration dag graph sites

variable {src dag : String} {p : Probe} {t : Ty}

theorem probeCertificate (ok : checkProbe p dag = some t) :
    ∃ c : ProbeCertificate dag, c.input = p ∧ c.verified.state.goal = t := by
  simp only [checkProbe,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨r,registered,⟨g,sites⟩,graph,c,_,rfl⟩ := ok
  exact ⟨⟨p,r,g,sites,registered,graph,c,lowered registered,generated graph⟩,rfl,rfl⟩

private theorem slot {xs : List Entry} {k i e} (before after : Objects)
    (width : before.length = k) (hit : (e,i) ∈ xs.zipIdx k) :
    (before ++ (xs.map Prod.fst ++ after))[i]? = some e.1 := by
  obtain ⟨le,read⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp hit
  rw [List.getElem?_append_right (width ▸ le),width,List.getElem?_append_left]
  · simp [read]
  · simpa using (List.getElem?_eq_some_iff.mp read).choose

-- The source fixes both the declaration name and its exact definition
-- row, even when the graph reaches declarations in a different order.
private theorem Lowered.recorded {source fields helpers dicts}
    (reg : Lowered source r fields helpers dicts) {entry : Entry} {i}
    (hit : (entry,i) ∈ (accessors source r.unpack).zipIdx (r.unpack+1) ∨
      (entry,i) ∈ helpers.zipIdx (r.unpack+1+r.methods.length)) :
    r.header.objects[i]? = some entry.1 := by
  let before := source.header.objects ++ r.block.ctors ++ [(r.block.name ++ "_case",r.block.caseType),
    ("@class::unpack::" ++ source.name, unpackTy (.head source.header.families.length) fields)]
  let getters := (accessors source r.unpack).map Prod.fst
  let tail := dicts.map fun d => d.2.1
  have width : before.length = r.unpack+1 := by
    simp [before,reg.ctor,reg.unpack,reg.first]
  have eq : r.header.objects = before ++ (getters ++ (helpers.map Prod.fst ++ tail)) := by
    simp [reg.entries,before,getters,tail,declarations,List.append_assoc]
  rw [eq]
  rcases hit with getter | helper
  · exact slot before _ width getter
  · rw [← List.append_assoc]
    exact slot (before ++ getters) tail
      (by simp [getters,width,reg.getters]) helper

def ProbeCertificate.Named (c : ProbeCertificate dag) (site : BodySite) (name : String) :=
  ∃ rows, rawRows c.registration dag = some rows ∧
    ∃ kind : Nat, rows.source[site.node-1]? = some s!"def {name} {kind} {site.body-1}"

private theorem ProbeCertificate.named (c : ProbeCertificate dag)
    {site : BodySite} (mem : site ∈ c.sites) {e : String × Form}
    (head : c.registration.header.objects[site.slot]? = some e) : c.Named site e.1 := by
  obtain ⟨rows,_,_,_,_,_,_,_,_,raw,_,registered,_⟩ := c.privateRows
  obtain ⟨_,_,kind,owner,line⟩ := registered site mem
  cases Option.some.inj (head.symm.trans owner)
  exact ⟨rows,raw,kind,line⟩

private theorem ProbeCertificate.instanceBody (c : ProbeCertificate dag) {targets n m key d}
    (hit : Selects (c.registration.reached c.sites) targets n m key d) :
    ∃ inst ∈ c.input.instances, ∃ dict, dictionary c.input inst = some (key,dict) ∧
      ∃ site ∈ c.sites, Nonempty (Body c.verified.state (d-n,dict.2) site) := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  obtain ⟨j,t,stored,rfl⟩ := hit.registered
  have instanceSite := c.verified.checked.declared
    (List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.snd) stored))
  have registered : (key,j,t) ∈ c.registration.instances := (List.mem_filter.mp stored).1
  rw [reg.terms] at registered
  obtain ⟨⟨⟨carrier,e⟩,pos⟩,atInstance,eq⟩ := List.mem_map.mp registered
  cases eq
  obtain ⟨inst,mem,decl⟩ := mapped_origin reg.instances (List.fst_mem_of_mem_zipIdx atInstance)
  exact ⟨inst,mem,_,decl,by simpa using instanceSite⟩

-- A closed call uses the concrete instance for its carrier. The helper
-- is checked once at its polymorphic type. Every nested call in its
-- source and graph uses the abstract carrier and the local given.
theorem ProbeCertificate.invoke (c : ProbeCertificate dag) {n m key d}
    (hit : Called (c.registration.reached c.sites) n m key d) :
    ∃ i helper entry inst dict,
      c.input.helpers[i]? = some helper ∧
      helperEntry c.input c.registration.unpack (helper,i) = some entry ∧
      Inferred c.input c.registration.unpack (helper,i) entry ∧
      Forwarded c.registration (m-n,entry.2) ∧
      (∃ site ∈ c.sites, c.Named site helper.name ∧
        Nonempty (Body c.verified.state (m-n,entry.2) site)) ∧
      inst ∈ c.input.instances ∧ c.input.header.atoms[key]? = some inst.carrier ∧
      dictionary c.input inst = some (key,dict) ∧
      ∃ site ∈ c.sites, Nonempty (Body c.verified.state (d-n,dict.2) site) := by
  obtain ⟨inst,mem,dict,decl,present⟩ := c.instanceBody hit
  have carrier : c.input.header.atoms[key]? = some inst.carrier := by
    unfold dictionary at decl
    obtain ⟨_,index,rest⟩ := Option.bind_eq_some_iff.mp decl
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨bound,value,_⟩ := List.findIdx?_eq_some_iff_getElem.mp index
    rw [List.getElem?_eq_getElem bound,beq_iff_eq.mp value]
  obtain ⟨_,_,_,reg⟩ := c.ordered
  obtain ⟨⟨k,u⟩,method,rfl⟩ := hit.1
  obtain ⟨site,member,⟨body⟩⟩ := c.verified.checked.declared
    (List.mem_append_left _ (List.mem_append_right _ method))
  have helper : (k,u) ∈ c.registration.helpers := (List.mem_filter.mp method).1
  have given := c.verified.checked.helpers _ helper
  rw [reg.helpersAt] at helper
  obtain ⟨⟨entry,position⟩,slot,eq⟩ := List.mem_map.mp helper
  cases eq
  obtain ⟨⟨h,i⟩,idx,built⟩ := mapped_origin reg.functions (List.fst_mem_of_mem_zipIdx slot)
  have row := reg.recorded (.inr slot)
  rw [show k = site.slot from body.slot] at row
  have named := c.named member row
  obtain ⟨label,inferred⟩ := helperEntry_ok built
  rw [label] at named
  refine ⟨i,h,entry,inst,dict,List.mem_zipIdx_iff_getElem?.mp idx,built,inferred,?_,
    ⟨site,member,named,?_⟩,mem,carrier,decl,present⟩
  · simpa using given
  · simpa using Nonempty.intro body

#print axioms ProbeCertificate.invoke

-- The getter uses the class position even when earlier accessors were
-- absent from the graph. The evidence in the caller selects the body
-- of the equation at that position in the matching source instance.
theorem ProbeCertificate.dispatch (c : ProbeCertificate dag) {n m key d}
    (hit : Selected (c.registration.reached c.sites) n m key d) :
    ∃ i method inst f field payload,
      c.input.methods[i]? = some method ∧
      inst ∈ c.input.instances ∧
      c.input.header.atoms[key]? = some inst.carrier ∧ inst.fields[i]? = some f ∧
      fieldBody c.input.header key method f = some field ∧
      (∀ body, f.caseBody = some body →
        Case.Correct c.input.header key method.2 f.args body field) ∧
      (∃ site ∈ c.sites, c.Named site method.1 ∧ Nonempty (Body c.verified.state
        (m-n,getter c.registration.unpack c.input.methods.length i) site)) ∧
      (∃ dict, dictionary c.input inst = some (key,dict) ∧
        dict.2 = .app (.app (.atom (objectKey c.input.header.objects.length))
          (Form.atom key).dataRaw) payload ∧
        ∃ site ∈ c.sites, Nonempty (Body c.verified.state (d-n,dict.2) site)) ∧
      ∀ p : Eliminators.Prefix, Eliminators.Forward p (project c.input.methods.length i payload) field := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  obtain ⟨inst,mem,_,decl,instanceSite⟩ := c.instanceBody hit
  obtain ⟨⟨k,u⟩,method,rfl⟩ := hit.1
  have getterSite := c.verified.checked.declared (List.mem_append_left _ (List.mem_append_left _ method))
  have getter : (k,u) ∈ c.registration.methods := (List.mem_filter.mp method).1
  rw [reg.getters] at getter
  obtain ⟨⟨entry,slot⟩,atGetter,eq⟩ := List.mem_map.mp getter
  obtain ⟨name,ty,i,read,rfl⟩ := accessor_iff.mp (List.fst_mem_of_mem_zipIdx atGetter)
  cases eq
  obtain ⟨same,_,f,field,payload,chosen,body,built,reduce⟩ := dictionary_method decl read
  refine ⟨i,(name,ty),inst,f,field,payload,read,mem,same,chosen,body,
    fun _ => fieldBody_case body,?_,⟨_,decl,built,instanceSite⟩,reduce⟩
  obtain ⟨site,member,⟨body⟩⟩ := getterSite
  have row := reg.recorded (.inl atGetter)
  rw [show k = site.slot from body.slot] at row
  have named := c.named member row
  exact ⟨site,member,named,by simpa using Nonempty.intro body⟩

#print axioms ProbeCertificate.dispatch

theorem checkedProbe (ok : checkProbe p dag = some t) :
    ∃ c : ProbeCertificate dag, c.input = p ∧ c.verified.state.goal = t ∧
      Coherent (c.registration.reached c.sites) 0 c.verified.checked.caller.term ∧
      Usage.run c.verified.checked.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning c.registration.header v R ρ t δ μ) ∧
      blocked c.registration.header t = false := by
  obtain ⟨c,rfl,rfl⟩ := probeCertificate ok
  refine ⟨c,rfl,rfl,c.verified.checked.canonical,
    (Index.verifiedIn c.verified.checked.verified).2,c.verified.meaning,?_⟩
  exact Bool.eq_false_iff.mpr fun bad => no_blocked bad
    (c.verified.meaning (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives)

#print axioms checkedProbe

structure Certificate (src dag : String) extends ProbeCertificate dag where
  source : read src = some input

theorem certificate (ok : check src dag = some t) :
    ∃ c : Certificate src dag, c.verified.state.goal = t := by
  obtain ⟨p,source,result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,rfl,goal⟩ := probeCertificate result
  exact ⟨⟨c,source⟩,goal⟩

abbrev Certificate.Named (c : Certificate src dag) := c.toProbeCertificate.Named

theorem Certificate.invoke (c : Certificate src dag) {n m key d}
    (hit : Called (c.registration.reached c.sites) n m key d) :
    ∃ i helper entry inst dict,
      c.input.helpers[i]? = some helper ∧
      helperEntry c.input c.registration.unpack (helper,i) = some entry ∧
      Inferred c.input c.registration.unpack (helper,i) entry ∧
      Forwarded c.registration (m-n,entry.2) ∧
      (∃ site ∈ c.sites, c.Named site helper.name ∧
        Nonempty (Body c.verified.state (m-n,entry.2) site)) ∧
      inst ∈ c.input.instances ∧ c.input.header.atoms[key]? = some inst.carrier ∧
      dictionary c.input inst = some (key,dict) ∧
      ∃ site ∈ c.sites, Nonempty (Body c.verified.state (d-n,dict.2) site) :=
  c.toProbeCertificate.invoke hit

theorem Certificate.dispatch (c : Certificate src dag) {n m key d}
    (hit : Selected (c.registration.reached c.sites) n m key d) :
    ∃ i method inst f field payload,
      c.input.methods[i]? = some method ∧
      inst ∈ c.input.instances ∧
      c.input.header.atoms[key]? = some inst.carrier ∧ inst.fields[i]? = some f ∧
      fieldBody c.input.header key method f = some field ∧
      (∀ body, f.caseBody = some body →
        Case.Correct c.input.header key method.2 f.args body field) ∧
      (∃ site ∈ c.sites, c.Named site method.1 ∧ Nonempty (Body c.verified.state
        (m-n,getter c.registration.unpack c.input.methods.length i) site)) ∧
      (∃ dict, dictionary c.input inst = some (key,dict) ∧
        dict.2 = .app (.app (.atom (objectKey c.input.header.objects.length))
          (Form.atom key).dataRaw) payload ∧
        ∃ site ∈ c.sites, Nonempty (Body c.verified.state (d-n,dict.2) site)) ∧
      ∀ p : Eliminators.Prefix, Eliminators.Forward p (project c.input.methods.length i payload) field :=
  c.toProbeCertificate.dispatch hit

#print axioms Certificate.invoke
#print axioms Certificate.dispatch

theorem checked (ok : check src dag = some t) :
    ∃ c : Certificate src dag, c.verified.state.goal = t ∧
      Coherent (c.registration.reached c.sites) 0 c.verified.checked.caller.term ∧
      Usage.run c.verified.checked.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning c.registration.header v R ρ t δ μ) ∧
      blocked c.registration.header t = false := by
  obtain ⟨p,source,result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,rfl,goal,facts⟩ := checkedProbe result
  exact ⟨⟨c,source⟩,goal,facts⟩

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
