import ModuleClassScopeSound

namespace No.EventText.ModuleClassAssembly.Grouped
set_option autoImplicit false
open ModuleAssembly (Scope qualifier qualify resolve bind Allowed resolved)
open Classes.Grouped (Decl Sequence)
variable {src : ModuleSource.Source} {a : Assembly}

-- Each declaration is tied to its own source position, the data
-- available there, and the exact scope of its direct imports.
def Origin (src : ModuleSource.Source) (u : ModuleSource.Unit) (st : State) (s : Scope)
    (f : File) : Prop :=
  (∃ before, before.foldlM install {} = some st ∧
    ((∃ m after, src.files = before ++ u :: after ∧ u.owner = some m ∧ f.target = none) ∨
      (before = src.files ∧ u = src.entry ∧ u.owner = none ∧ f.target.isSome))) ∧
  bind st.exports u = some s ∧
  (∀ x y, resolve s (qualifier u) x = some y → Allowed st.exports u x y) ∧
  read st u s = some f

def Exported (src : ModuleSource.Source) (m n : String) : Prop :=
  ∃ u st s f, Origin src u st s f ∧ u.owner = some m ∧ n ∈ f.names

def Visible (src : ModuleSource.Source) (x : String) : Prop :=
  x ∈ ["nat","int","add","mul"] ∨
  (∃ st s f name goal, Origin src src.entry st s f ∧ f.target = some (name,goal) ∧
    x ≠ name ∧ x ∈ f.names) ∨
  ∃ m n, m ∈ src.entry.imports ∧ Exported src m n ∧ x = qualify (m,n)

def Written (src : ModuleSource.Source) (row : Option String × Decl) :=
  ∃ u st s f, Origin src u st s f ∧ row.1 = u.owner ∧ row.2 ∈ f.decls

theorem loaded {files after : List ModuleSource.Unit} {st : State}
    (cut : src.files = files ++ after) (built : files.foldlM install {} = some st) :
    (∀ m n, n ∈ (st.exports.lookup m).getD [] → Exported src m n) ∧
    ∀ row ∈ st.reversed, Written src row := by
  rw [← List.reverse_reverse files] at built cut
  generalize files.reverse = rev at built cut
  induction rev generalizing st after with
  | nil =>
    cases built
    constructor <;> simp
  | cons unit rev ih =>
    rw [List.reverse_cons,List.foldlM_append] at built
    obtain ⟨pre,before,last⟩ := Option.bind_eq_some_iff.mp built
    simp only [List.foldlM_cons,List.foldlM_nil,bind_pure] at last
    unfold install at last
    split at last <;> try contradiction
    rename_i owner who
    simp [guard,Option.bind_eq_some_iff] at last
    obtain ⟨valid,q,o,linked,file,checked,done,rfl⟩ := last
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at cut
    obtain ⟨names,rows⟩ := ih before cut
    have origin : Origin src unit pre (q,o) file :=
      ⟨⟨rev.reverse,before,.inl ⟨owner,after,cut,who,done⟩⟩,linked,fun _ _ => resolved linked,checked⟩
    constructor
    · intro m n hit
      by_cases eq : m = owner
      · subst m
        exact ⟨unit,pre,(q,o),file,origin,who,by simpa using hit⟩
      have ne : (m == owner) = false := by simp [eq]
      exact names m n (by simpa [List.lookup_cons,ne] using hit)
    · intro row hit
      rcases List.mem_append.mp hit with here | earlier
      · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp here)
        exact ⟨unit,pre,(q,o),file,origin,rfl,mem⟩
      · exact rows row earlier

theorem assembled (ok : assemble src = some a) :
    a.imports = src.entry.imports ∧ (∀ x ∈ a.visible, Visible src x) ∧
    ∃ (rows : List (Option String × Decl)) (budget : Nat), (∀ row ∈ rows, Written src row) ∧
      a.providers = rows.filterMap provider ∧
      Classes.Grouped.register a.header budget (rows.map Prod.snd) = some a.bundle := by
  obtain ⟨st,before,after⟩ := Option.bind_eq_some_iff.mp ok
  unfold finish at after
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at after
  obtain ⟨_,anon,⟨q,o⟩,linked,file,checked,last⟩ := after
  simp [guard] at anon
  split at last <;> try contradiction
  rename_i name goal target
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
  obtain ⟨_,_,b,compiled,rfl⟩ := last
  have origin : Origin src src.entry st (q,o) file :=
    ⟨⟨src.files,before,.inr ⟨rfl,rfl,anon,by simp [target]⟩⟩,linked,fun _ _ => resolved linked,checked⟩
  obtain ⟨names,rows⟩ := loaded (src:=src) (after:=[]) (List.append_nil _).symm before
  refine ⟨rfl,?_,_,_,?_,rfl,compiled⟩
  · intro x hit
    rcases List.mem_append.mp hit with own|foreign
    · rcases List.mem_append.mp own with builtin|localName
      · exact .inl builtin
      · exact .inr (.inl ⟨st,_,file,_,_,origin,target,by simpa [ne_comm] using localName⟩)
    obtain ⟨⟨m,n⟩,present,rfl⟩ := List.mem_map.mp foreign
    obtain ⟨direct,decl⟩ := ((Revision.boundNames linked).1 m n).mp present
    exact .inr (.inr ⟨m,n,direct,names m n decl,rfl⟩)
  · intro row hit
    rcases List.mem_append.mp hit with earlier | here
    · exact rows row (List.mem_reverse.mp earlier)
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp here
    exact ⟨src.entry,st,_,file,origin,rfl,mem⟩

-- A class key must come from a preceding class declaration. This
-- invariant tracks the map used by registration, independently of
-- instance declarations and helpers occupying other object slots.
private def Known (src : ModuleSource.Source) (s : Classes.Grouped.State) :=
  ∀ (name : String) (info : Classes.Grouped.ClassSlot), s.byName[name]? = some info →
    info.decl.name = name ∧ info.block.name = name ∧
      ∃ owner, Written src (owner,.operation info.decl)

def Registered (src : ModuleSource.Source) (h : Header)
    (p : Provider) (d : Classes.Grouped.Evidence) :=
  Written src (p.unit,.instanceRow p.row) ∧
  ∃ owner, ∃ info : Classes.Grouped.ClassSlot, ∃ e, Written src (owner,.operation info.decl) ∧
    info.decl.name = p.row.owner ∧ info.block.name = p.row.owner ∧
    d.family = info.block.key ∧
    Classes.dictionaryAt info.block.block.head info.block.block.first
      ⟨h,p.row.owner,info.decl.param,info.decl.methods,[],[]⟩ p.row.inst = some (d.carrier,e) ∧
    Classes.dictionaryAt info.block.block.head info.block.block.first
      ⟨p.row.context.header "" (.atom 0),p.row.owner,info.decl.param,info.decl.methods,[],[]⟩
      p.row.inst = some (d.carrier,e) ∧ e.2 = d.body

private theorem aligned {h : Header} {s t : Classes.Grouped.State}
    {rows : List (Option String × Decl)}
    (known : Known src s) (written : ∀ r ∈ rows, Written src r)
    (done : (rows.map Prod.snd).foldlM (Classes.Grouped.step h) s = some t) :
    ∃ es : List Classes.Grouped.Evidence, t.evidence = es.reverse ++ s.evidence ∧ es.length = (rows.filterMap provider).length ∧
      ∀ (i : Nat) p, (rows.filterMap provider)[i]? = some p →
        ∃ d, es[i]? = some d ∧ Registered src h p d := by
  induction rows generalizing s with
  | nil => cases done; exact ⟨[],rfl,rfl,by simp⟩
  | cons row rows ih =>
    obtain ⟨u,hit,tail⟩ := Option.bind_eq_some_iff.mp done
    have current := written row (.head _)
    have future := fun r mem => written r (.tail _ mem)
    rcases row with ⟨unit,c|p|g⟩
    · obtain ⟨⟨_,_,name,added,_⟩,eq,_⟩ := Classes.Grouped.install_ok hit
      have nextKnown : Known src u := by
        intro k d found
        rw [added,Std.HashMap.getElem?_insert] at found
        split at found
        · next test =>
          cases found
          have same := beq_iff_eq.mp test
          exact ⟨same,name.trans same,unit,current⟩
        · exact known _ _ found
      obtain ⟨es,entries,more⟩ := ih nextKnown future tail
      exact ⟨es,eq ▸ entries,more⟩
    · obtain ⟨info,k,e,slot,term,added⟩ := (Classes.Grouped.instance_ok hit).1
      obtain ⟨label,name,owner,declared⟩ := known _ _ slot
      have same : u.byName = s.byName := by
        change Classes.Grouped.bindInstance h s p = some u at hit
        simp only [Classes.Grouped.bindInstance,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq] at hit
        obtain ⟨_,_,_,_,⟨_,_⟩,_,_,_,rfl⟩ := hit
        rfl
      have nextKnown : Known src u := by simpa [Known,same] using known
      obtain ⟨es,entries,len,point⟩ := ih nextKnown future tail
      let d : Classes.Grouped.Evidence := ⟨info.block.key,k,s.registry.objects.length,e.2⟩
      refine ⟨d :: es,by simp [entries,added,d],by simp [provider,len],?_⟩
      simp only [List.filterMap_cons,provider]
      rintro (_|i) x atIndex
      · cases atIndex
        obtain ⟨final,localBody⟩ := Classes.Grouped.checkedDictionary_ok term
        rw [label] at final localBody
        exact ⟨d,rfl,current,owner,info,e,declared,label,name,rfl,final,localBody,rfl⟩
      · exact point i x atIndex
    · have eq := (Classes.Grouped.helper_ok hit).2.2
      have same : u.byName = s.byName := by
        change Classes.Grouped.bindHelper s g = some u at hit
        simp only [Classes.Grouped.bindHelper,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq] at hit
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hit
        rfl
      have nextKnown : Known src u := by simpa [Known,same] using known
      obtain ⟨es,entries,more⟩ := ih nextKnown future tail
      exact ⟨es,eq ▸ entries,more⟩

theorem providers (ok : assemble src = some a) :
    a.bundle.instances.length = a.providers.length ∧
    ∀ (i : Nat) p, a.providers[i]? = some p →
      ∃ d, a.bundle.instances[i]? = some d ∧ Registered src a.header p d := by
  obtain ⟨_,_,rows,_,written,order,built⟩ := assembled ok
  simp only [Classes.Grouped.register,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at built
  obtain ⟨_,_,_,done,_,_,finished⟩ := built
  obtain ⟨es,eq,len,points⟩ := aligned (by simp [Known]) written done
  rw [← finished,order]
  simpa [Classes.Grouped.finish,eq] using And.intro len points


-- Keep the actual scanner steps, including data blocks. Projecting
-- away their rows for class registration cannot enlarge an earlier scope.
def start (u : ModuleSource.Unit) (st : State) : Local :=
  ⟨(u.tokens.span (· != "%synth")).1,st.prior,∅,st.classes⟩

theorem read_order {st u s f} (ok : read st u s = some f) :
    ∃ rows last result,
      Sequence (next (qualifier u) s) (start u st) rows last ∧ last.tokens = [] ∧
      f.decls = rows.filterMap id ∧
      readSegment false false true (u.tokens.span (· != "%synth")).2 last.prior
        (qualifier u) (resolve s (qualifier u)) = some result ∧
      f.prior = result.state ∧ f.target = result.target := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨rows,_,_,done,_,target,_,_,_,_,rfl⟩ := ok
  exact ⟨_,_,_,rows.property,by simpa [guard] using done,rfl,target,rfl,rfl⟩

theorem data_step {pre s l r} (ok : next pre s l = some (none,r)) :
    ∃ block data, l.tokens = block ++ r.tokens ∧
      readSegment false false true block l.prior pre (resolve s pre) = some data ∧
      data.target = none ∧ r.prior = data.state ∧ r.classes = l.classes := by
  unfold next at ok
  split at ok <;> simp [Option.bind_eq_some_iff] at ok
  unfold dataAt at ok
  simp [Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,read,⟨done,_⟩,rfl⟩ := ok
  exact ⟨_,_,(List.take_append_drop _ _).symm,read,done,rfl,rfl⟩

private theorem occurrence {pre s l rows r d}
    (seq : Sequence (next pre s) l rows r) (member : d ∈ rows) :
    ∃ before input output, Sequence (next pre s) l before input ∧
      next pre s input = some (d,output) := by
  induction seq with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp member with rfl|later
    · exact ⟨[],_,_,.nil,a⟩
    obtain ⟨_,_,_,seen,step⟩ := ih later
    exact ⟨_,_,_,.cons a seen,step⟩

theorem Written.spelling {unit d} (written : Written src (unit,d)) :
    ∃ u st s f before input output, Origin src u st s f ∧ unit = u.owner ∧
      Sequence (next (qualifier u) s) (start u st) before input ∧
      next (qualifier u) s input = some (some d,output) := by
  obtain ⟨u,st,s,f,origin,owner,member⟩ := written
  obtain ⟨rows,_,_,seq,_,decls,_⟩ := read_order origin.2.2.2
  rw [decls] at member
  obtain ⟨_,mem,eq⟩ := List.mem_filterMap.mp member
  obtain ⟨before,input,output,prior,step⟩ := occurrence seq mem
  exact ⟨u,st,s,_,before,input,output,origin,owner,prior,by simpa using eq ▸ step⟩

theorem Written.context {unit p} (written : Written src (unit,.instanceRow p)) :
    ∃ u st s f before input output, Origin src u st s f ∧ unit = u.owner ∧
      Sequence (next (qualifier u) s) (start u st) before input ∧
      input.prior = p.context ∧
      next (qualifier u) s input = some (some (.instanceRow p),output) := by
  obtain ⟨u,st,s,f,before,input,output,origin,owner,prior,step⟩ := written.spelling
  refine ⟨u,st,s,f,before,input,output,origin,owner,prior,?_,step⟩
  unfold next at step
  split at step <;> simp [Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
  rfl

#print axioms loaded
#print axioms data_step
#print axioms read_order
#print axioms Written.context

-- Source spelling is checked in the providing module. Its class and
-- carrier can be imported, but each must be visible to that module.
theorem Registered.written {h p d} (ok : Registered src h p d) :
    ∃ u st s f ts w rest, Origin src u st s f ∧ p.unit = u.owner ∧
      Classes.instanceBlock ts = some (w,rest) ∧
      Allowed st.exports u w.owner p.row.owner ∧
      Allowed st.exports u w.carrier p.row.inst.carrier ∧
      ∃ decl : Classes.ClassDecl, decl.name = p.row.owner ∧
        ∀ (i : Nat) label, decl.labels[i]? = some label →
          ∃ rhs item, w.rows.lookup label = some rhs ∧
            ModuleClassAssembly.field s (qualifier u) rhs = some item ∧
            p.row.inst.fields[i]? = some item := by
  obtain ⟨u,st,s,f,_,ctx,_,origin,owner,_,hit⟩ := ok.1.spelling
  unfold next at hit
  split at hit <;> simp [Option.bind_eq_some_iff] at hit
  obtain ⟨_,w,tail,parsed,_,_,decl,_,inst,instanceAt,eq,_⟩ := hit
  simp [Classes.instanceAt,guard,Option.bind_eq_some_iff] at instanceAt
  obtain ⟨name,carrier,lookup,_,_,_,fields,rfl⟩ := instanceAt
  rw [← eq]
  refine ⟨u,st,s,f,_,w,tail,origin,owner,parsed,resolved origin.2.1 name,
    resolved origin.2.1 lookup,decl,rfl,?_⟩
  intro i label pos
  obtain ⟨item,read,slot⟩ := mapped_slot fields pos
  obtain ⟨rhs,found,checked⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨rhs,item,found,checked,slot⟩

#print axioms Written.spelling
#print axioms Registered.written
#print axioms providers
#print axioms assembled

def withEmpty (name : String) (tokens : List String) : ModuleSource.Source :=
  ⟨[⟨some name,[],[],[]⟩],⟨none,[name],[],tokens⟩⟩

private theorem empty_bound (name : String) (valid : LFSyntax.identifier name) :
    install {} ⟨some name,[],[],[]⟩ = some {exports := [(name,[])]} := by
  have none : read {} ⟨some name,[],[],[]⟩ ([],[]) = some ⟨{},∅,none,∅,[]⟩ := by
    have emp : (∅ : Std.HashSet String).toList = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp)
    simp [read,List.span,List.span.loop,readSegment_empty,Classes.Grouped.collect,guard,emp,Std.Range.forIn_eq_forIn_range']
    rfl
  have bind : ModuleAssembly.bind [] ⟨some name,[],[],[]⟩ = some ([],[]) := by rfl
  simp [install,valid,guard,bind,none,tagged]
  exact List.eq_nil_iff_forall_not_mem.mpr (by simp)

private theorem names (name : String) (tokens : List String) :
    ModuleAssembly.bind [(name,[])] ⟨none,[name],[],tokens⟩ = some ([],[]) := by
  simp [ModuleAssembly.bind,Revision.bindNames,Revision.exposeNames,guard]

theorem empty_assemble (name : String) (tokens : List String) (valid : LFSyntax.identifier name) :
    assemble (withEmpty name tokens) =
      (assemble (isolated tokens)).map (fun a => {a with imports := [name]}) := by
  simp [assemble,withEmpty,isolated,empty_bound name valid]
  have same : read { exports := [(name,[])] } ⟨none,[name],[],tokens⟩ ([],[]) =
      read {} ⟨none,[],[],tokens⟩ ([],[]) := rfl
  have bind : ModuleAssembly.bind [] ⟨none,[],[],tokens⟩ = some ([],[]) := by rfl
  simp [finish,names,bind,guard,same,Option.map_bind,Function.comp_def]
  congr 1
  funext file
  split
  · simp [Option.map_bind,Function.comp_def]
  · rfl

theorem isolated_local {tokens a} (ok : assemble (isolated tokens) = some a) :
    a.imports = [] ∧ ∀ p ∈ a.providers, p.unit = none := by
  obtain ⟨imports,_,rows,_,written,ps,_⟩ := assembled ok
  refine ⟨imports,?_⟩
  rw [ps]
  intro p hit
  obtain ⟨⟨unit,d⟩,mem,entry⟩ := List.mem_filterMap.mp hit
  obtain ⟨u,st,s,f,origin,owner,_⟩ := written _ mem
  obtain ⟨before,_,imported|⟨_,_,anon,_⟩⟩ := origin.1
  · obtain ⟨m,after,order,_⟩ := imported
    simp [isolated] at order
  cases d <;> cases entry
  exact owner.trans anon

open ModuleClassClosed.Grouped (visible Scoped verify visible_iff)
private theorem local_visible {a : Assembly} {sites g t}
    (locals : ∀ p ∈ a.providers, p.unit = none) (is : List String) :
    visible {a with imports := is} g sites t = visible a g sites t := by
  have same (k n) : ModuleClassClosed.Grouped.Allowed {a with imports := is} sites k n ↔ ModuleClassClosed.Grouped.Allowed a sites k n := by
    unfold ModuleClassClosed.Grouped.Allowed
    simp only
    split
    · rfl
    apply and_congr_right
    intro _
    apply exists_congr
    intro p
    apply and_congr_right
    intro mem
    simp [ModuleClassClosed.Grouped.Direct,locals p (List.mem_of_getElem? mem)]
  apply Bool.eq_iff_iff.mpr
  rw [visible_iff,visible_iff]
  simp only [Scoped,same]
  rfl

theorem empty_equivalent (name : String) (tokens : List String) (valid : LFSyntax.identifier name)
    (dag : String) :
    (assemble (withEmpty name tokens)).bind (fun a => verify a dag) =
      (assemble (isolated tokens)).bind (fun a => verify a dag) := by
  rw [empty_assemble name tokens valid]
  cases built : assemble (isolated tokens) with
  | none => rfl
  | some a =>
    simp only [Option.map_some,Option.bind_some,verify,ModuleClassClosed.Grouped.inspect,
      local_visible (isolated_local built).2]

#print axioms isolated_local
#print axioms empty_equivalent
end No.EventText.ModuleClassAssembly.Grouped

namespace No.EventText.ModuleClassClosed.Grouped
set_option autoImplicit false

-- Combine each checked occurrence in Scoped.ordered with exactly the
-- source provider at its ordinal. Import visibility uses the entry.
theorem Supplied.registered {src : ModuleSource.Source} {a : ModuleClassAssembly.Grouped.Assembly}
    {g sites} {v : Classes.Grouped.View a.bundle g sites} {i : Nat} {d : Classes.Grouped.Evidence}
    (used : Supplied a v i d) (built : ModuleClassAssembly.Grouped.assemble src = some a)
    (slot : a.bundle.instances[i]? = some d) :
    ∃ p, a.providers[i]? = some p ∧ Direct src.entry.imports p ∧
      ModuleClassAssembly.Grouped.Registered src a.header p d ∧
      ∃ site ∈ sites, Nonempty (Classes.Body v.state (d.slot,d.body) site) := by
  obtain ⟨p,found,direct,_,typed⟩ := used
  obtain ⟨_,same,checked⟩ := (ModuleClassAssembly.Grouped.providers built).2 i p found
  cases Option.some.inj (slot.symm.trans same)
  rw [(ModuleClassAssembly.Grouped.assembled built).1] at direct
  exact ⟨p,found,direct,checked,typed⟩

#print axioms Supplied.registered
end No.EventText.ModuleClassClosed.Grouped
