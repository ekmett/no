import ClassBundleCheck
import ClosedDerivation
import ClassDispatchOrder

namespace No.EventText.Classes.Grouped
set_option autoImplicit false
open IndexEvents IndexPositive
open Explicit (Raw)
variable {b : Bundle} {g : Graph} {sites : List BodySite}
    {e : Nat × Raw}

theorem View.site (c : View b g sites) (mem : e ∈ b.live sites) :
    ∃ site ∈ sites, Nonempty (Body c.state e site) := by
  have seen : e ∈ b.ordered sites := (List.mergeSort_perm _ _).mem_iff.mpr mem
  have len : (b.ordered sites).length = (DefinitionChain.ordered sites).length := by
    simpa [DefinitionChain.ordered] using c.checked.count
  rw [← List.map_fst_zip (Nat.le_of_eq len)] at seen
  obtain ⟨⟨_,site⟩,hit,rfl⟩ := List.mem_map.mp seen
  exact ⟨site,(List.mergeSort_perm sites _).mem_iff.mp (List.of_mem_zip hit).2,
    c.checked.bodies _ hit⟩

theorem View.definition (c : View b g sites) (mem : e ∈ b.entries) :
    ∃ graph i, Nonempty (Definition c.state e graph i) := by
  by_cases live : e ∈ b.live sites
  · obtain ⟨k,_,⟨found⟩⟩ := c.site live
    exact ⟨_,_,⟨found.toDefinition⟩⟩
  have omitted : e ∈ b.missing sites := by
    simpa [Bundle.live,Bundle.missing,mem] using live
  obtain ⟨found⟩ := c.checked.others e omitted
  exact ⟨_,_,⟨found.checked⟩⟩

private theorem generatedAt {j : Nat} (hit : j ∈ b.generated) :
    IndexPositive.Generated b.header j := by
  obtain ⟨block,inside,pos⟩ := List.mem_flatMap.mp hit
  refine ⟨block,inside,?_⟩
  rcases List.mem_cons.mp pos with eq|idx
  · exact .inl eq
  obtain ⟨i,lt,eq⟩ := List.mem_range'.mp idx
  exact .inr ⟨i,_,_,List.getElem?_eq_getElem lt,by simpa using eq⟩

theorem View.valid (c : View b g sites) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation b.header v R)) (families (interpretation b.header v R))
      ρ c.state.globals δ μ := by
  apply valid_with_bodies c.profile
  intro j a inside slot external
  have mem : j ∈ b.positions :=
    (List.mergeSort_perm b.positions _).mem_iff.mp (c.coverage.symm ▸ List.mem_range.mpr inside)
  rcases List.mem_append.mp mem with early | entry
  · rcases List.mem_append.mp early with data | generated
    · exact False.elim (external (generatedAt data))
    obtain ⟨block,h,rfl⟩ := List.mem_map.mp generated
    exact .inr (unpack_meaning c.profile slot (c.unpack _ h) v R ρ δ μ)
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp entry
  obtain ⟨_,_,⟨body⟩⟩ := c.definition h
  obtain rfl : a = Index.normal body.target := Option.some.inj (slot.symm.trans
    (by simp [Statement.globals,body.declared]))
  exact .inl ⟨_,body.verified⟩

theorem View.judgment (c : View b g sites) :
    ClosedJudgment b.header c.state c.checked.caller :=
  ⟨c.checked.caller.judgment c.checked.verified,c.graph.symm ▸ c.profile,c.checked.read,c.valid⟩

theorem View.coherent (c : View b g sites) :
    ∃ catalog, b.catalog sites = some catalog ∧
      ClassDispatch.OK catalog 0 c.checked.caller.term := by
  obtain ⟨d,hit,ok⟩ := (Option.any_eq_true _ _).mp c.checked.selected
  exact ⟨d,hit,ClassDispatch.check_iff.mp ok⟩

#print axioms View.definition
#print axioms View.valid
#print axioms View.judgment
#print axioms View.coherent

structure Certificate (req : Request) (dag : String) where
  bundle : Bundle
  graph : Graph
  sites : List BodySite
  parsed : read req.code = some req.source
  registered : lower req.source req.budget = some bundle
  original : readGraph bundle dag = some (graph,sites)
  generated : Generated bundle dag graph sites
  view : View bundle graph sites

theorem certificate {req dag} (ok : (verify req dag).isSome) :
    Nonempty (Certificate req dag) := by
  simp only [verify,Option.isSome_iff_exists,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,b,built,⟨g,sites⟩,hit,verified,_,_⟩ := ok
  exact ⟨⟨b,g,sites,by rw [read,req.loaded]; rfl,built,hit,generated hit,verified⟩⟩

#print axioms certificate

section
variable {α β : Type}

-- The ith emitted row is checked at the exact prefix ending before
-- the ith input. No graph or reachability information enters this step.
def Ordered (step : State → α → Option State) (get : State → List β)
    (initial : State) (input : List α) (rows : List β) :=
  rows.length = input.length ∧ ∀ (i : Nat) x, input[i]? = some x →
    ∃ before after row, (input.take i).foldlM step initial = some before ∧
      step before x = some after ∧ get after = row :: get before ∧ rows[i]? = some row

private theorem ordered {step : State → α → Option State} {get : State → List β}
    (adds : ∀ {s x t}, step s x = some t → ∃ row, get t = row :: get s)
    {initial final : State} {xs : List α} (built : xs.foldlM step initial = some final) :
    ∃ rows, get final = rows.reverse ++ get initial ∧ Ordered step get initial xs rows := by
  induction xs generalizing initial with
  | nil =>
    cases built
    exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨next,hit,last⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨row,added⟩ := adds hit
    obtain ⟨rows,done,len,steps⟩ := ih last
    refine ⟨row::rows,by simp [done,added],by simp [len],?_⟩
    rintro (_|i) y pos
    · cases pos
      exact ⟨_,_,_,rfl,hit,added,rfl⟩
    obtain ⟨s,t,e,prior,read,placed,slot⟩ := steps i y pos
    exact ⟨s,t,e,by simp [List.foldlM_cons,hit,prior],read,placed,slot⟩

private theorem keeps {step : State → α → Option State} {get : State → β}
    (same : ∀ {s x t}, step s x = some t → get t = get s)
    {initial final : State} {xs : List α} (built : xs.foldlM step initial = some final) :
    get final = get initial := by
  induction xs generalizing initial with
  | nil => cases built; rfl
  | cons x xs ih =>
    obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp built
    exact (ih tail).trans (same head)

variable {s t : State} {d : ClassDecl} {p : Provider} {g : Given} {h : Header}

theorem install_ok (ok : install s d = some t) :
    (∃ row : Block, t.blocks = row :: s.blocks ∧ row.name = d.name ∧
      t.byName = s.byName.insert d.name ⟨d,row⟩ ∧
      row.unpack = s.registry.objects.length + 2 ∧
      (∃ fields, bundle Form.both (d.methods.map Prod.snd) = some fields ∧
        makeBlockAt d.name s.registry.objects.length s.families.length fields = some row.block) ∧
      row.methods = ((accessorsAt row.block.head d.methods row.unpack).zipIdx (row.unpack+1)).map
        (fun e => (e.2,e.1.2))) ∧
    t.evidence = s.evidence ∧ t.actions = s.actions := by
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,_,fields,packed,block,built,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨⟨_,rfl,rfl,rfl,rfl,⟨_,packed,built⟩,rfl⟩,rfl,rfl⟩

theorem instance_ok (ok : bindInstance h s p = some t) :
    (∃ b : ClassSlot, ∃ k e, s.byName[p.owner]? = some b ∧
      dictionaryAt b.block.block.head b.block.block.first
        ⟨h,b.decl.name,b.decl.param,b.decl.methods,[],[]⟩ p.inst = some (k,e) ∧
      t.evidence = ⟨b.block.key,k,s.registry.objects.length,e.2⟩ :: s.evidence) ∧
    t.blocks = s.blocks ∧ t.actions = s.actions := by
  simp only [bindInstance,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,b,hit,⟨k,e⟩,decl,_,_,rfl⟩ := ok
  exact ⟨⟨b,k,e,hit,decl,rfl⟩,rfl,rfl⟩

theorem helper_ok (ok : bindHelper s g = some t) :
    (∃ keys e, g.owners.mapM (fun owner => return (← s.byName[owner]?).block.key) = some keys ∧
      helper s.fuel s.scope keys g.helper = some e ∧
      t.actions = ⟨s.registry.objects.length,e.2,keys⟩ :: s.actions) ∧
    t.blocks = s.blocks ∧ t.evidence = s.evidence := by
  simp only [bindHelper,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,keys,hit,_,_,e,built,_,_,_,_,rfl⟩ := ok
  exact ⟨⟨keys,e,hit,built,rfl⟩,rfl,rfl⟩

def Registered (src : Source) (budget : Nat) (b : Bundle) :=
  ∃ start classes instances,
    prefixRegistry src.header = some start ∧
    Ordered install State.blocks ⟨start,src.header.families.reverse,∅,{},[],[],[],budget,32768⟩
      src.classes b.classes ∧
    src.classes.foldlM install ⟨start,src.header.families.reverse,∅,{},[],[],[],budget,32768⟩ =
      some classes ∧
    Ordered (bindInstance src.header) State.evidence classes src.instances b.instances ∧
    src.instances.foldlM (bindInstance src.header) classes = some instances ∧
    Ordered bindHelper State.actions instances src.helpers b.helpers ∧
    classes.blocks.reverse = b.classes ∧ b.first = src.header.objects.length ∧
    (ClassDispatch.Catalog.make b.first b.calls b.providers).isSome

theorem registered {src : Source} {budget : Nat} {b : Bundle}
    (ok : lower src budget = some b) : Registered src budget b := by
  simp only [lower,register,List.foldlM_map,List.foldlM_append,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,start,data,last,⟨ds,⟨st,cls,inst⟩,body⟩,cat,built,rfl⟩ := ok
  obtain ⟨cs,ec,oc⟩ := ordered (get:=State.blocks) (fun hit => by
    obtain ⟨e,add,_⟩ := (install_ok hit).1
    exact ⟨e,add⟩) cls
  obtain ⟨ps,ep,op⟩ := ordered (get:=State.evidence) (fun hit => by
    obtain ⟨_,_,_,_,_,add⟩ := (instance_ok hit).1
    exact ⟨_,add⟩) inst
  obtain ⟨hs,eh,oh⟩ := ordered (get:=State.actions) (fun hit => by
    obtain ⟨_,_,_,_,add⟩ := (helper_ok hit).1
    exact ⟨_,add⟩) body
  have d := keeps (get:=State.evidence) (fun hit => (install_ok hit).2.1) cls
  have e := keeps (get:=State.actions) (fun hit => (install_ok hit).2.2) cls
  have f := keeps (get:=State.blocks) (fun hit => (instance_ok hit).2.1) inst
  have g := keeps (get:=State.actions) (fun hit => (instance_ok hit).2.2) inst
  have i := keeps (get:=State.blocks) (fun hit => (helper_ok hit).2.1) body
  have j := keeps (get:=State.evidence) (fun hit => (helper_ok hit).2.2) body
  refine ⟨start,st,ds,data,?_,cls,?_,inst,?_,?_,rfl,Option.isSome_iff_exists.mpr ⟨cat,built⟩⟩
  · simpa [finish,i,f,ec] using oc
  · simpa [finish,j,ep,d] using op
  · simpa [finish,eh,g,e] using oh
  · simp [finish,i,f]

theorem Certificate.order {req dag} (c : Certificate req dag) :
    Registered req.source req.budget c.bundle :=
  Grouped.registered c.registered

theorem Certificate.origin {req dag} (c : Certificate req dag) :
    Nonempty (Origin req.code req.source) :=
  read_source c.parsed

#print axioms Certificate.order
#print axioms Certificate.origin
#print axioms install_ok
#print axioms instance_ok
#print axioms helper_ok
#print axioms registered
end

-- Exact de Bruijn indices of the forwarded evidence. Parameter zero
-- in the written list is the outermost evidence binder.
theorem provide_ok {keys depth slot needs t}
    (ok : provide keys depth slot needs = some t) :
    ∃ args : List Raw, t = Eliminators.apps (.atom (objectKey slot)) (.var (depth + keys.length) :: args) ∧
      args.length = needs.length ∧ ∀ i k : Nat, needs[i]? = some k →
        ∃ j : Nat, keys[j]? = some k ∧ args[i]? = some (.var (depth + keys.length - (j+1))) := by
  unfold provide at ok
  obtain ⟨args,terms,hit⟩ := Option.bind_eq_some_iff.mp ok
  cases hit
  refine ⟨args,rfl,Case.width terms,?_⟩
  intro i k pos
  obtain ⟨e,found,atArg⟩ := mapped_slot terms pos
  obtain ⟨j,index,done⟩ := Option.bind_eq_some_iff.mp found
  cases done
  obtain ⟨lt,eq,_⟩ := List.findIdx?_eq_some_iff_getElem.mp index
  exact ⟨j,by rw [List.getElem?_eq_getElem lt,beq_iff_eq.mp eq],atArg⟩

inductive Forwarded (s : Scope) (keys : List Nat) (n : Nat) : Raw → Raw → Prop where
  | arg {i : Nat} : i < n → Forwarded s keys n (.var i) (.var i)
  | call {i slot : Nat} {needs : List Nat} {t : Raw} :
      s.slots[i]? = some (slot,needs) → provide keys n slot needs = some t →
      Forwarded s keys n (.app (.app (.atom (objectKey i)) (.var (n+1))) (.var n)) t
  | app {f x g y : Raw} : Forwarded s keys n f g → Forwarded s keys n x y →
      Forwarded s keys n (.app f x) (.app g y)

theorem expand_ok {s keys n x fuel t left} (ok : expand s keys n x fuel = some (t,left)) :
    Forwarded s keys n x t := by
  induction x,fuel using expand.induct generalizing t left with
  | case1 =>
    simp [expand,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨lt,rfl,_⟩ := ok
    exact .arg lt
  | case2 =>
    simp [expand,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨key,rfl,rfl⟩,_,_,slot,_,_,actual,rfl,_⟩ := ok
    rw [key]
    exact .call slot actual
  | case3 f x n plain l r =>
    rw [expand] at ok
    · obtain ⟨⟨g,k⟩,fn,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨y,m⟩,arg,out⟩ := Option.bind_eq_some_iff.mp more
      cases out
      exact .app (l fn) (r _ arg)
    · assumption
  | case4 => simp_all [expand]

theorem helper_forwarded {fuel scope keys h e} (ok : helper fuel scope keys h = some e) :
    ∃ symbolic actual, helperBody scope.names 0 h = some symbolic ∧
      Helper.Determined 0 scope.labels h symbolic ∧ Forwarded scope keys h.rhs.args.length symbolic actual ∧
      e = ((h.name,constrained keys h.result),closeLams (1 + keys.length + h.rhs.args.length) actual) := by
  simp only [helper,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨input,read,_,_,⟨body,left⟩,expanded,valid,_,rfl⟩ := ok
  exact ⟨input,body,read,valid.down,expand_ok expanded,rfl⟩

#print axioms provide_ok
#print axioms expand_ok
#print axioms helper_forwarded

private theorem lookup_member {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {key x} (hit : xs.lookup key = some x) : (key,x) ∈ xs := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  simp [eq]

-- A complete dispatch selects one checked body for the head and one
-- for each evidence argument, all in the original graph.
theorem View.invoke (v : View b g sites) {catalog n term}
    (built : b.catalog sites = some catalog) (call : ClassDispatch.Call catalog n term) :
    ∃ f ∈ b.functions, ∃ k ds, ClassDispatch.trace term = some (n + f.slot,[k],ds) ∧
      (∃ site ∈ sites, Nonempty (Body v.state (f.slot,f.body) site)) ∧
      ds.length = f.keys.length ∧
      ∀ i cls : Nat, f.keys[i]? = some cls →
        ∃ d ∈ b.instances, d.family = cls ∧ d.carrier = k ∧ ds[i]? = some (n + d.slot) ∧
          ∃ site ∈ sites, Nonempty (Body v.state (d.slot,d.body) site) := by
  obtain ⟨m,ts,ds,c,read,head,size,slots⟩ := call
  unfold Bundle.catalog at built
  obtain ⟨_,functions,providers⟩ := ClassDispatch.Catalog.made built
  rw [functions] at head
  obtain ⟨mem,live⟩ := List.mem_filter.mp (lookup_member head)
  obtain ⟨f,found,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp size
  obtain ⟨len,each⟩ := ClassDispatch.expected_iff.mp slots
  refine ⟨f,found,k,ds,read,v.site (List.mem_filter.mpr ⟨?_,live⟩),by simpa [Action.contract] using len,?_⟩
  · simp only [Bundle.entries,List.mem_append]
    rcases List.mem_append.mp found with h|h
    · exact .inl (.inl (List.mem_map_of_mem h))
    · exact .inr (List.mem_map_of_mem h)
  intro i cls pos
  obtain ⟨a,slot,carrier,provider,put⟩ := each i cls 0 (by simp [Action.contract,pos])
  cases carrier
  rw [providers] at provider
  obtain ⟨inTable,present⟩ := List.mem_filter.mp (lookup_member provider)
  obtain ⟨d,row,eq⟩ := List.mem_map.mp inTable
  cases eq
  exact ⟨d,row,rfl,rfl,put,v.site (List.mem_filter.mpr
    ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem row)))),present⟩)⟩

private theorem installed {s t : State} {ds : List ClassDecl} {name : String} {a : ClassSlot}
    (ok : ds.foldlM install s = some t) (slot : t.byName[name]? = some a) :
    s.byName[name]? = some a ∨ a.decl ∈ ds ∧ a.decl.name = name ∧ a.block.name = name ∧
      a.block ∈ t.blocks := by
  induction ds generalizing s with
  | nil => cases ok; exact .inl slot
  | cons d ds ih =>
    obtain ⟨u,hd,tl⟩ := Option.bind_eq_some_iff.mp ok
    rcases ih tl with found|⟨mem,rest⟩
    · obtain ⟨row,added,named,recorded,_⟩ := (install_ok hd).1
      rw [recorded,Std.HashMap.getElem?_insert] at found
      split at found
      · next eq =>
        cases found
        obtain ⟨rows,back,_⟩ := ordered (get:=State.blocks) (fun hit => by
          obtain ⟨e,add,_⟩ := (install_ok hit).1
          exact ⟨e,add⟩) tl
        exact .inr ⟨.head _,beq_iff_eq.mp eq,named.trans (beq_iff_eq.mp eq),
          by simp [back,added]⟩
      · exact .inl found
    · exact .inr ⟨.tail _ mem,rest⟩

-- Read any such row back at the same ordinal in the written providers.
theorem Certificate.provider {req dag} (c : Certificate req dag) {i : Nat} {d : Evidence}
    (row : c.bundle.instances[i]? = some d) :
    ∃ p, ∃ block : ClassSlot, ∃ e, req.source.instances[i]? = some p ∧
      block.decl ∈ req.source.classes ∧ block.decl.name = p.owner ∧ block.block.name = p.owner ∧
      block.block ∈ c.bundle.classes ∧ block.block.key = d.family ∧
      dictionaryAt block.block.block.head block.block.block.first
        ⟨req.source.header,p.owner,block.decl.param,block.decl.methods,[],[]⟩ p.inst =
          some (d.carrier,e) ∧ e.2 = d.body := by
  obtain ⟨_,_,_,_,_,classes,⟨len,steps⟩,_,_,blocks,_⟩ := c.order
  have lt : i < req.source.instances.length := len ▸ (List.getElem?_eq_some_iff.mp row).choose
  obtain ⟨s,t,x,prior,applied,add,slot⟩ := steps i _ (List.getElem?_eq_getElem lt)
  obtain ⟨a,k,e,atName,term,fields⟩ := (instance_ok applied).1
  have table := keeps (get:=State.byName) (fun hit => by
    simp only [bindInstance,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨_,_,_,_,⟨_,_⟩,_,_,_,rfl⟩ := hit
    rfl) prior
  rw [table] at atName
  obtain absent|⟨decl,name,correct,member⟩ := installed classes atName
  · simp at absent
  cases Option.some.inj (slot.symm.trans row)
  cases (List.cons.inj (add.symm.trans fields)).1
  exact ⟨_,a,e,List.getElem?_eq_getElem lt,decl,name,correct,
    by rwa [← blocks,List.mem_reverse],rfl,by rw [name] at term; exact term,rfl⟩

#print axioms View.invoke
#print axioms Certificate.provider
end No.EventText.Classes.Grouped
