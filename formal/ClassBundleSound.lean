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

-- The caller and the planner use the same coverage, unpacker and
-- strict-prefix obligations. They can obtain the definition bodies
-- from different graphs without changing the model.
theorem Bundle.valid {s : Statement}
    (profile : model b.header g = some s)
    (coverage : b.positions.mergeSort = List.range b.header.objects.length)
    (unpack : ∀ d ∈ b.classes, validUnpack b.header d.block d.unpack)
    (definitions : ∀ e ∈ b.entries, ∃ graph i, Nonempty (Definition s e graph i)) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation b.header v R)) (families (interpretation b.header v R))
      ρ s.globals δ μ := by
  apply valid_with_bodies profile
  intro j a inside slot external
  have mem : j ∈ b.positions :=
    (List.mergeSort_perm b.positions _).mem_iff.mp (coverage.symm ▸ List.mem_range.mpr inside)
  rcases List.mem_append.mp mem with early | entry
  · rcases List.mem_append.mp early with data | generated
    · exact False.elim (external (generatedAt data))
    obtain ⟨block,h,rfl⟩ := List.mem_map.mp generated
    exact .inr (unpack_meaning profile slot (unpack _ h) v R ρ δ μ)
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp entry
  obtain ⟨_,_,⟨body⟩⟩ := definitions _ h
  obtain rfl : a = Index.normal body.target := Option.some.inj (slot.symm.trans
    (by simp [Statement.globals,body.declared]))
  exact .inl ⟨_,body.verified⟩

theorem View.valid (c : View b g sites) (v R ρ δ μ) :
    Index.Valid (atoms (interpretation b.header v R)) (families (interpretation b.header v R))
      ρ c.state.globals δ μ :=
  Bundle.valid c.profile c.coverage c.unpack (fun _ => c.definition) v R ρ δ μ

#print axioms Bundle.valid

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

section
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
      checkedDictionary b.block.block.head b.block.block.first h b.decl p = some (k,e) ∧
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

#print axioms install_ok
#print axioms instance_ok
#print axioms helper_ok
end

theorem helper_owners {s g t} (ok : bindHelper s g = some t) :
    g.owners ≠ [] ∧ g.owners.Nodup ∧
      ∀ owner ∈ g.owners, ∃ info, s.byName[owner]? = some info := by
  simp only [bindHelper,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,keys,hit,_,valid,_⟩ := ok
  have ⟨present,unique⟩ : keys ≠ [] ∧ keys.Nodup := by simpa [guard] using valid
  constructor
  · intro empty; simp [empty] at hit; exact present hit
  constructor
  · rw [List.Nodup,List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    obtain ⟨k,read,first⟩ := mapped_slot hit (List.getElem?_eq_getElem hi)
    obtain ⟨m,other,second⟩ := mapped_slot hit (List.getElem?_eq_getElem hj)
    rw [eq] at read
    cases Option.some.inj (read.symm.trans other)
    exact (Nat.ne_of_lt lt) (List.getElem?_inj (List.getElem?_eq_some_iff.mp first).choose unique
      (first.trans second.symm))
  · intro owner mem
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,read,_⟩ := mapped_slot hit pos
    obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp read
    exact ⟨_,found⟩
#print axioms helper_owners

-- Every declaration appends exactly one row in its own table. A
-- helper and an instance can exchange source order without sharing a slot.
private def Adds {α : Type} (before after : List α) :=
  ∃ row, after = row :: before

private theorem adds {h s next d} (ok : step h s d = some next) :
    (Adds s.blocks next.blocks ∨ next.blocks = s.blocks) ∧
    (Adds s.evidence next.evidence ∨ next.evidence = s.evidence) ∧
    (Adds s.actions next.actions ∨ next.actions = s.actions) := by
  cases d with
  | operation =>
    obtain ⟨⟨row,atRow,_⟩,p,g⟩ := install_ok ok
    exact ⟨.inl ⟨row,atRow⟩,.inr p,.inr g⟩
  | instanceRow =>
    obtain ⟨⟨_,_,_,_,_,atRow⟩,c,g⟩ := instance_ok ok
    exact ⟨.inr c,.inl ⟨_,atRow⟩,.inr g⟩
  | helperRow =>
    obtain ⟨⟨_,_,_,_,atRow⟩,c,p⟩ := helper_ok ok
    exact ⟨.inr c,.inr p,.inl ⟨_,atRow⟩⟩

private theorem later {α : Type} {h s t} {ds : List Decl} (get : State → List α)
    (grows : ∀ {s t d}, step h s d = some t → Adds (get s) (get t) ∨ get t = get s)
    (ok : ds.foldlM (step h) s = some t) :
    ∀ prior row, get s = row :: prior → (get t).reverse[prior.length]? = some row := by
  have extension : ∃ tail, get t = tail ++ get s := by
    induction ds generalizing s with
    | nil => cases ok; exact ⟨[],rfl⟩
    | cons d ds ih =>
      obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail,added⟩ := ih rest
      rcases grows first with ⟨e,eq⟩ | eq
      · exact ⟨tail ++ [e],by simp [added,eq]⟩
      · exact ⟨tail,by rw [added,eq]⟩
  obtain ⟨tail,eq⟩ := extension
  intro prior row append
  simp [eq,append,List.append_assoc]

theorem order {h : Header} {budget ds b} (built : register h budget ds = some b) :
    b.first = h.objects.length ∧ (ClassDispatch.Catalog.make b.first b.calls b.providers).isSome ∧
    ∃ r, prefixRegistry h = some r ∧ ∀ (i : Nat) d, ds[i]? = some d →
      ∃ s t, (ds.take i).foldlM (step h)
        {registry := r, families := h.families.reverse, budget} = some s ∧ step h s d = some t ∧
        (∀ row, t.blocks = row :: s.blocks → b.classes[s.blocks.length]? = some row) ∧
        (∀ row, t.evidence = row :: s.evidence → b.instances[s.evidence.length]? = some row) ∧
        (∀ row, t.actions = row :: s.actions → b.helpers[s.actions.length]? = some row) := by
  simp only [register,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at built
  obtain ⟨r,origin,_,done,catalog,ok,rfl⟩ := built
  refine ⟨rfl,Option.isSome_iff_exists.mpr ⟨catalog,ok⟩,r,origin,?_⟩
  intro i d pos
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  rw [← List.take_append_drop i ds,List.drop_eq_getElem_cons lt,eq,List.foldlM_append] at done
  obtain ⟨s,prior,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨t,current,tail⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨_,_,prior,current,later State.blocks (fun hit => (adds hit).1) tail _,
    later State.evidence (fun hit => (adds hit).2.1) tail _,
    later State.actions (fun hit => (adds hit).2.2) tail _⟩

#print axioms order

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

#print axioms View.invoke
end No.EventText.Classes.Grouped
