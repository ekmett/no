import ModuleAssembly
import ClassSource

/- Read ordinary data, a single class with its helpers, and anonymous
   instances in the original files. A dictionary is identified by its
   place in source order and retains the owner of its instance block. -/
namespace No.EventText.ModuleClassAssembly
open ModuleAssembly (Exports Scope qualifier qualify resolve bind Allowed resolved)
open Classes (Probe Instance Field Arm)
set_option autoImplicit false

structure Provider where
  owner : Option String
  inst : Instance

structure Assembly where
  probe : Probe
  visible : List String
  providers : List Provider
  imports : List String

-- Resolve the label independently of local variables. The right-hand
-- side sees the pattern binders and equation arguments before any open.
private def arm (scope : Scope) (pre : String) (args : List String) (a : Arm) : Option Arm := do
  let name ← resolve scope pre a.name
  let body ← ModuleAssembly.resolveTerms scope pre (a.vars ++ args) a.body
  return ⟨name,a.vars,body⟩

private def field (scope : Scope) (pre : String) (f : Field) : Option Field := do
  match f.caseBody with
  | some c =>
    let arms ← c.arms.mapM (arm scope pre f.args)
    return { f with caseBody := some { c with arms } }
  | none =>
    let terms ← if f.args.isEmpty then ModuleAssembly.resolveBody scope pre f.body
      else ModuleAssembly.resolveTerms scope pre f.args f.body
    return { f with body := terms }

open Classes (ClassDecl readClass readInstances)

structure State where
  prior : SignaturePrefix := {}
  exports : Exports := []
  decl : Option ClassDecl := none
  reversed : List Provider := []

structure Preamble where
  state : SignaturePrefix
  names : Std.HashSet String
  target : Option (String × Form)
  declared : Option ClassDecl
  tail : List String

-- Class signatures and instance heads only inspect the available data
-- tables. An actual target is mandatory in finish and forbidden in install.
private def context (p : SignaturePrefix) : Header := p.header "" (.atom 0)

def preamble (st : State) (u : ModuleSource.Unit) (s : Scope) : Option Preamble := do
  let pre := qualifier u
  let (members,goal) := u.tokens.span (· != "%synth")
  let (ordinary,rest) := members.span fun x => x != "%class" && x != "%instance"
  let data ← readSegment false false true (ordinary ++ goal) st.prior pre (resolve s pre)
  let (decl,state,names,tail) ← if rest.head? == some "%class" then do
      guard st.decl.isNone
      let (c,budget,tail) ← readClass (context data.state) rest pre (resolve s pre)
        (field s pre) data.state.budget
      guard (c.names.all fun n => !data.names.contains n)
      let count := data.state.count + c.names.length
      guard (count ≤ 4096)
      pure (some c,{data.state with budget,count},data.names.insertMany c.names,tail)
    else pure (none,data.state,data.names,rest)
  guard (s.2.all fun p => !names.contains p.2)
  return ⟨state,names,data.target,decl,tail⟩

structure File extends Preamble where
  instances : List Instance

def read (st : State) (u : ModuleSource.Unit) (s : Scope) : Option File := do
  let head ← preamble st u s
  match st.decl.or head.declared with
  | none =>
    guard head.tail.isEmpty
    return ⟨head,[]⟩
  | some c =>
    let pre := qualifier u
    let (instances,rest) ← readInstances (context head.state) c head.tail (resolve s pre) (field s pre)
    guard rest.isEmpty
    return ⟨head,instances⟩

def install (st : State) (u : ModuleSource.Unit) : Option State := do
  let some m := u.owner | failure
  guard (LFSyntax.identifier m && (st.exports.lookup m).isNone)
  let s ← bind st.exports u
  let file ← read st u s
  guard file.target.isNone
  return ⟨file.state,(m,file.names.toList) :: st.exports,st.decl.or file.declared,
    (file.instances.map (Provider.mk u.owner)).reverse ++ st.reversed⟩

def finish (st : State) (u : ModuleSource.Unit) : Option Assembly := do
  guard u.owner.isNone
  let s ← bind st.exports u
  let file ← read st u s
  let some (name,goal) := file.target | failure
  let c ← st.decl.or file.declared
  let providers := st.reversed.reverse ++ file.instances.map (Provider.mk u.owner)
  let instances := providers.map Provider.inst
  guard (!instances.isEmpty && decide (instances.length ≤ 4096))
  guard (instances.map Instance.carrier).Nodup
  let probe := Probe.mk (file.state.header name goal) c.name c.param c.methods c.helpers instances
  let visible := ["nat","int","add","mul"] ++ (file.names.erase name).toList ++ s.1.map qualify
  return ⟨probe,visible,providers,u.imports⟩

def assemble (src : ModuleSource.Source) : Option Assembly := do
  let st ← src.files.foldlM install {}
  finish st src.entry

variable {src : ModuleSource.Source} {a : Assembly}

private theorem final_read (ok : assemble src = some a) :
    ∃ st s f name goal c,
      src.files.foldlM install {} = some st ∧ src.entry.owner = none ∧
      bind st.exports src.entry = some s ∧ read st src.entry s = some f ∧
      f.target = some (name,goal) ∧ (st.decl.or f.declared) = some c ∧
      a.visible = ["nat","int","add","mul"] ++ (f.names.erase name).toList ++ s.1.map qualify ∧
      a.providers = st.reversed.reverse ++ f.instances.map (Provider.mk src.entry.owner) ∧
      a.probe = ⟨f.state.header name goal,c.name,c.param,c.methods,c.helpers,
        a.providers.map Provider.inst⟩ ∧ a.imports = src.entry.imports := by
  obtain ⟨st,loaded,last⟩ := Option.bind_eq_some_iff.mp ok
  simp [finish,guard,Option.bind_eq_some_iff] at last
  obtain ⟨anon,q,o,linked,file,checked,last⟩ := last
  split at last <;> try contradiction
  rename_i name goal target
  obtain ⟨c,cls,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp last
  cases last
  exact ⟨st,(q,o),file,name,goal,c,loaded,anon,linked,checked,target,cls,rfl,rfl,by simp,rfl⟩

theorem instances (ok : assemble src = some a) : a.probe.instances = a.providers.map Provider.inst := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,probe,_⟩ := final_read ok
  rw [probe]

theorem imports (ok : assemble src = some a) : a.imports = src.entry.imports := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := final_read ok
  exact eq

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

def Declared (src : ModuleSource.Source) (c : ClassDecl) : Prop :=
  ∃ u st s f, Origin src u st s f ∧ f.declared = some c

private theorem preamble_read {u : ModuleSource.Unit} {st : State} {s : Scope} {f : File}
    (checked : read st u s = some f) : preamble st u s = some f.toPreamble := by
  obtain ⟨head,_,last⟩ := Option.bind_eq_some_iff.mp checked
  split at last
  · obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp last
    cases last
    assumption
  simp [guard,Option.bind_eq_some_iff] at last
  obtain ⟨_,_,_,_,rfl⟩ := last
  assumption

private structure Lexical (u : ModuleSource.Unit) (s : Scope) (f : Preamble) : Prop where
  constant : ∀ x ∈ f.names, LFSyntax.constantName x = true
  target : ∀ x t, f.target = some (x,t) → ∃ y, LFSyntax.constantName y = true ∧
    x = qualifier u ++ y
  fresh : ∀ p ∈ s.2, p.2 ∉ f.names
  declared : ∀ c, f.declared = some c →
    ∃ h tokens lookup body budget left rest,
      Classes.readClass h tokens (qualifier u) lookup body budget = some (c,left,rest)

private theorem lexical {u : ModuleSource.Unit} {st : State} {s : Scope} {f : File}
    (checked : read st u s = some f) : Lexical u s f.toPreamble := by
  have result := preamble_read checked
  simp only [preamble,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at result
  obtain ⟨data,segment,last⟩ := result
  obtain ⟨names,target⟩ := readSegment_names segment
  split at last <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at last
  · obtain ⟨_,_,⟨d,left,rest⟩,cls,_,_,_,_,_,rfl,_,opened,last⟩ := last
    rw [← last]
    refine ⟨?_,target,?_,?_⟩
    · intro x hit
      rcases Std.HashSet.mem_insertMany_list.mp hit with localName|member
      · exact names _ localName
      · exact (Classes.readClass_names cls).1 x (List.contains_iff_mem.mp member)
    · simpa [guard,Bool.eq_false_iff,← Std.HashSet.mem_iff_contains] using opened
    · intro c same
      cases same
      exact ⟨_,_,_,_,_,_,_,cls⟩
  · obtain ⟨_,rfl,_,opened,last⟩ := last
    rw [← last]
    refine ⟨names,target,?_,by simp⟩
    simpa [guard,Bool.eq_false_iff,← Std.HashSet.mem_iff_contains] using opened

theorem Declared.readClass {c : ClassDecl} (ok : Declared src c) :
    ∃ u h tokens lookup body budget left rest,
      Classes.readClass h tokens (qualifier u) lookup body budget = some (c,left,rest) := by
  obtain ⟨u,st,s,f,origin,decl⟩ := ok
  exact ⟨u,(lexical origin.2.2.2).declared c decl⟩

#print axioms Declared.readClass

def ProvidedFor (src : ModuleSource.Source) (c : ClassDecl) (p : Provider) : Prop :=
  ∃ u st s f, Origin src u st s f ∧ p.owner = u.owner ∧ p.inst ∈ f.instances ∧
    st.decl.or f.declared = some c ∧
    readInstances (context f.state) c f.tail (resolve s (qualifier u)) (field s (qualifier u)) =
      some (f.instances,[]) ∧
    ∃ cls carrier, Allowed st.exports u cls c.name ∧ Allowed st.exports u carrier p.inst.carrier ∧
      ∃ d ∈ f.state.registry.blocks, d.name = p.inst.carrier ∧ d.params = []

def Provided (src : ModuleSource.Source) (p : Provider) : Prop :=
  ∃ c, Declared src c ∧ ProvidedFor src c p

private theorem origin_instance {u : ModuleSource.Unit} {st : State} {s : Scope} {f : File}
    {p : Provider} (origin : Origin src u st s f)
    (hit : p ∈ f.instances.map (Provider.mk u.owner)) :
    ∃ c, st.decl.or f.declared = some c ∧ ProvidedFor src c p := by
  obtain ⟨inst,mem,rfl⟩ := List.mem_map.mp hit
  have readFile := origin.2.2.2
  obtain ⟨head,_,last⟩ := Option.bind_eq_some_iff.mp readFile
  split at last
  · obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp last
    cases last
    contradiction
  rename_i c cls
  simp [guard,Option.bind_eq_some_iff] at last
  obtain ⟨_,_,blocks,rfl,rfl⟩ := last
  obtain ⟨x,y,owner,carrier,d,prior,valid⟩ := Classes.readInstances_ok blocks mem
  exact ⟨c,cls,u,st,s,_,origin,rfl,mem,cls,blocks,x,y,
    resolved origin.2.1 owner,resolved origin.2.1 carrier,d,
    List.mem_reverse.mp prior,valid⟩

private structure Loaded (src : ModuleSource.Source) (st : State) : Prop where
  exported : ∀ m n, n ∈ (st.exports.lookup m).getD [] →
    LFSyntax.identifier m = true ∧ Exported src m n
  declared : ∀ c, st.decl = some c → Declared src c
  provided : ∀ p ∈ st.reversed, ∃ c, st.decl = some c ∧ ProvidedFor src c p

private theorem declared_at {u : ModuleSource.Unit} {st : State} {s : Scope} {f : File}
    (loaded : Loaded src st) (origin : Origin src u st s f)
    {c : ClassDecl} (eq : st.decl.or f.declared = some c) : Declared src c := by
  cases h : st.decl with
  | none =>
    rw [h] at eq
    exact ⟨u,st,s,f,origin,eq⟩
  | some d =>
    rw [h] at eq
    cases eq
    exact loaded.declared _ h

private theorem installed {files after : List ModuleSource.Unit} {st : State}
    (cut : src.files = files ++ after) (loaded : files.foldlM install {} = some st) :
    Loaded src st := by
  rw [← List.reverse_reverse files] at loaded cut
  generalize files.reverse = rev at loaded cut
  induction rev generalizing st after with
  | nil =>
    cases loaded
    constructor <;> simp
  | cons unit rev ih =>
    rw [List.reverse_cons,List.foldlM_append] at loaded
    obtain ⟨pre,before,last⟩ := Option.bind_eq_some_iff.mp loaded
    simp only [List.foldlM_cons,List.foldlM_nil,bind_pure] at last
    unfold install at last
    split at last <;> try contradiction
    rename_i owner who
    simp [guard,Option.bind_eq_some_iff] at last
    obtain ⟨valid,q,o,linked,file,checked,done,rfl⟩ := last
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at cut
    have prior := ih before cut
    have origin : Origin src unit pre (q,o) file :=
      ⟨⟨rev.reverse,before,.inl ⟨owner,after,cut,who,done⟩⟩,linked,fun _ _ => resolved linked,checked⟩
    constructor
    · intro m n hit
      by_cases eq : m = owner
      · subst m
        exact ⟨valid.1,unit,pre,(q,o),file,origin,who,by simpa using hit⟩
      have ne : (m == owner) = false := by simp [eq]
      exact prior.exported m n (by simpa [List.lookup_cons,ne] using hit)
    · exact fun _ eq => declared_at prior origin eq
    · intro p hit
      rcases List.mem_append.mp hit with here | earlier
      · exact origin_instance origin (List.mem_reverse.mp here)
      obtain ⟨c,eq,orig⟩ := prior.provided p earlier
      exact ⟨c,by simp [eq],orig⟩

-- A visible declaration can be written canonically in the anonymous
-- entry. Local names cannot collide with an open. A foreign canonical
-- name is checked against the actual list of direct qualifications.
theorem names {st : State} {s : Scope} (checked : assemble src = some a)
    (files : src.files.foldlM install {} = some st)
    (scope : bind st.exports src.entry = some s) :
    LFSyntax.constantName a.probe.header.name = true ∧
    ∀ x ∈ a.visible, x ∉ ["nat","int","add","mul"] →
      LFReference.Valid x ∧ resolve s (qualifier src.entry) x = some x := by
  obtain ⟨ctx,sc,f,name,goal,_,loaded,anon,linked,readFile,target,_,visible,_,probe,_⟩ :=
    final_read checked
  cases Option.some.inj (files.symm.trans loaded)
  cases Option.some.inj (scope.symm.trans linked)
  have pre : qualifier src.entry = "" := by simp [qualifier,anon]
  have file := lexical readFile
  constructor
  · obtain ⟨short,ok,eq⟩ := file.target _ _ target
    rw [probe]
    change LFSyntax.constantName name = true
    simpa [eq,pre] using ok
  rw [visible]
  intro x mem external
  rcases List.mem_append.mp mem with own|foreign
  · have here : x ∈ f.names := by
      have localName := (List.mem_append.mp own).resolve_left external
      exact (Std.HashSet.mem_erase.mp (Std.HashSet.mem_toList.mp localName)).2
    have clean := file.constant x here
    have closed : s.2.find? (·.2 == x) = none := by
      apply List.find?_eq_none.mpr
      intro p hit eq
      exact file.fresh p hit (beq_iff_eq.mp eq ▸ here)
    exact ⟨.inl clean,by simp [resolve,LFReference.single clean,pre,closed]⟩
  · obtain ⟨⟨m,n⟩,hit,rfl⟩ := List.mem_map.mp foreign
    have prior := installed (src:=src) (after:=[]) (List.append_nil _).symm files
    have available := (((Revision.boundNames scope).1 m n).mp hit).2
    obtain ⟨owner,_,_,_,_,origin,_,localName⟩ := prior.exported m n available
    have clean := (lexical origin.2.2.2).constant n localName
    exact ⟨.inr ⟨m,n,rfl,owner,clean⟩,
      by simp [resolve,qualify,LFReference.split owner clean,hit]⟩

#print axioms names

theorem assembled (ok : assemble src = some a) : ∀ x ∈ a.visible, Visible src x := by
  obtain ⟨st,s,f,name,goal,_,loaded,anon,linked,checked,target,_,visible,_⟩ := final_read ok
  rw [visible]
  intro x hit
  rcases List.mem_append.mp hit with own | imported
  · rcases List.mem_append.mp own with builtin | localName
    · exact .inl builtin
    have origin : Origin src src.entry st s f :=
      ⟨⟨src.files,loaded,.inr ⟨rfl,rfl,anon,by simp [target]⟩⟩,linked,fun _ _ => resolved linked,checked⟩
    exact .inr (.inl ⟨st,s,f,name,goal,origin,target,by simpa [ne_comm] using localName⟩)
  obtain ⟨⟨m,n⟩,present,rfl⟩ := List.mem_map.mp imported
  obtain ⟨direct,decl⟩ := ((Revision.boundNames linked).1 m n).mp present
  have prior := installed (src := src) (after := []) (List.append_nil _).symm loaded
  exact .inr (.inr ⟨m,n,direct,(prior.exported m n decl).2,rfl⟩)

-- Every dictionary used the same class and the very same method order
-- as the final probe, even if the unit supplied no public names.
theorem declared (ok : assemble src = some a) :
    ∃ c, Declared src c ∧ a.probe.name = c.name ∧ a.probe.param = c.param ∧
      a.probe.methods = c.methods ∧ a.probe.helpers = c.helpers ∧
      ∀ p ∈ a.providers, ProvidedFor src c p := by
  obtain ⟨st,s,f,_,_,c,loaded,anon,linked,checked,target,cls,_,providers,probe,_⟩ := final_read ok
  have prior := installed (src := src) (after := []) (List.append_nil _).symm loaded
  have origin : Origin src src.entry st s f :=
    ⟨⟨src.files,loaded,.inr ⟨rfl,rfl,anon,by simp [target]⟩⟩,linked,fun _ _ => resolved linked,checked⟩
  rw [probe,providers]
  refine ⟨c,declared_at prior origin cls,rfl,rfl,rfl,rfl,?_⟩
  intro p hit
  rcases List.mem_append.mp hit with earlier | here
  · obtain ⟨d,eq,provided⟩ := prior.provided p (List.mem_reverse.mp earlier)
    rw [eq] at cls
    cases cls
    exact provided
  obtain ⟨d,eq,provided⟩ := origin_instance origin here
  cases Option.some.inj (eq.symm.trans cls)
  exact provided

theorem provided (ok : assemble src = some a) : ∀ p ∈ a.providers, Provided src p := by
  obtain ⟨c,orig,_,_,_,_,all⟩ := declared ok
  exact fun p hit => ⟨c,orig,all p hit⟩

private theorem field_arm {scope pre rhs f c a}
    (read : field scope pre rhs = some f) (body : f.caseBody = some c) (mem : a ∈ c.arms) :
    ∃ b x, rhs.caseBody = some b ∧ b.subject = c.subject ∧ rhs.args = f.args ∧
      x ∈ b.arms ∧ resolve scope pre x.name = some a.name ∧ x.vars = a.vars ∧
      ModuleAssembly.resolveTerms scope pre (x.vars ++ rhs.args) x.body = some a.body := by
  cases hit : rhs.caseBody with
  | some b =>
    simp [field,hit,Option.bind_eq_some_iff] at read
    obtain ⟨arms,mapped,rfl⟩ := read
    cases body
    obtain ⟨x,present,ok⟩ := Classes.mapped_origin mapped mem
    simp [arm,Option.bind_eq_some_iff] at ok
    obtain ⟨_,label,_,terms,rfl⟩ := ok
    exact ⟨b,x,rfl,rfl,rfl,present,label,rfl,terms⟩
  | none =>
    simp [field,hit] at read
    split at read <;> simp [Option.bind_eq_some_iff] at read <;>
      obtain ⟨_,_,rfl⟩ := read <;> simp at body

-- Recover the original arm in the provider's instance block. The class
-- fixes the field index, but only the provider's imports can qualify its
-- constructor and the free names of its right-hand side.
theorem provided_arm {cls : ClassDecl} {p : Provider} {i : Nat} {label : String}
    {f : Field} {c : Classes.CaseBody} {a : Arm}
    (given : ProvidedFor src cls p) (method : cls.labels[i]? = some label)
    (selected : p.inst.fields[i]? = some f) (body : f.caseBody = some c) (mem : a ∈ c.arms) :
    ∃ u st s file blocks written rhs b x,
      Origin src u st s file ∧ p.owner = u.owner ∧
      Classes.instanceBlocks file.tail = some (blocks,[]) ∧ written ∈ blocks ∧
      resolve s (qualifier u) written.owner = some cls.name ∧
      resolve s (qualifier u) written.carrier = some p.inst.carrier ∧
      written.rows.lookup label = some rhs ∧ rhs.caseBody = some b ∧
      b.subject = c.subject ∧ rhs.args = f.args ∧ x ∈ b.arms ∧
      Allowed st.exports u x.name a.name ∧ x.vars = a.vars ∧
      ModuleAssembly.resolveTerms s (qualifier u) (x.vars ++ rhs.args) x.body = some a.body := by
  obtain ⟨u,st,s,file,origin,owner,inst,_,read,_⟩ := given
  obtain ⟨blocks,written,decoded,present,clsHere,carrier,_,fields⟩ :=
    Classes.readInstances_fields read inst
  obtain ⟨rhs,_,lookup,qualified,slot⟩ := fields i label method
  cases Option.some.inj (slot.symm.trans selected)
  obtain ⟨b,x,wrote,subject,args,has,hit,vars,terms⟩ := field_arm qualified body mem
  exact ⟨u,st,s,file,blocks,written,rhs,b,x,origin,owner,decoded,present,clsHere,carrier,
    lookup,wrote,subject,args,has,resolved origin.2.1 hit,vars,terms⟩

-- Even when the argument shadows an opened constructor, the label
-- denotes that constructor. A qualified private label cannot resolve.
#guard Id.run do
  let names := [("m","tag"),("m","v")]
  let qualifyArm := arm (names,names) "p::" ["tag"]
  let some branch := qualifyArm ⟨"tag",["v"],["tag","v","m::v"]⟩ | return false
  return branch.name == "m::tag" && branch.body == ["tag","v","m::v"] &&
    (qualifyArm ⟨"private::tag",[],["tag"]⟩).isNone &&
    (qualifyArm ⟨"tag",[],["private::v"]⟩).isNone

#print axioms provided_arm
#print axioms instances
#print axioms imports
#print axioms assembled
#print axioms declared
#print axioms provided
end No.EventText.ModuleClassAssembly
