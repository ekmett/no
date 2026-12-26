import ClassEqualitySource
import ModuleClassBundleSound

/- The class, all helpers and every provider originate at their
   lexical positions. For a provider the canonical dictionary also
   has a derivation using only the data available when it was read. -/
namespace No.EventText.ClassUnary
set_option autoImplicit false
open ModuleClassAssembly (Assembly Provider)
open ModuleClassAssembly.Grouped (Origin Written Visible tagged)
open ModuleAssembly (qualify bind)
open Classes (Probe ClassDecl dictionary dictionaryAt)
open Classes.Grouped (Decl)

variable {src : ModuleSource.Source} {a : Assembly}

-- The entire stream, including entries omitted by the graph.
def Projected (rows : List Row) (p : Probe) (providers : List Provider) :=
  ∃ owner d hs ps, rows = (owner,Decl.operation d) :: (hs ++ ps) ∧
    p.name = d.name ∧ p.param = d.param ∧ p.methods = d.methods ∧
    hs.mapM (helper owner d) = some p.helpers ∧
    ps.mapM (provide p.header d) = some providers ∧
    p.instances = providers.map Provider.inst

theorem project_ok {h rows p providers} (ok : project h rows = some (p,providers)) :
    p.header = h ∧ Projected rows p providers := by
  unfold project at ok
  split at ok <;> try contradiction
  rename_i owner d rest
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,helpers,left,ps,right,_,_,done⟩ := ok
  cases done
  refine ⟨rfl,owner,d,_,_,?_,rfl,rfl,rfl,left,right,rfl⟩
  rw [List.takeWhile_append_dropWhile]

def Chronological (src : ModuleSource.Source) (a : Assembly) :=
  ∃ st scope file name goal,
    src.files.foldlM ModuleClassAssembly.Grouped.install {} = some st ∧
    Origin src src.entry st scope file ∧ file.target = some (name,goal) ∧
    a.probe.header = file.prior.header name goal ∧
    a.imports = src.entry.imports ∧
    a.visible = ["nat","int","add","mul"] ++ (file.names.erase name).toList ++ scope.1.map qualify ∧
    Projected (st.reversed.reverse ++ tagged src.entry.owner file) a.probe a.providers

theorem assembled {st : State} (loaded : State.Loaded src.files st)
    (done : finish st src.entry = some a) :
    ModuleClassAssembly.assemble src = some a ∨ Chronological src a := by
  cases st with
  | original st => exact .inl (Option.bind_eq_some_iff.mpr ⟨_,loaded,done⟩)
  | ordered st =>
    right
    change ordered st src.entry = some a at done
    unfold ordered at done
    obtain ⟨_,anon,more⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨s,bound,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨file,parsed,more⟩ := Option.bind_eq_some_iff.mp more
    simp [guard] at anon
    split at more <;> try contradiction
    rename_i name goal target
    obtain ⟨⟨p,providers⟩,hit,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨header,all⟩ := project_ok hit
    have origin : Origin src src.entry st s file :=
      ⟨⟨src.files,loaded,.inr ⟨rfl,rfl,anon,by simp [target]⟩⟩,
        bound,fun _ _ => ModuleAssembly.resolved bound,parsed⟩
    exact ⟨_,_,_,_,_,loaded,origin,target,header,rfl,rfl,all⟩

-- The lexical and canonical dictionary computations give the same
-- carrier, declared type and complete body, including every handler.
def Earlier (src : ModuleSource.Source) (p : Probe) (provider : Provider) :=
  ∃ w : Classes.Grouped.Provider,
    Written src (provider.owner,.instanceRow w) ∧ w.owner = p.name ∧
    w.inst = provider.inst ∧ ∃ result,
    dictionary p provider.inst = some result ∧
    dictionaryAt (.head p.header.families.length) p.header.objects.length
      {p with header := w.context.header "" (.atom 0)} provider.inst = some result

theorem Chronological.origin (built : Chronological src a) :
    a.probe.instances = a.providers.map Provider.inst ∧
    (∀ name ∈ a.visible, Visible src name) ∧
    (∃ owner d, Written src (owner,.operation d) ∧
      a.probe.name = d.name ∧ a.probe.param = d.param ∧ a.probe.methods = d.methods ∧
      ∀ g ∈ a.probe.helpers, Written src (owner,.helperRow ⟨[d.name],g⟩)) ∧
    ∀ p ∈ a.providers, Earlier src a.probe p := by
  obtain ⟨st,s,file,name,goal,loaded,origin,target,_,_,visible,
      owner,d,hs,ps,order,cls,param,methods,helpers,providers,instances⟩ := built
  obtain ⟨names,rows⟩ := ModuleClassAssembly.Grouped.loaded (src:=src) (after:=[])
    (List.append_nil _).symm loaded
  have written : ∀ r ∈ st.reversed.reverse ++ tagged src.entry.owner file, Written src r := by
    intro r present
    rcases List.mem_append.mp present with prior | here
    · exact rows r (List.mem_reverse.mp prior)
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp here
    exact ⟨_,_,_,_,origin,rfl,mem⟩
  rw [order] at written
  obtain ⟨decl,tail⟩ := List.forall_mem_cons.mp written
  obtain ⟨helperRows,instanceRows⟩ := List.forall_mem_append.mp tail
  refine ⟨instances,?_,⟨owner,d,decl,cls,param,methods,?_⟩,?_⟩
  · rw [visible]
    intro x mem
    rcases List.mem_append.mp mem with own|foreign
    · rcases List.mem_append.mp own with prim|localName
      · exact .inl prim
      exact .inr (.inl ⟨st,s,file,_,_,origin,target,by simpa [ne_comm] using localName⟩)
    obtain ⟨⟨m,n⟩,hit,rfl⟩ := List.mem_map.mp foreign
    obtain ⟨direct,provided⟩ := ((Revision.boundNames origin.2.1).1 m n).mp hit
    exact .inr (.inr ⟨m,n,direct,names m n provided,rfl⟩)
  · intro g member
    obtain ⟨⟨unit,row⟩,present,hit⟩ := Classes.mapped_origin helpers member
    cases row with
    | helperRow entry =>
      obtain ⟨owners,body⟩ := entry
      simp [helper,guard,Option.bind_eq_some_iff] at hit
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hit
      exact helperRows _ present
    | _ => contradiction
  · intro p member
    obtain ⟨⟨unit,row⟩,present,hit⟩ := Classes.mapped_origin providers member
    cases row with
    | instanceRow w =>
      obtain ⟨_,eq,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨result,checked,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      simp [guard] at eq
      obtain ⟨canonical,lexical⟩ := Classes.Grouped.checkedDictionary_ok checked
      refine ⟨w,instanceRows _ present,eq.trans cls.symm,rfl,result,?_,?_⟩
      · simpa [dictionary,dictionaryAt,Classes.instanceBodyAt,methods,cls] using canonical
      · simpa [dictionaryAt,Classes.instanceBodyAt,methods,cls] using lexical
    | _ => contradiction

-- Connect the actual installed entry to the exact prefix preceding
-- that provider, including the declaration stream in its home unit.
open ModuleClassAssembly.Grouped (start next)
theorem Earlier.lexical {p : Probe} {provider : Provider} {result}
    (ok : Earlier src p provider) (entry : dictionary p provider.inst = some result) :
    ∃ u st s f before input output w,
      Origin src u st s f ∧ provider.owner = u.owner ∧
      Classes.Grouped.Sequence (next (ModuleAssembly.qualifier u) s) (start u st) before input ∧
      next (ModuleAssembly.qualifier u) s input = some (some (.instanceRow w),output) ∧
      w.owner = p.name ∧ w.inst = provider.inst ∧
      dictionaryAt (.head p.header.families.length) p.header.objects.length
        {p with header := input.prior.header "" (.atom 0)} provider.inst = some result := by
  obtain ⟨w,written,owner,inst,_,same,localEntry⟩ := ok
  cases Option.some.inj (same.symm.trans entry)
  obtain ⟨u,st,s,f,before,input,output,orig,label,seq,atSite,found⟩ := written.context
  exact ⟨_,_,_,_,_,_,_,_,orig,label,seq,found,owner,inst,by rw [atSite]; exact localEntry⟩

#print axioms Earlier.lexical
#print axioms project_ok
#print axioms assembled
#print axioms Chronological.origin
end No.EventText.ClassUnary

namespace No.ClassEqualitySource
set_option autoImplicit false
open EventText
variable {src : ModuleSource.Source}

theorem Request.order (q : Request src) :
    let lowered := q.claim.lower src
    lowered.files = src.files ∧ lowered.entry.imports = src.entry.imports ∧
    lowered.entry.opens = src.entry.opens ∧
    lowered.entry.tokens = q.claim.members ++ ["%synth",q.claim.name,":",q.claim.carrier,";"] ∧
    q.assembly.probe.instances = q.assembly.providers.map ModuleClassAssembly.Provider.inst ∧
    ∀ p ∈ q.assembly.providers, ModuleClassAssembly.Provided lowered p ∨
      ClassUnary.Earlier lowered q.assembly.probe p := by
  intro lowered
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rcases ClassUnary.assembled (src:=lowered) q.loaded q.assembled with original | chronological
  · exact ⟨ModuleClassAssembly.instances original,
      fun p hp => .inl (ModuleClassAssembly.provided original p hp)⟩
  obtain ⟨order,_,_,earlier⟩ := chronological.origin
  exact ⟨order,fun p hp => .inr (earlier p hp)⟩

#print axioms Request.order
end No.ClassEqualitySource
