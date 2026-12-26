import ModuleClassClosed
import ClassCertificate

/- Relate the evidence in the expanded terminal to the original provider
   in source order, including its typed body at the actual graph site. -/
namespace No.EventText.ModuleClassClosed
open ModuleClassAssembly (Assembly Provider)
open Classes (ProbeCertificate dictionary instanceName)
open Eliminators (refs Ref)
open Explicit (Raw)
open IndexPositive

variable {dag : String} {a : Assembly} {src : ModuleSource.Source}

def Registered (c : ProbeCertificate dag) (i : Nat) (p : Provider)
    (carrier : Nat) (dict : Classes.Entry) :=
  c.input.instances[i]? = some p.inst ∧
  c.input.header.atoms[carrier]? = some p.inst.carrier ∧
  dictionary c.input p.inst = some (carrier,dict) ∧
  (carrier,first c.registration+i,dict.2) ∈ c.registration.instances

private theorem registered (c : ProbeCertificate dag)
    (order : c.input.instances = a.providers.map Provider.inst)
    {p : Provider} {i : Nat} (atSlot : a.providers[i]? = some p) :
    ∃ carrier dict, Registered c i p carrier dict := by
  have srcSlot : c.input.instances[i]? = some p.inst := by simp [order,atSlot]
  obtain ⟨_,_,_,reg⟩ := c.ordered
  obtain ⟨⟨carrier,dict⟩,built,slot⟩ := mapped_slot reg.instances srcSlot
  refine ⟨carrier,dict,srcSlot,?_,built,?_⟩
  · unfold dictionary at built
    obtain ⟨_,index,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨bound,value,_⟩ := List.findIdx?_eq_some_iff_getElem.mp index
    rw [List.getElem?_eq_getElem bound,beq_iff_eq.mp value]
  · rw [reg.terms]
    refine List.mem_map.mpr ⟨((carrier,dict),first c.registration+i),?_,rfl⟩
    exact List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
      ⟨Nat.le_add_right _ _,by simpa [first] using slot⟩

private theorem live (c : ProbeCertificate dag) {i p carrier dict}
    (reg : Registered c i p carrier dict)
    (site : first c.registration+i ∈ c.sites.map BodySite.slot) :
    ∃ k ∈ c.sites, Nonempty (Classes.Body c.verified.state (first c.registration+i,dict.2) k) := by
  have hit : (carrier,first c.registration+i,dict.2) ∈ (c.registration.reached c.sites).instances :=
    List.mem_filter.mpr ⟨reg.2.2.2,by simp [Std.HashSet.contains_ofList,site]⟩
  exact c.verified.checked.declared (List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.snd) hit))

theorem verified {t : Index.Ty} (ok : verify a dag = some t) :
    ∃ (c : ProbeCertificate dag) (body : Raw),
      c.input = a.probe ∧ c.verified.state.goal = t ∧
      c.graph.expand 256 c.graph.root = some body ∧
      Scoped a c.registration c.graph c.sites body ∧
      Classes.Coherent (c.registration.reached c.sites) 0 c.verified.checked.caller.term ∧
      Usage.run c.verified.checked.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning c.registration.header v R ρ t δ μ) ∧
      blocked c.registration.header t = false := by
  obtain ⟨pass,r,g,sites,body,built,read,expanded,scope⟩ := verify_iff.mp ok
  obtain ⟨c,input,goal,checked⟩ := Classes.checkedProbe pass
  have same := c.registered
  rw [input,built] at same
  cases Option.some.inj same
  cases Option.some.inj (read.symm.trans c.decoded)
  exact ⟨c,body,input,goal,expanded,scope,checked⟩

-- Every provider is typed, even one from an indirect import whose
-- dictionary has no declaration row in this graph.
theorem providers (c : ProbeCertificate dag)
    (order : c.input.instances = a.providers.map Provider.inst)
    {p : Provider} {i : Nat} (slot : a.providers[i]? = some p) :
    ∃ carrier dict, Registered c i p carrier dict ∧
      ∃ g j, Nonempty (Classes.Definition c.verified.state (first c.registration+i,dict.2) g j) := by
  obtain ⟨carrier,dict,reg⟩ := registered c order slot
  exact ⟨carrier,dict,reg,c.verified.checked.definition
    (List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.snd) reg.2.2.2))⟩

-- A dictionary cannot be admitted by an ordinary name lookup. Its
-- carrier, anonymous name and body all come from one source position.
def Origin (src : ModuleSource.Source) (a : Assembly) (decl : Classes.ClassDecl)
    (c : ProbeCertificate dag) (key : Nat) (n : String) : Prop :=
  ((¬ (key % 3 = 2 ∧ first c.registration ≤ key / 3)) ∧ ModuleClassAssembly.Visible src n) ∨
  ∃ i p carrier dict, key = objectKey (first c.registration+i) ∧
    a.providers[i]? = some p ∧ ModuleClassAssembly.ProvidedFor src decl p ∧
    Direct src.entry.imports p ∧
    n = instanceName c.input.name p.inst.carrier ∧ Registered c i p carrier dict ∧
    ∃ k ∈ c.sites, Nonempty (Classes.Body c.verified.state (first c.registration+i,dict.2) k)

private theorem origin (c : ProbeCertificate dag) (built : ModuleClassAssembly.assemble src = some a)
    {decl : Classes.ClassDecl} (provided : ∀ p ∈ a.providers, ModuleClassAssembly.ProvidedFor src decl p)
    (input : c.input = a.probe) {key n} (allowed : Allowed a c.registration c.sites key n) :
    Origin src a decl c key n := by
  unfold Allowed at allowed
  split at allowed
  · rename_i evidence
    obtain ⟨site,p,atSlot,direct,label⟩ := allowed
    have order : c.input.instances = a.providers.map Provider.inst := by
      rw [input,ModuleClassAssembly.instances built]
    obtain ⟨carrier,dict,reg⟩ := registered c order atSlot
    rw [ModuleClassAssembly.imports built] at direct
    rw [← input] at label
    have slot : first c.registration + (key / 3 - first c.registration) = key / 3 :=
      Nat.add_sub_of_le evidence.2
    exact .inr ⟨_,p,carrier,dict,by rw [slot,objectKey]; omega,
      atSlot,provided p (List.mem_of_getElem? atSlot),direct,label,reg,
      live c reg (by rw [slot]; exact site)⟩
  · exact .inl ⟨by assumption,ModuleClassAssembly.assembled built n allowed⟩

theorem checkedSource {stem : String} {entry : ModuleSource.Unit} {files : List ModuleSource.Unit}
    (ok : (ModuleSource.assemble stem entry files).any (fun src => check src dag) = true) :
    ∃ (src : ModuleSource.Source) (a : Assembly) (decl : Classes.ClassDecl)
        (c : ProbeCertificate dag) (body : Raw),
      ModuleSource.assemble stem entry files = some src ∧
      ModuleSource.Ordered stem entry files src ∧ src.files.Perm files ∧
      ModuleClassAssembly.assemble src = some a ∧ c.input = a.probe ∧
      ModuleClassAssembly.Declared src decl ∧
      c.input.name = decl.name ∧ c.input.param = decl.param ∧
      c.input.methods = decl.methods ∧ c.input.helpers = decl.helpers ∧
      c.input.instances = a.providers.map Provider.inst ∧
      (c.registration.instances.map Prod.fst).Nodup ∧
      (∀ i p, a.providers[i]? = some p → ModuleClassAssembly.ProvidedFor src decl p ∧
        ∃ carrier dict, Registered c i p carrier dict ∧
          ∃ g j, Nonempty (Classes.Definition c.verified.state (first c.registration+i,dict.2) g j)) ∧
      c.graph.expand 256 c.graph.root = some body ∧
      (∀ ref ∈ refs 0 body, ∃ key n, ref = Ref.global key ∧
        ModuleClosed.name c.registration.header c.graph key = some n ∧ Origin src a decl c key n) ∧
      Classes.Coherent (c.registration.reached c.sites) 0 c.verified.checked.caller.term ∧
      Usage.run c.verified.checked.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning c.registration.header v R ρ c.verified.state.goal δ μ) ∧
      blocked c.registration.header c.verified.state.goal = false := by
  obtain ⟨src,read,pass⟩ := (Option.any_eq_true _ _).mp ok
  have order := ModuleSource.ordered read
  obtain ⟨a,built,_,ok⟩ := check_iff.mp pass
  obtain ⟨c,body,input,rfl,expanded,scope,checked⟩ := verified ok
  have instances : c.input.instances = a.providers.map Provider.inst := by
    rw [input,ModuleClassAssembly.instances built]
  obtain ⟨decl,source,name,param,methods,helpers,provided⟩ := ModuleClassAssembly.declared built
  rw [← input] at name param methods helpers
  refine ⟨src,a,decl,c,body,read,order,order.perm,built,input,source,name,param,
    methods,helpers,instances,c.verified.checked.keys,?_,expanded,?_,checked⟩
  · intro i p slot
    exact ⟨provided p (List.mem_of_getElem? slot),providers c instances slot⟩
  · intro ref hit
    obtain ⟨key,n,global,resolved,allowed⟩ := scope ref hit
    exact ⟨key,n,global,resolved,origin c built provided input allowed⟩

#print axioms checkedSource
#print axioms providers
#print axioms verified
end No.EventText.ModuleClassClosed
