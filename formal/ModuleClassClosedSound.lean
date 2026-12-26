import ModuleClassClosed
import ClassCertificate

namespace No.EventText.ModuleClassClosed.Forcing
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (refs Ref apps)

-- Equal rigid heads at equal arities. A true flag requires an aligned
-- occurrence of this binder opposite this bare carrier.
set_option autoImplicit true in
inductive Rigid (i k : Nat) : Form → Form → Bool → Prop where
  | head : Rigid i k (.head h) (.head h) false
  | nat : Rigid i k f g b → Rigid i k (.natArg f x) (.natArg g y) b
  | earlier : Rigid i k f g b → Rigid i k (.tyArg f x) (.tyArg g y) b
  | here : Rigid i k f g b → Rigid i k (.tyArg f (.bound i)) (.tyArg g (.atom k)) true
  | nested : Rigid i k f g b → Rigid i k x y true → Rigid i k (.tyArg f x) (.tyArg g y) true

private theorem rigid {i k : Nat} {f g : Form} {b : Bool}
    (ok : aligned i k f g = some b) : Rigid i k f g b := by
  induction f,g using aligned.induct generalizing b with
  | case1 m n same =>
    obtain rfl := beq_iff_eq.mp same
    simp [aligned] at ok
    exact ok ▸ .head
  | case2 m n diff => simp [aligned,diff] at ok
  | case3 _ _ _ _ ih => exact .nat (ih ok)
  | case4 f x g y left right =>
    rw [aligned] at ok
    obtain ⟨v,known,last⟩ := Option.bind_eq_some_iff.mp ok
    cases last
    have prior := left known
    by_cases hit : x == .bound i && y == .atom k
    · obtain ⟨rfl,rfl⟩ := (show x = .bound i ∧ y = .atom k by simpa using hit)
      simpa using Rigid.here prior
    · simp only [Bool.not_eq_true] at hit
      simp only [hit,Bool.or_false]
      cases h : aligned i k x y with
      | none => simpa using Rigid.earlier (x:=x) (y:=y) prior
      | some flag =>
        cases flag
        · simpa using Rigid.earlier (x:=x) (y:=y) prior
        · simpa using Rigid.nested prior (right h)
  | case5 f g h1 h2 h3 => rw [aligned.eq_4 _ _ _ _ h1 h2 h3] at ok; contradiction

def Fixes (parent child : Form) (n m k arity : Nat) : Prop :=
  ∃ named q domain tail rest body result,
    after n parent = some (.arr named q domain tail) ∧
    child = .all true rest ∧ dictionaries arity rest = some body ∧
    after m body = some result ∧
    ((result = .bound (m+arity) ∧ domain = .atom k) ∨ Rigid (m+arity) k result domain true)

theorem atArg_ok {a b : Form} {n m k arity : Nat} (ok : atArg a b n m k arity) :
    Fixes a b n m k arity := by
  unfold atArg at ok
  split at ok <;> try contradiction
  next domain rest outer =>
    split at ok <;> try contradiction
    rename_i result inner
    obtain ⟨body,hidden,visible⟩ := Option.bind_eq_some_iff.mp inner
    exact ⟨_,_,_,_,_,_,_,outer,rfl,hidden,visible,(Bool.or_eq_true_iff.mp ok).imp
      (fun eq => by simpa using eq)
      (fun h => rigid ((Option.getD_eq_iff.mp h).resolve_right (by simp)))⟩

private theorem supplied {f : Raw} {p n : Nat} (ok : outer f = some (p,n)) :
    ∃ xs, f = apps (.atom p) xs ∧ xs.length = n := by
  induction f using outer.induct generalizing n with
  | case1 k => cases ok; exact ⟨[],rfl,rfl⟩
  | case2 f x ih =>
    obtain ⟨⟨q,d⟩,atHead,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨args,rfl,rfl⟩ := ih atHead
    exact ⟨args ++ [x],by simp [apps],by simp⟩
  | case3 t h1 h2 => rw [outer.eq_3 _ h1 h2] at ok; contradiction

private theorem applied {x : Raw} {k c d m : Nat} (ok : inner x = some (k,c,d,m)) :
    ∃ ys, x = apps (.app (.app (.atom k) (.atom c)) (.atom d)) ys ∧ ys.length = m := by
  induction x using inner.induct generalizing m with
  | case1 => cases ok; exact ⟨[],rfl,rfl⟩
  | case2 f x neq ih =>
    rw [inner.eq_2 _ _ neq] at ok
    obtain ⟨⟨k,c,d,n⟩,atHead,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨args,rfl,rfl⟩ := ih atHead
    exact ⟨args ++ [x],by simp [apps],by simp⟩
  | case3 t h1 h2 => rw [inner.eq_3 _ h1 h2] at ok; contradiction

/-- The carrier is authorized at exactly the first inner argument.
    The declared domain and result are compared before substitutions. -/
def Forced (t : Table) (f x : Raw) : Prop :=
  ∃ parent child carrier dict xs ys pn cn name a b q,
    f = apps (.atom (objectKey parent)) xs ∧
    x = apps (.app (.app (.atom (objectKey child)) (.atom (3*carrier))) (.atom dict)) ys ∧
    t.decls[parent]? = some (pn,a) ∧ t.decls[child]? = some (cn,b) ∧
    t.atoms[carrier]? = some name ∧ 2 ≤ carrier ∧
    (t.ordinary parent ∨ ∃ n, t.arity parent = some n ∧ n + 1 ≤ xs.length) ∧
    t.arity child = some (q+1) ∧ q ≤ ys.length ∧
    pn ∈ t.names ∧ cn ∈ t.names ∧ name ∉ t.names ∧
    Fixes a b xs.length (ys.length-q) carrier (q+1)

theorem permitted_ok {t : Table} {f x : Raw} (hit : permitted t f x) : Forced t f x := by
  unfold permitted at hit
  split at hit <;> try contradiction
  rename_i p n k c d m left right
  split at hit <;> try contradiction
  rename_i pn a cn b name q parent child atom role
  simp only [parentAllowed,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,
    Std.HashSet.contains_iff_mem,and_assoc] at hit
  obtain ⟨pkey,ckey,carrier,size,pos,enough,vis,seen,hidden,forced⟩ := hit
  obtain ⟨xs,exactF,rfl⟩ := supplied left
  obtain ⟨ys,exactX,rfl⟩ := applied right
  refine ⟨p/3,k/3,c/3,d,xs,ys,pn,cn,name,a,b,q,?_,?_,parent,child,atom,
    size,pos,role,enough,vis,seen,?_,atArg_ok forced⟩
  · rwa [show objectKey (p/3) = p by unfold objectKey; omega]
  · rwa [show objectKey (k/3) = k by unfold objectKey; omega,show 3*(c/3) = c by omega]
  · simpa [← Std.HashSet.contains_iff_mem] using hidden

-- Only the forced rule can enter the marked spine. Its arguments,
-- including the dictionary, are checked independently in ordinary mode.
set_option autoImplicit true in
inductive Authorized (t : Table) (P : Ref → Prop) : Nat → Bool → Raw → Prop where
  | ordinary : (∀ r ∈ refs d x, P r) → Authorized t P d skip x
  | lam : Authorized t P (d+1) false b → Authorized t P d skip (.lam b)
  | pair : Authorized t P d false x → Authorized t P d false y → Authorized t P d skip (.pair x y)
  | proj : Authorized t P d false x → Authorized t P d skip (.proj side x)
  | app : Authorized t P d skip f → Authorized t P d false x → Authorized t P d skip (.app f x)
  | forced : Forced t f x → Authorized t P d false f → Authorized t P d true x →
      Authorized t P d false (.app f x)
  | carrier : P (.global k) → Authorized t P d true (.app (.atom k) (.atom c))

theorem authorize {t : Table} {P : Ref → Prop} {d : Nat} {x : Raw} {skip : Bool}
    (checks : ∀ r ∈ required t d skip x, P r) : Authorized t P d skip x := by
  induction d,skip,x using required.induct t with
  | case1 => exact .carrier (checks _ List.mem_cons_self)
  | case2 _ b _ _ off => cases b <;> first | contradiction | exact .ordinary checks
  | case3 d b f x neq left right =>
    rw [required.eq_2 _ _ _ _ _ neq,List.forall_mem_append] at checks
    have l := left checks.1
    have r := right checks.2
    cases b with
    | true => exact .app l r
    | false =>
      change Authorized t P d (permitted t f x) x at r
      cases yes : permitted t f x <;> rw [yes] at r
      · exact .app l r
      · exact .forced (permitted_ok yes) l r
  | case4 d b x ih => exact .lam (ih checks)
  | case5 d b x y l r =>
    rw [required,List.forall_mem_append] at checks
    exact .pair (l checks.1) (r checks.2)
  | case6 d b side x ih => exact .proj (ih checks)
  | case7 d b x h1 h2 h3 h4 h5 =>
    exact .ordinary (by rwa [required.eq_6 _ _ _ _ h1 h2 h3 h4 h5] at checks)

-- Direct scope of all references still suffices, including for the
-- exact submitted graph and every unchanged old caller.
theorem required_subset (t : Table) (d : Nat) (skip : Bool) (x : Raw) :
    required t d skip x ⊆ refs d x := by
  have both {a b c e : List Ref} (l : a ⊆ b) (r : c ⊆ e) : a ++ c ⊆ b ++ e :=
    fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp (fun x => l x) (fun x => r x))
  induction d,skip,x using required.induct t with
  | case1 => exact fun _ h => List.mem_append_left _ h
  | case2 d b k c off => cases b <;> first | contradiction | exact List.Subset.refl _
  | case3 d b f x neq left right =>
    rw [required.eq_2 _ _ _ _ _ neq,refs]
    exact both left right
  | case4 _ _ _ ih => exact ih
  | case5 _ _ _ _ left right => exact both left right
  | case6 _ _ _ _ ih => exact ih
  | case7 d b x h1 h2 h3 h4 h5 =>
    rw [required.eq_6 _ _ _ _ h1 h2 h3 h4 h5]
    exact List.Subset.refl _

#print axioms required_subset
#print axioms atArg_ok
#print axioms permitted_ok
#print axioms authorize
end No.EventText.ModuleClassClosed.Forcing

/- Relate the evidence in the expanded terminal to the original provider
   in source order, including its typed body at the actual graph site. -/
namespace No.EventText.ModuleClassClosed
open ModuleClassAssembly (Assembly Provider)
open Classes (ProbeCertificate dictionary instanceName)
open Eliminators (refs Ref)
open Explicit (Raw)
open IndexPositive

variable {dag : String} {a : Assembly} {src : ModuleSource.Source}

theorem Scoped.direct {r : Classes.Registration} {g : Graph} {sites : List BodySite} {body : Raw}
    (ok : ∀ ref ∈ refs 0 body, ∃ key n,
      ref = Ref.global key ∧ ModuleClosed.name r.header g key = some n ∧ Allowed a r sites key n) :
    Scoped a r g sites body :=
  fun ref hit => ok ref (Forcing.required_subset _ _ _ _ hit)

#print axioms Scoped.direct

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
      Forcing.Authorized (table a c.registration)
        (fun ref => ∃ key n, ref = Ref.global key ∧
          ModuleClosed.name c.registration.header c.graph key = some n ∧ Origin src a decl c key n)
        0 false body ∧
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
  · apply Forcing.authorize
    intro ref hit
    obtain ⟨key,n,global,resolved,allowed⟩ := scope ref hit
    exact ⟨key,n,global,resolved,origin c built provided input allowed⟩

#print axioms checkedSource
#print axioms providers
#print axioms verified
end No.EventText.ModuleClassClosed
