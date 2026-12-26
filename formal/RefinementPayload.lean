import RefinementLookup

/- Recover the registered LF products from a checked class application.
   The same caller term must check under the package binders, while
   consuming none of their resources. -/
namespace No.RefineClosed
set_option autoImplicit false
open EventText
open EventText.Classes (methodTy)
open ModuleClassDeclarations (Certificate)
open ModuleClassTransitions (stateTy)
open ModuleClassPath (erase)
open RefineSource (Request)
open Foundation (action signature)
open Index (Ty Proof normal instTy mixed)
open IndexEvents (readTy resolve)
open Explicit (Raw)
open Eliminators (instantiate Telescope)
open Usage (Flow)

-- The mixed reader drops proof binders when numbering type variables.
-- Recover their position in the original LF telescope before instantiating.
private theorem original {ks f args t} (hit : resolve ks f args = some t) :
    match t with
    | .base (.atom k) => args = .nil ∧ f = .atom k
    | .tvar _ => args = .nil ∧ ∃ i, f = .bound i ∧ ks[i]? = some .typeVar
    | .arr g x y => args = .nil ∧ ∃ named u v, f = .arr named g u v ∧
        resolve ks u .nil = some x ∧ resolve (.proof::ks) v .nil = some y
    | _ => True := by
  fun_induction resolve ks f args generalizing t with
  | case2 _ _ _ _ ih | case3 _ _ _ _ _ ih =>
    obtain ⟨arg,_,inner⟩ := Option.bind_eq_some_iff.mp hit
    have r := ih arg inner
    split at r <;> simp_all
  | case4 ks i => cases hit; cases i <;> simp [IndexEvents.atom]
  | case5 ks i =>
    simp [resolve,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨slot,rfl⟩ := hit
    exact ⟨rfl,_,rfl,slot⟩
  | case11 ks named g u v non _ _ =>
    simp [resolve,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,a,_,b,rfl⟩ := hit
    exact ⟨rfl,_,_,_,rfl,a,b⟩
  | case14 => rw [resolve] at hit <;> first | assumption | contradiction
  | case1 => cases hit; trivial
  | case6 =>
    simp [resolve,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,rfl⟩ := hit
    trivial
  | case12 =>
    simp [resolve,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    trivial
  | _ =>
    simp [resolve,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,rfl⟩ := hit
    trivial

private def specialize (k : Nat) (t : Ty) := normal (instTy (normal t) (stateTy k))

private theorem atomic {k t} (ok : specialize k t = stateTy k) :
    t = stateTy k ∨ t = .tvar 0 := by
  cases t with
  | tvar i => cases i <;> simp [specialize,normal,instTy,mixed,Core.cons,stateTy] at ok ⊢
  | arr =>
    simp only [specialize,normal,Index.arrow,instTy] at ok
    split at ok
    · contradiction
    simp [mixed,normal,Index.arrow,stateTy] at ok
    split at ok <;> contradiction
  | _ => simp [specialize,normal,instTy,mixed,stateTy] at ok ⊢ <;> assumption

private theorem endo {k t} (ok : specialize k t = .arr .one (stateTy k) (stateTy k)) :
    ∃ x y, t = .arr .one x y ∧ specialize k x = stateTy k ∧ specialize k y = stateTy k := by
  cases t with
  | tvar i => cases i <;> simp [specialize,normal,instTy,mixed,Core.cons,stateTy] at ok
  | arr =>
    simp only [specialize,normal,Index.arrow,instTy] at ok
    split at ok
    · contradiction
    simp only [mixed,normal,Index.arrow] at ok
    split at ok <;> try contradiction
    simp only [Ty.arr.injEq] at ok
    obtain ⟨rfl,u,v⟩ := ok
    exact ⟨_,_,rfl,u,v⟩
  | _ => contradiction

private theorem slot {k ks f t j} (hit : resolve ks f .nil = some t)
    (same : specialize k t = stateTy k)
    (unique : ∀ i, ks[i]? = some .typeVar → i = j) :
    f = .atom k ∨ f = .bound j := by
  rcases atomic same with rfl|rfl
  · exact .inl (original hit).2
  obtain ⟨i,eq,present⟩ := (original hit).2
  exact .inr (eq.trans (congrArg Form.bound (unique i present)))

-- Under the dictionary the original carrier is variable one. In
-- the codomain of the action the extra proof binder moves it to two.
private theorem fieldShape {k family t} {field : Form}
    (hit : readTy [] (methodTy (.head family) field) = some t)
    (same : ∃ b dom, normal t = .allTy b ∧ normal (instTy b (stateTy k)) =
      Index.arrow .many dom (.arr .one (stateTy k) (stateTy k))) :
    ∃ named x y, field.lift 1 0 = .arr named .one x y ∧
      (x = .atom k ∨ x = .bound 1) ∧ (y = .atom k ∨ y = .bound 2) := by
  simp [readTy,methodTy,resolve,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,⟨_,⟨ty,parsed,rfl⟩,rfl⟩,_⟩ := hit
  obtain ⟨b,dom,atHead,step⟩ := same
  simp [normal,Index.arrow] at atHead
  cases atHead
  unfold Index.arrow at step
  split at step <;> try contradiction
  have one : specialize k ty = .arr .one (stateTy k) (stateTy k) :=
    (Ty.arr.inj step).2.2
  obtain ⟨x,y,rfl,left,right⟩ := endo one
  obtain ⟨_,named,u,v,eq,first,last⟩ := original parsed
  refine ⟨named,u,v,eq,slot first left ?_,slot last right ?_⟩
  · rintro (_|_|i) h <;> first | rfl | contradiction | simp at h
  · rintro (_|_|_|i) h <;> first | rfl | contradiction | simp at h

private def dispatchFlow : Flow := .seq (.seq .skip (.erased .skip)) (.many .skip)

-- Literal LF products from the signature. The argument of the erased
-- binder is the carrier itself and the many binder receives a global.
private theorem application (σ : Eliminators.Signature) (m d family carrier : Nat)
    (x y : Raw)
    (hx : x = .atom carrier ∨ x = .var 1) (hy : y = .atom carrier ∨ y = .var 2)
    (method : σ.globals m = some (.pi .zero .universe
      (.pi .many (.app (.atom family) (.var 0)) (.pi .one x y))))
    (dict : σ.globals d = some (.app (.atom family) (.atom carrier)))
    (ty : σ.globals carrier = some .universe) :
    let f := Raw.app (.app (.atom m) (.atom carrier)) (.atom d)
    σ.check (action (.atom carrier)) f = some dispatchFlow ∧
    ∀ t v, σ.check (.atom carrier) t = some v →
      σ.check (.atom carrier) (.app f t) = some (.seq dispatchFlow v) := by
  let f := Raw.app (.app (.atom m) (.atom carrier)) (.atom d)
  have inst : instantiate [.atom d,.atom carrier] 0 x = .atom carrier := by
    rcases hx with rfl|rfl <;> rfl
  have inferred : σ.infer f = some ⟨.pi .one x y,[.atom d,.atom carrier],dispatchFlow⟩ := by
    simp [f,Eliminators.Signature.infer,Eliminators.Signature.check,method,dict,ty,
      Eliminators.Signature.push,Eliminators.Signature.fit,Eliminators.Signature.agrees,
      Eliminators.Spine.ty,instantiate,Eliminators.read,dispatchFlow,Quantitative.arg]
  change σ.check _ f = _ ∧ ∀ t v, σ.check _ t = _ → σ.check _ (.app f t) = _
  constructor
  · rw [Eliminators.Signature.check.eq_2 _ _ _ (by simp [f]),inferred,Option.bind_some]
    have result : (Eliminators.Spine.mk (.pi .one x y) [.atom d,.atom carrier] dispatchFlow).ty =
        action (.atom carrier) := by
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rfl
    rw [Eliminators.Signature.fit,if_pos (by unfold Eliminators.Signature.agrees; rw [result])]
  · intro t v ok
    rw [Eliminators.Signature.check.eq_2 _ _ _ (by simp),Eliminators.Signature.infer,inferred]
    have result : instantiate [t,.atom d,.atom carrier] 0 y = .atom carrier := by
      rcases hy with rfl|rfl <;> rfl
    simp [Eliminators.Signature.push,inst,ok,Eliminators.Signature.fit,Eliminators.Spine.ty,
      Eliminators.Signature.agrees,result,Quantitative.arg]

variable {src : ModuleSource.Source} {q : Request src} {c : Certificate q.assembly.probe}
    {Γ : List Ty} {n : Nat} {f : Proof}

private def Declared (c : Certificate q.assembly.probe) (Γ : List Ty) :=
  ∀ {m : Nat} {name form}, c.registration.header.objects[m]? = some (name,form) →
    ∃ t, readTy [] form = some t ∧ Γ[m]? = some (normal t)

private abbrev ActionType (q : Request src) := Ty.arr .one (stateTy q.atom) (stateTy q.atom)

private def context (c : Certificate q.assembly.probe) (locals : Telescope) :=
  {signature c.registration with locals}

private theorem dispatch_body (decl : Declared (q:=q) c Γ) (auth : Authorized q c n f)
    (typed : Index.check (List.replicate n (stateTy q.atom) ++ Γ) (ActionType q) f = true)
    (locals : Telescope) :
    let σ := context (q:=q) c locals
    σ.check (action q.color) (erase n f) = some dispatchFlow ∧
    ∀ t v, σ.check q.color t = some v →
      σ.check q.color (.app (erase n f) t) = some (.seq dispatchFlow v) := by
  obtain ⟨m,d,dom,b,rfl,call⟩ := auth
  obtain ⟨field,⟨name,slot⟩,method⟩ := Foundation.method_global call
  have dict := Foundation.dictionary_global call
  obtain ⟨t,hit,atSlot⟩ := decl slot
  simp only [specialized,Index.check,Bool.and_eq_true,decide_eq_true_eq] at typed
  have row := typed.1.2
  rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,atSlot] at row
  have same := Option.some.inj row
  have arrow := typed.1.1
  obtain ⟨named,x,y,shape,hx,hy⟩ := fieldShape (k:=q.atom) hit ⟨b,dom,same,arrow.symm⟩
  have atom : (Form.atom q.atom).dataRaw = .atom q.data.family.id :=
    q.origin.2.2.2.2.2.2.1
  simp only [methodTy,shape,Form.dataRaw,atom] at method dict
  simp only [specialized,erase,stateTy,Nat.add_sub_cancel_left,Nat.not_lt.mpr (Nat.le_add_right ..),
    if_false,Request.color,atom]
  apply application (context (q:=q) c locals) _ _ _ _ _ _ _ _ method dict (Foundation.carrier_global q c)
  · rcases hx with rfl|rfl
    · exact .inl atom
    · exact .inr rfl
  · rcases hy with rfl|rfl
    · exact .inl atom
    · exact .inr rfl

-- At each step only the last argument consumes the lambda's resource.
-- Keep every older resource untouched, including a Church continuation.
private theorem body_checked {t : Proof} {r : Raw} (decl : Declared (q:=q) c Γ) (run : Runs q c t r)
    (typed : Index.check (stateTy q.atom :: Γ) (stateTy q.atom) t = true)
    (locals : Telescope) :
    ∃ v, (context (q:=q) c ((.one,q.color)::locals)).check q.color (erase 1 t) = some v ∧
      ∀ rest, Usage.run v (true::rest) = some (false::rest) := by
  induction run with
  | input =>
    refine ⟨.read 0,?_,fun rest => rfl⟩
    rw [q.origin.2.2.2.2.2.2.1]
    simp [context,erase,Eliminators.Signature.check,Eliminators.Signature.infer,
      Eliminators.Signature.fit,Eliminators.Signature.agrees,Eliminators.Spine.ty,
      instantiate,Eliminators.lift,Quantitative.lookup]
  | step authorized _ _ ih =>
    rw [Index.check,Bool.and_eq_true] at typed
    obtain ⟨v,checked,budget⟩ := ih typed.2
    have use := (dispatch_body decl authorized typed.1 ((.one,q.color)::locals)).2 _ _ checked
    exact ⟨_,use,fun rest => by simp [dispatchFlow,Usage.run,budget]⟩

private theorem payload {e : Proof} (decl : Declared (q:=q) c Γ) (ok : Witness q c e)
    (checked : Index.check Γ (ActionType q) e = true) (locals : Telescope) :
    ∃ v, (context (q:=q) c locals).check (action q.color) (erase 0 e) = some v ∧
      ∀ rest, Usage.run v rest = some rest := by
  cases ok with
  | bare auth _ => exact ⟨_,(dispatch_body decl auth checked locals).1,fun _ => rfl⟩
  | chain _ steps =>
    simp only [Index.check,Bool.and_eq_true] at checked
    obtain ⟨v,body,run⟩ := body_checked decl steps checked.2 locals
    refine ⟨.bind v,?_,by simp [Usage.run,run]⟩
    have fixed : Eliminators.aliases (context (q:=q) c locals).env
        (context (q:=q) c locals).fuel (action q.color) = action q.color := by
      rw [q.origin.2.2.2.2.2.2.1]
      rfl
    rw [erase,Eliminators.Signature.check,fixed]
    change ((context (q:=q) c ((.one,q.color)::locals)).check q.color _).bind
      (fun u => some (Flow.bind u)) = _
    rw [body]
    rfl

theorem Witness.checkedErase {e : Proof} (ok : Witness q c e)
    (checked : Index.check (c.declarations.map normal)
      (.arr .one (stateTy q.atom) (stateTy q.atom)) e = true) (locals : Telescope) :
    ∃ v, ({signature c.registration with locals}).check (action q.color) (erase 0 e) = some v ∧
      Usage.run v [] = some [] := by
  have decl : Declared (q:=q) c (c.declarations.map normal) := by
    intro m name form slot
    have read := c.profile
    simp [IndexEvents.profile,Option.bind_eq_some_iff] at read
    obtain ⟨_,hit,atSlot⟩ := mapped_slot read.1 slot
    exact ⟨_,hit,by simp [atSlot]⟩
  obtain ⟨_,raw,uses⟩ := payload decl ok checked locals
  exact ⟨_,raw,uses []⟩

private theorem caller_goal (r : Reading q c) : r.view.state.goal = ActionType q := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  have model := r.view.profile
  simp only [IndexEvents.model,IndexEvents.profile,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,reg.goal.2,q.goal] at model
  obtain ⟨⟨ds,target⟩,⟨_,_,_,read,eq⟩,out⟩ := model
  cases eq
  rw [← out]
  have origin := q.origin.2.2.2.2.2.2.1
  unfold Request.color at origin
  cases k : q.atom with
  | zero => rw [k] at origin; contradiction
  | succ i =>
    rw [k] at read
    simp [readTy,guard,resolve,IndexEvents.atom,Option.bind_eq_some_iff] at read
    rw [← read.2.2,ActionType,k]
    rfl

theorem Witness.raw_preserves {dag : String} {r : Reading q c}
    (w : Witness q c r.view.checked.caller.term) (valid : r.Valid dag) (locals : Telescope) :
    ∃ v, ({signature c.registration with locals}).check (action q.color) r.body = some v ∧
      ∀ rest, Usage.run v rest = some rest := by
  have verified := r.view.checked.verified
  simp only [Index.verify,Bool.and_eq_true,caller_goal] at verified
  rw [valid.2.2.2.2]
  exact payload (fun slot => CaseFlow.mixed_read r.view.profile slot) w verified.1.2 locals

theorem Witness.raw_checked {dag : String} {r : Reading q c}
    (w : Witness q c r.view.checked.caller.term) (valid : r.Valid dag) (locals : Telescope) :
    ∃ v, ({signature c.registration with locals}).check (action q.color) r.body = some v ∧
      Usage.run v [] = some [] := by
  obtain ⟨_,raw,uses⟩ := w.raw_preserves valid locals
  exact ⟨_,raw,uses []⟩

#print axioms Witness.raw_preserves
#print axioms Witness.checkedErase
#print axioms Witness.raw_checked
end No.RefineClosed
