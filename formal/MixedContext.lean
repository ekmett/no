import MixedSelection
import ReindexView
import MethodShape

/- Lift an evidence transformation to exactly the demanded occurrence.
   Binder roles follow the checked goal. A caller's other operands, its
   annotations and all its application grades remain unchanged. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)

-- Every binder adds a role. Only an object binder prepends a slot,
-- even if its domain has become natural through specialization.
def bodyLayout : Nat → Layout → Ty → Option Layout
  | 0,env,_ => some env
  | n+1,env,.arr _ a b => bodyLayout n ⟨.proof::env.roles,shape a::env.slots⟩ b
  | n+1,env,.pi _ b => bodyLayout n ⟨.index::env.roles,env.slots⟩ b
  | n+1,env,.allTy b => bodyLayout n ⟨.typeVar::env.roles,env.slots⟩ b
  | n+1,env,.allMotive _ b => bodyLayout n ⟨.motive::env.roles,env.slots⟩ b
  | _,_,_ => none

def frame (f : Demand) (act : Proof → Option Proof) : Proof → Option Proof :=
  match f with
  | .arg _ => fun
    | .app q a p x => (act p).map fun t => .app q a t x
    | .atNat q b p i => (act p).map fun t => .atNat q b t i
    | .atTy b a p => (act p).map (.atTy b a)
    | .atMotive k b a p => (act p).map (.atMotive k b a)
    | _ => none
  | .subject _ => fun
    | .app q a p x => (act x).map (.app q a p)
    | _ => none
  | .proj true => fun
    | .fst b p => (act p).map (.fst b)
    | _ => none
  | .proj false => fun
    | .snd a p => (act p).map (.snd a)
    | _ => none
  | .cases .. => fun
    | .cases a b p l r => (act p).map fun t => .cases a b t l r
    | _ => none

def applyIn (act : Proof → Option Proof) : Nat → List Demand → Proof → Option Proof
  | 0,fs,p => fs.foldr frame act p
  | n+1,fs,.lam q p => (applyIn act n fs p).map (.lam q)
  | n+1,fs,.intro q p => (applyIn act n fs p).map (.intro q)
  | n+1,fs,.introTy p => (applyIn act n fs p).map .introTy
  | n+1,fs,.introMotive p => (applyIn act n fs p).map .introMotive
  | _,_,_ => none

abbrev Scoped (ks : Roles) :=
  Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

private theorem shifted {Γ : List Ty} {slots} (matchSlots : Γ.map shape = slots)
    (ν τ κ) : (Γ.map (renAll ν τ κ)).map shape = slots := by
  simp [List.map_map,Function.comp_def,shape_ren,matchSlots]

abbrev Transform (src : Proof → Prop) (env : Layout) (y : Raw) (act : Proof → Option Proof)
    (objects : List Ty) (grades : Grades) :=
  ∀ {a p}, objects.map shape = env.slots →
    src p → Index.check objects a p → Scoped env.roles p →
    ∃ q, act p = some q ∧ View env.roles y q ∧ Index.check objects a q ∧ Scoped env.roles q ∧
      Simulates (p.flow grades) (q.flow grades)

-- Start at an operand backed by the input graph. A following motion
-- needs only the readback established by the previous transformation.
abbrev LocalAction (g : Graph) (env : Layout) (x y : Raw) :=
  Transform (fun p => Evidence g env.roles x p) env y

abbrev Motion (env : Layout) (x y : Raw) := Transform (View env.roles x) env y

def keepConversions (act : Proof → Option Proof) : Proof → Option Proof
  | .convert a p => (keepConversions act p).map (.convert a)
  | p => act p

section
variable {env : Layout} {x y z : Raw} {first next : Proof → Option Proof}
  {objects : List Ty} {grades : Grades}

theorem Motion.refl (env x objects grades) : Motion env x x some objects grades := by
  intro a p _ v ok fits
  exact ⟨p,rfl,v,ok,fits,Simulates.refl _⟩

theorem follow {src : Proof → Prop} (h : Transform src env y first objects grades)
    (k : Motion env y z next objects grades) :
    Transform src env z (fun p => (first p).bind next) objects grades := by
  intro a p slots v ok fits
  obtain ⟨q,begin,v1,ok1,fit1,used⟩ := h slots v ok fits
  obtain ⟨r,finish,v2,ok2,fit2,paid⟩ := k slots v1 ok1 fit1
  exact ⟨_,Option.bind_eq_some_iff.mpr ⟨_,begin,finish⟩,v2,ok2,fit2,Simulates.trans used paid⟩

theorem Motion.start {h dag g} (graph : readGraph h dag = some g)
    (k : Motion env x y first objects grades) :
    LocalAction g env x y first objects grades := by
  intro a p slots v ok fits
  exact k slots (v.view graph) ok fits

#print axioms follow
#print axioms Motion.start
end

abbrev Action (g : Graph) (env : Layout) (x y : Raw) (act : Proof → Option Proof) :=
  ∀ {objects grades}, LocalAction g env x y act objects grades

variable {h : Header} {dag : String} {g : Graph} {env : Layout} {x y : Raw}
  {act : Proof → Option Proof}

private theorem allow {x} (h : MethodStep.inert false x) : MethodStep.inert true x := by
  induction x <;> simp_all [MethodStep.inert]

private theorem active (hot : ¬ MethodStep.inert true x) (f : Demand) :
    ¬ MethodStep.inert true (f.fill x) := by
  cases f with
  | arg => exact fun h => hot (allow h.1)
  | subject => exact fun h => hot (allow h.2)
  | proj => exact id
  | cases => exact hot

theorem beneath (hot : ¬ MethodStep.inert true x) (fs : List Demand) :
    ¬ MethodStep.inert true (Demand.plug fs x) := by
  induction fs with
  | nil => exact hot
  | cons f _ ih => exact active ih f

private theorem LocalAction.wrap {objects grades} (graph : readGraph h dag = some g)
    (hot : ¬ MethodStep.inert true x) (step : LocalAction g env x y act objects grades) (f : Demand) :
    LocalAction g env (f.fill x) (f.fill y) (frame f act) objects grades := by
  intro a p slots src ok fit
  have view := src.expose graph (fun inert => active hot f (allow inert))
    (by cases f <;> simp [Demand.fill])
  clear src
  cases f with
  | arg z =>
    cases view <;> simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
    case app sf sx =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.1 fit.1.2
      refine ⟨_,by simp only [frame,hit]; rfl,.app body (sx.view graph),?_,?_,used.after _⟩
      · exact Bool.and_eq_true_iff.mpr ⟨valid,ok.2⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
    case atNat idx sf exp =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.2 fit.1.2
      obtain ⟨_,rfl,read⟩ := argument_read graph exp idx
      refine ⟨_,by simp only [frame,hit]; rfl,.atNat body read (.inl rfl),?_,?_,used.after _⟩
      · exact Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
    case derived idx sf =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.2 fit.1.2
      refine ⟨_,by simp only [frame,hit]; rfl,.atNat body idx (.inr ⟨rfl,(Ix.normal_idem _).symm⟩),?_,?_,used.after _⟩
      · exact Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
    case atTy ty sf exp =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.2 fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.atTy body trivial,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,used⟩
    case atMotive link arg sf exp =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.2 fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.atMotive body trivial,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ok.1,valid⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,used⟩
  | subject z =>
    cases view with
    | app sf sx =>
      simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sx ok.2 fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.app (sf.view graph) body,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,used.argument _ _⟩
    | derived => exact (hot (MethodStep.erased_inert .index)).elim
    | atNat _ exp arg =>
      obtain ⟨_,idx,_⟩ := Option.bind_eq_some_iff.mp arg
      exact (hot (MethodStep.erased_inert (.index_at graph idx exp))).elim
    | atTy _ exp arg =>
      obtain ⟨_,ty,_⟩ := Option.bind_eq_some_iff.mp arg
      exact (hot (MethodStep.erased_inert (.type_at graph ty exp))).elim
    | atMotive _ _ exp arg =>
      exact (hot (MethodStep.erased_inert (.motive_at graph arg exp))).elim
  | proj side =>
    cases view <;> simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
    case fst src =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots src ok fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.fst body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,used⟩
    case snd src =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots src ok fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.snd body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,used⟩
  | cases l r =>
    cases view with
    | cases ss sl sr =>
      simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
      obtain ⟨_,hit,body,valid,scope,used⟩ := step slots ss ok.1.1 fit.1.1.2
      refine ⟨_,by simp only [frame,hit]; rfl,.cases body (sl.view graph) (sr.view graph),?_,?_,used.after _⟩
      · simp only [Index.check,Bool.and_eq_true]; exact ⟨⟨valid,ok.1.2⟩,ok.2⟩
      · simp only [Scoped,Proof.fitsIn,Bool.and_eq_true]
        exact ⟨⟨⟨fit.1.1.1,scope⟩,fit.1.2⟩,fit.2⟩

theorem LocalAction.frames {objects grades} (graph : readGraph h dag = some g)
    (hot : ¬ MethodStep.inert true x) (step : LocalAction g env x y act objects grades) (fs : List Demand) :
    LocalAction g env (Demand.plug fs x) (Demand.plug fs y) (fs.foldr frame act) objects grades := by
  induction fs with
  | nil => exact step
  | cons f fs ih => exact LocalAction.wrap graph (beneath hot fs) ih f

theorem Action.frames (graph : readGraph h dag = some g)
    (hot : ¬ MethodStep.inert true x) (step : Action g env x y act) (fs : List Demand) :
    Action g env (Demand.plug fs x) (Demand.plug fs y) (fs.foldr frame act) := by
  intro objects grades
  exact LocalAction.frames graph hot step fs

-- The declarations of the enclosing binders are needed only when
-- an action imports a closed proof from the global context.
inductive Extension (root : Context) : Context → Prop where
  | here : Extension root root
  | obj {Γ} (q a) : Extension root Γ →
      Extension root ⟨.proof::Γ.roles,a::Γ.objects,(.proof,q)::Γ.grades⟩
  | enter {Γ} (k q) : k ≠ .proof → Extension root Γ →
      Extension root ⟨k::Γ.roles,Γ.objects.map (Renaming.insert k).ty,(k,q)::Γ.grades⟩

theorem lift_scoped {root : Context} {Γ : List Ty} {gs goal n fs inner e}
    (scope : Extension root ⟨env.roles,Γ,gs⟩) (graph : readGraph h dag = some g) (slots : Γ.map shape = env.slots)
    (roles : bodyLayout n env goal = some inner)
    (hot : ¬ MethodStep.inert true x) (step : ∀ {objects grades}, Extension root ⟨inner.roles,objects,grades⟩ →
      LocalAction g inner x y act objects grades)
    (src : Evidence g env.roles (closeLams n (Demand.plug fs x)) e) (ok : Index.check Γ goal e)
    (fits : Proof.fitsIn (env.roles.count .motive) (env.roles.count .typeVar) (env.roles.count .index) e) :
    ∃ q, applyIn act n fs e = some q ∧ View env.roles (closeLams n (Demand.plug fs y)) q ∧
      Index.check Γ goal q ∧
      Proof.fitsIn (env.roles.count .motive) (env.roles.count .typeVar) (env.roles.count .index) q ∧
      Simulates (e.flow gs) (q.flow gs) := by
  induction n generalizing env Γ gs goal e with
  | zero =>
    cases roles
    exact LocalAction.frames graph hot (step scope) fs slots src ok fits
  | succ n ih =>
    cases src.expose graph (by simp [closeLams,MethodStep.inert])
    all_goals cases goal <;> simp [Index.check] at ok
    all_goals simp only [Proof.fitsIn] at fits
    case lam.arr body q a b =>
      obtain ⟨rfl,checked⟩ := ok
      rename_i q
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (env:=⟨.proof::env.roles,shape a::env.slots⟩) (goal:=b) (gs:=(.proof,q)::gs)
          (.obj _ _ scope) (by simp [slots]) roles body checked (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.lam view,?_,?_,used.scope q⟩
      · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, valid⟩
      · simpa [Proof.fitsIn] using fit
    case intro.pi body q b =>
      obtain ⟨rfl,checked⟩ := ok
      rename_i q
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (env:=⟨.index::env.roles,env.slots⟩) (goal:=b) (gs:=(.index,q)::gs)
          (.enter .index _ (by decide) scope) (shifted slots Nat.succ id id)
          roles body checked (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.intro view,?_,?_,used.scope q⟩
      · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, valid⟩
      · simpa [Proof.fitsIn] using fit
    case introTy.allTy body b =>
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (env:=⟨.typeVar::env.roles,env.slots⟩) (goal:=b) (gs:=(.typeVar,.zero)::gs)
          (.enter .typeVar _ (by decide) scope) (shifted slots id Nat.succ id)
          roles body ok (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.introTy view,valid,?_,used⟩
      simpa [Proof.fitsIn] using fit
    case introMotive.allMotive body k b =>
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (env:=⟨.motive::env.roles,env.slots⟩) (goal:=b) (gs:=(.motive,.zero)::gs)
          (.enter .motive _ (by decide) scope) (shifted slots id id Nat.succ)
          roles body ok (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.introMotive view,valid,?_,used⟩
      simpa [Proof.fitsIn] using fit

theorem lift_action {Γ : List Ty} {gs goal n fs inner e}
    (graph : readGraph h dag = some g) (slots : Γ.map shape = env.slots)
    (roles : bodyLayout n env goal = some inner)
    (hot : ¬ MethodStep.inert true x) (step : Action g inner x y act)
    (src : Evidence g env.roles (closeLams n (Demand.plug fs x)) e) (ok : Index.check Γ goal e)
    (fits : Proof.fitsIn (env.roles.count .motive) (env.roles.count .typeVar) (env.roles.count .index) e) :
    ∃ q, applyIn act n fs e = some q ∧ View env.roles (closeLams n (Demand.plug fs y)) q ∧
      Index.check Γ goal q ∧
      Proof.fitsIn (env.roles.count .motive) (env.roles.count .typeVar) (env.roles.count .index) q ∧
      Simulates (e.flow gs) (q.flow gs) := by
  exact lift_scoped .here graph slots roles hot (fun _ => step) src ok fits

#print axioms lift_scoped
#print axioms lift_action
end No.EventText.MixedReduct
