import MixedSelection
import ReindexView

/- Lift an evidence transformation to exactly the demanded occurrence.
   Binder roles follow the checked goal. A caller's other operands, its
   annotations and all its application grades remain unchanged. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)

def bodyRoles : Nat → Roles → Ty → Option Roles
  | 0,ks,_ => some ks
  | n+1,ks,.arr _ _ b => bodyRoles n (.proof::ks) b
  | n+1,ks,.pi _ b => bodyRoles n (.index::ks) b
  | n+1,ks,.allTy b => bodyRoles n (.typeVar::ks) b
  | n+1,ks,.allMotive _ b => bodyRoles n (.motive::ks) b
  | _,_,_ => none

private def frame (f : Demand) (act : Proof → Option Proof) : Proof → Option Proof :=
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

private abbrev Scoped (ks : Roles) :=
  Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

-- In a normalized binder prefix, natural arguments occupy index
-- slots. Global declarations are outside the lexical object prefix.
def ObjectSlots (ks : Roles) (objects : List Ty) :=
  ∀ i, i < ks.count .proof → objects[i]? ≠ some (.base .nat)

private theorem ObjectSlots.bind {ks Γ a} (slots : ObjectSlots ks Γ) (domain : a ≠ .base .nat) :
    ObjectSlots (.proof::ks) (a::Γ) := by
  rintro (_|i) hi
  · exact fun hit => domain (Option.some.inj hit)
  · exact slots i (by simpa using hi)

private theorem ObjectSlots.shift {ks Γ} (slots : ObjectSlots ks Γ)
    {k : Kind} (other : k ≠ .proof) (ν τ κ) :
    ObjectSlots (k::ks) (Γ.map (renAll ν τ κ)) := by
  intro i hi hit
  rw [List.getElem?_map] at hit
  obtain ⟨a,old,eq⟩ := Option.map_eq_some_iff.mp hit
  have same : a = .base .nat := by cases a <;> simp [renAll] at eq <;> simp [eq]
  exact slots i (by simpa [List.count_cons,other] using hi) (same ▸ old)

private theorem object_domain {q a b} (fixed : normal (.arr q a b) = .arr q a b) :
    a ≠ .base .nat ∧ normal b = b := by
  rw [normal,Index.arrow] at fixed
  split at fixed
  · contradiction
  next other =>
    obtain ⟨_,dom,out⟩ := Ty.arr.inj fixed
    exact ⟨fun eq => other (dom.trans eq),out⟩

abbrev Action (g : Graph) (ks : Roles) (x y : Raw) (act : Proof → Option Proof) :=
  ∀ {objects grades a p}, ObjectSlots ks objects → Evidence g ks x p → Index.check objects a p → Scoped ks p →
    ∃ q, act p = some q ∧ View ks y q ∧ Index.check objects a q ∧ Scoped ks q ∧
      Simulates (p.flow grades) (q.flow grades)

variable {h : Header} {dag : String} {g : Graph} {ks : Roles} {x y : Raw}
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

private theorem beneath (hot : ¬ MethodStep.inert true x) (fs : List Demand) :
    ¬ MethodStep.inert true (Demand.plug fs x) := by
  induction fs with
  | nil => exact hot
  | cons f _ ih => exact active ih f

private theorem Action.wrap (graph : readGraph h dag = some g)
    (hot : ¬ MethodStep.inert true x) (step : Action g ks x y act) (f : Demand) :
    Action g ks (f.fill x) (f.fill y) (frame f act) := by
  intro objects grades a p slots src ok fit
  have view := src.expose graph (fun inert => active hot f (allow inert))
  clear src
  cases f with
  | arg z =>
    cases view <;> simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
    case app sf sx =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots sf ok.1 fit.1.2
      refine ⟨_,by simp only [frame,hit]; rfl,.app body (sx.view graph),?_,?_,used.after _⟩
      · exact Bool.and_eq_true_iff.mpr ⟨valid,ok.2⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
    case atNat idx sf exp =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots sf ok.2 fit.1.2
      obtain ⟨_,rfl,read⟩ := argument_read graph exp idx
      refine ⟨_,by simp only [frame,hit]; rfl,.atNat body read (.inl rfl),?_,?_,used.after _⟩
      · exact Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
    case derived idx sf =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots sf ok.2 fit.1.2
      refine ⟨_,by simp only [frame,hit]; rfl,.atNat body idx (.inr ⟨rfl,(Ix.normal_idem _).symm⟩),?_,?_,used.after _⟩
      · exact Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
    case atTy ty sf exp =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots sf ok.2 fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.atTy body,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,used⟩
    case atMotive link arg sf exp =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots sf ok.2 fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.atMotive body,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ok.1,valid⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,used⟩
  | subject z =>
    cases view with
    | app sf sx =>
      simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots sx ok.2 fit.2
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
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots src ok fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.fst body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,used⟩
    case snd src =>
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots src ok fit.2
      exact ⟨_,by simp only [frame,hit]; rfl,.snd body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,used⟩
  | cases l r =>
    cases view with
    | cases ss sl sr =>
      simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
      obtain ⟨_,hit,body,valid,scope,used⟩ := step (grades:=grades) slots ss ok.1.1 fit.1.1.2
      refine ⟨_,by simp only [frame,hit]; rfl,.cases body (sl.view graph) (sr.view graph),?_,?_,used.after _⟩
      · simp only [Index.check,Bool.and_eq_true]; exact ⟨⟨valid,ok.1.2⟩,ok.2⟩
      · simp only [Scoped,Proof.fitsIn,Bool.and_eq_true]
        exact ⟨⟨⟨fit.1.1.1,scope⟩,fit.1.2⟩,fit.2⟩

private theorem Action.frames (graph : readGraph h dag = some g)
    (hot : ¬ MethodStep.inert true x) (step : Action g ks x y act) (fs : List Demand) :
    Action g ks (Demand.plug fs x) (Demand.plug fs y) (fs.foldr frame act) := by
  induction fs with
  | nil => exact step
  | cons f fs ih => exact Action.wrap graph (beneath hot fs) ih f

theorem lift_action {Γ gs goal n fs inner e}
    (graph : readGraph h dag = some g) (fixed : normal goal = goal) (slots : ObjectSlots ks Γ)
    (roles : bodyRoles n ks goal = some inner)
    (hot : ¬ MethodStep.inert true x) (step : Action g inner x y act)
    (src : Evidence g ks (closeLams n (Demand.plug fs x)) e) (ok : Index.check Γ goal e)
    (fits : Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index) e) :
    ∃ q, applyIn act n fs e = some q ∧ View ks (closeLams n (Demand.plug fs y)) q ∧
      Index.check Γ goal q ∧
      Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index) q ∧
      Simulates (e.flow gs) (q.flow gs) := by
  induction n generalizing ks Γ gs goal e with
  | zero =>
    cases roles
    exact Action.frames graph hot step fs slots src ok fits
  | succ n ih =>
    cases src.expose graph (by simp [closeLams,MethodStep.inert])
    all_goals cases goal <;> simp [Index.check] at ok
    all_goals simp only [Proof.fitsIn] at fits
    case lam.arr body q a b =>
      obtain ⟨rfl,checked⟩ := ok
      obtain ⟨domain,out⟩ := object_domain fixed
      rename_i q
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (ks:=.proof::ks) (goal:=b) (gs:=(.proof,q)::gs)
          out (slots.bind domain) roles body checked (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.lam view,?_,?_,used.scope q⟩
      · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, valid⟩
      · simpa [Proof.fitsIn] using fit
    case intro.pi body q b =>
      obtain ⟨rfl,checked⟩ := ok
      rename_i q
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (ks:=.index::ks) (goal:=b) (gs:=(.index,q)::gs)
          (by simpa [normal] using fixed) (slots.shift (by decide) Nat.succ id id)
          roles body checked (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.intro view,?_,?_,used.scope q⟩
      · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, valid⟩
      · simpa [Proof.fitsIn] using fit
    case introTy.allTy body b =>
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (ks:=.typeVar::ks) (goal:=b) (gs:=(.typeVar,.zero)::gs)
          (by simpa [normal] using fixed) (slots.shift (by decide) id Nat.succ id)
          roles body ok (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.introTy view,valid,?_,used⟩
      simpa [Proof.fitsIn] using fit
    case introMotive.allMotive body k b =>
      obtain ⟨_,hit,view,valid,fit,used⟩ :=
        ih (ks:=.motive::ks) (goal:=b) (gs:=(.motive,.zero)::gs)
          (by simpa [normal] using fixed) (slots.shift (by decide) id id Nat.succ)
          roles body ok (by simpa using fits)
      refine ⟨_,by simp only [applyIn,hit]; rfl,.introMotive view,valid,?_,used⟩
      simpa [Proof.fitsIn] using fit

#print axioms lift_action
end No.EventText.MixedReduct
