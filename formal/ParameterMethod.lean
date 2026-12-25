import ParameterCheck
import ObjectField

/- The source telescope loses exactly one erased binder. Only type
   annotations and conversions can change in the checked proof. In
   particular each natural operand keeps its written arithmetic tree. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

theorem View.adapt {ks t e} (view : View ks t e) (a b) :
    View ks t (Proof.adapt a b e) := by
  unfold Proof.adapt
  split
  · exact view
  · exact .convert view

-- The cutoff includes all lexical binders. The erasure view works with
-- any type substitution because it inspects no annotation payloads.
private theorem View.specialize_under {ks rs b e} (sort : ErasedKind) (raw : Raw)
    (view : View rs b e) (before : Roles) (split : rs = before ++ sort.kind :: ks)
    (s : TypeSubst) (goal : Ty) :
    View (before ++ ks) (Eliminators.instantiate [raw] before.length b) (e.specialize s goal) := by
  have proof : sort.kind ≠ .proof := by cases sort <;> decide
  have index : sort.kind ≠ .index := by cases sort <;> decide
  induction view generalizing before s goal <;> subst_vars
  case localVar hit =>
    obtain ⟨j,moved,valid,rank⟩ := other_slot proof raw before hit
    rw [moved,← rank]
    exact .localVar valid
  case global =>
    simp [Eliminators.instantiate,Proof.specialize,proof]
    rw [← List.count_append]
    exact .global
  case natural read =>
    obtain ⟨_,moved,valid⟩ := other_index index raw before read
    rw [moved]
    exact .natural valid
  all_goals simp only [Eliminators.instantiate,Proof.specialize]
  case lam ih => exact .lam (ih (.proof::before) rfl _ _)
  case intro ih => exact .intro (ih (.index::before) rfl _ _)
  case introTy ih => exact .introTy (ih (.typeVar::before) rfl _ _)
  case introMotive ih => exact .introMotive (ih (.motive::before) rfl _ _)
  case atNat eq _ read ih =>
    obtain ⟨_,moved,valid⟩ := other_index index raw before read
    rw [moved]
    apply View.adapt
    exact .atNat (ih before rfl _ _) valid eq
  case atTy ih => apply View.adapt; exact .atTy (ih before rfl _ _) trivial
  case atMotive ih => apply View.adapt; exact .atMotive (ih before rfl _ _) trivial
  case app l r => exact .app ((l before rfl _ _).adapt _ _) (r before rfl _ _)
  case pair l r => exact .pair (l before rfl _ _) (r before rfl _ _)
  case fst ih => exact .fst (ih before rfl _ _)
  case snd ih => exact .snd (ih before rfl _ _)
  case inl ih => exact .inl (ih before rfl _ _)
  case inr ih => exact .inr (ih before rfl _ _)
  case cases t l r =>
    exact .cases (t before rfl _ _) ((l before rfl _ _).adapt _ _) ((r before rfl _ _).adapt _ _)
  case convert ih => exact .convert (ih before rfl _ _)

theorem View.specialize {ks b e} (sort : ErasedKind) (w : Nat) (arg goal : Ty) (raw : Raw)
    (body : View (sort.kind::ks) b e) :
    View ks (Eliminators.instantiate [raw] 0 b) (e.specialize (TypeSubst.bind sort w arg) goal) :=
  body.specialize_under sort raw [] rfl _ _

variable {ks : Roles} {body : Raw} {e : Proof}

inductive Binder (ks : Roles) (body : Raw) : Proof → Prop where
  | lam : View (.proof::ks) body p → Binder ks body (.lam d p)
  | intro : View (.index::ks) body p → Binder ks body (.intro d p)
  | introTy : View (.typeVar::ks) body p → Binder ks body (.introTy p)
  | introMotive : View (.motive::ks) body p → Binder ks body (.introMotive p)
  | convert : Binder ks body p → Binder ks body (.convert srcTy p)

theorem View.binder (rep : View ks (.lam body) e) : Binder ks body e := by
  generalize eq : Raw.lam body = t at rep
  induction rep
  case natural x => rename_i raw _; cases raw <;> contradiction
  case convert ih => exact .convert (ih eq)
  all_goals cases eq
  all_goals constructor <;> assumption

#print axioms View.specialize
end No.EventText.MixedReduct

/- Recover each parameter from the checked application before
   advancing through the selected handler. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (instantiate)
open TypeSubst

inductive ParameterAt (g : Graph) (ks : Roles) (f x : Raw) : Proof → Prop where
  | type : Evidence g ks f head → g.typeForm i = some t → x = t.dataRaw →
      readTy ks t = some a → ParameterAt g ks f x (.atTy b a head)
  | motive : Evidence g ks f head → g.code k = some (.app j i) → g.expand n i = some x →
      motiveArg g ks j i width = some p →
      peelLams g (width + if g.dependent j then 1 else 0) i = some body →
      g.typeForm body = some t → x = closeLams (width + if g.dependent j then 1 else 0) t.dataRaw →
      readTy (motiveRoles (g.dependent j) width ++ ks) t = some p →
      ParameterAt g ks f x (.atMotive width b p head)

theorem parameter_at {h dag g ks x f e} (graph : readGraph h dag = some g)
    (yes : erasedField ks x) (hot : ¬ MethodStep.inert false f)
    (src : Evidence g ks (.app f x) e) : ParameterAt g ks f x e := by
  cases src.expose graph (fun h => hot h.1) with
  | app _ operand => exact (erased_not_term yes (operand.view graph)).elim
  | derived _ read => exact (erased_not_index yes read).elim
  | atNat _ exp arg =>
    obtain ⟨_,rfl,read⟩ := argument_read graph exp arg
    exact (erased_not_index yes read).elim
  | atTy fn exp arg =>
    obtain ⟨_,ty,read⟩ := Option.bind_eq_some_iff.mp arg
    exact .type fn ty (Graph.expand_type graph ty exp) read
  | atMotive fn code exp arg =>
    obtain ⟨_,_,lams,ty,raw,read⟩ := motive_payload graph exp arg
    exact .motive fn code exp arg lams ty raw read

variable {h : Header} {dag : String} {g : Graph} {ks : Roles}
  {x f body : Raw} {e : Proof} {env : Layout}

private def quant (w : Nat) : ErasedKind → Ty → Ty
  | .typeVar => Ty.allTy
  | .motive => Ty.allMotive w

private def specializeBody (k : ErasedKind) (w : Nat) (a t : Ty) (p : Proof) :=
  let s : TypeSubst := TypeSubst.bind k w a
  Proof.adapt (s.act t) (normal (s.act t)) (p.specialize s t)

-- Preserve the source of a conversion until the binder is reached.
private def specializeAt (k : ErasedKind) (w : Nat) (a source : Ty) : Proof → Option Proof
  | .convert t p => specializeAt k w a t p
  | .introTy p =>
    match k,source with
    | .typeVar,.allTy b => some (specializeBody k w a b p)
    | _,_ => none
  | .introMotive p =>
    match k,source with
    | .motive,.allMotive width b => if width = w then some (specializeBody k w a b p) else none
    | _,_ => none
  | _ => none

private abbrev Fit (ks : Roles) := Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)
private abbrev ScopedTy (ks : Roles) := Ty.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

private theorem restore (objects : List Ty) (k : ErasedKind) (w : Nat) (a : Ty) :
    (objects.map (Renaming.insert k.kind).ty).map (TypeSubst.bind k w a).act = objects := by
  rw [List.map_map]
  suffices (TypeSubst.bind k w a).act ∘ (Renaming.insert k.kind).ty = id by rw [this,List.map_id]
  funext x
  cases k with
  | typeVar =>
    rw [Function.comp_apply,TypeSubst.bind,type_subst]
    exact instTy_weakenTy x _
  | motive =>
    change (TypeSubst.bind .motive w a).act (weakenMotive x) = x
    rw [motive_zero a (arity_weakenMotive x w),instMotive_weakenMotive]

private abbrev FamilyFits (ks : Roles) (w : Nat) :=
  Ty.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index+w)

private theorem specialize_body {objects grades a b t w} {k : ErasedKind}
    (read : View (k.kind::ks) body e)
    (ok : Index.check (objects.map (Renaming.insert k.kind).ty) t e)
    (scope : ScopedTy ks (quant w k t)) (fit : Fit (k.kind::ks) e)
    (arg : FamilyFits ks w a) (eq : normal t = normal b) :
    View ks (instantiate [x] 0 body) (specializeBody k w a t e) ∧
      Index.check objects (normal ((TypeSubst.bind k w a).act b)) (specializeBody k w a t e) ∧
      Fit ks (specializeBody k w a t e) ∧
      (specializeBody k w a t e).flow grades = e.flow ((k.kind,.zero)::grades) := by
  let s : TypeSubst := TypeSubst.bind k w a
  let m := ks.count .motive
  let u := ks.count .typeVar
  let n := ks.count .index
  have valid : s.Fits m u n := Fits.bind arg k
  have dom : t.fitsIn (s.motives m) (s.types u) n := by cases k <;> exact scope
  have inside : e.fitsIn (s.motives m) (s.types u) n := by
    cases k <;> simpa [Fit,s,m,u,n,TypeSubst.bind,TypeSubst.motives,types,ErasedKind.kind] using fit
  obtain ⟨checked,bounds⟩ := Proof.specialize_checked valid dom ok inside
  rw [restore] at checked
  have final := Proof.adapted (normal_idem (s.act t)).symm (valid.ty dom) checked bounds
  have target : normal (s.act b) = normal (s.act t) := by
    rw [← s.normal_act b,← eq,s.normal_act]
  change _ ∧ Index.check objects (normal (s.act b)) _ ∧ _
  rw [target]
  refine ⟨(read.specialize k w a t x).adapt _ _,final.1,final.2,?_⟩
  rw [specializeBody,Proof.adapt_flow]
  exact Proof.specialize_flow s t e [] grades k

private theorem specialize_at {objects grades a source b w} {k : ErasedKind}
    (read : Binder ks body e) (ok : Index.check objects source e)
    (fit : Fit ks e) (scope : ScopedTy ks source)
    (arg : FamilyFits ks w a) (eq : normal source = quant w k (normal b)) :
    ∃ z, specializeAt k w a source e = some z ∧
      View ks (instantiate [x] 0 body) z ∧
      Index.check objects (normal ((TypeSubst.bind k w a).act b)) z ∧
      Fit ks z ∧ z.flow grades = e.flow grades := by
  induction read generalizing source with
  | convert _ ih =>
    simp only [Index.check,Fit,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    exact ih ok.2 fit.2 fit.1 (ok.1.trans eq)
  | lam =>
    cases source <;> simp [Index.check] at ok
    cases k <;> simp [normal,arrow,quant] at eq <;> split at eq <;> contradiction
  | intro =>
    cases source <;> simp [Index.check] at ok
    cases k <;> contradiction
  | @introTy p inside =>
    cases source <;> simp [Index.check] at ok
    cases k <;> try contradiction
    refine ⟨_,rfl,?_⟩
    exact specialize_body (k:=.typeVar) inside ok scope (by simpa [Fit,ErasedKind.kind] using fit)
      arg (Ty.allTy.inj eq)
  | @introMotive p inside =>
    cases source <;> simp [Index.check] at ok
    cases k <;> try contradiction
    obtain ⟨rfl,bodyEq⟩ := Ty.allMotive.inj eq
    rw [specializeAt,if_pos rfl]
    refine ⟨_,rfl,?_⟩
    exact specialize_body (k:=.motive) inside ok scope (by simpa [Fit,ErasedKind.kind] using fit)
      arg bodyEq

def appendParameter (act : Proof → Option Proof) : Proof → Option Proof
  | .atTy b a e => (act e).bind (specializeAt .typeVar 0 a (.allTy b))
  | .atMotive w b a e =>
    if b.arityOk 0 w then (act e).bind (specializeAt .motive w a (.allMotive w b))
    else none
  | _ => none

theorem append_parameter {act}
    (graph : readGraph h dag = some g) (yes : erasedField env.roles x)
    (hot : ¬ MethodStep.inert false f) (advance : Action g env f (.lam body) act) :
    Action g env (.app f x) (instantiate [x] 0 body) (appendParameter act) := by
  intro objects grades goal p slots src ok fit
  cases parameter_at graph yes hot src with
  | type fn _ _ _ =>
    simp only [Index.check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨p,hit,view,check,sc,use⟩ := advance (grades:=grades) slots fn ok fit.2
    obtain ⟨z,done,out,valid,bound,same⟩ := specialize_at (x:=x) (grades:=grades)
      (k:=.typeVar) (w:=0) view.binder check sc fit.1.1 fit.1.2 rfl
    rw [type_zero] at valid
    exact ⟨z,by rw [appendParameter,hit,Option.bind_some]; exact done,out,valid,bound,
      Simulates.trans use (Simulates.of_eq (congrArg run same))⟩
  | motive fn _ _ _ _ _ _ _ =>
    simp only [Index.check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨⟨rfl,width⟩,ok⟩ := ok
    obtain ⟨p,hit,view,check,sc,use⟩ := advance (grades:=grades) slots fn ok fit.2
    obtain ⟨z,done,out,valid,bound,same⟩ := specialize_at (x:=x) (grades:=grades)
      (k:=.motive) view.binder check sc fit.1.1 fit.1.2 rfl
    rw [motive_zero _ width] at valid
    exact ⟨z,by rw [appendParameter,if_pos width,hit,Option.bind_some]; exact done,out,valid,bound,
      Simulates.trans use (Simulates.of_eq (congrArg run same))⟩

#print axioms parameter_at
#print axioms append_parameter
end No.EventText.MixedReduct
