import ParameterMethod
import IndexReindexUsage

/- Replay a sequence of mixed arguments at one selected handler.
   Each operand determines its binder role before substitution.
   Preserve the remaining caller frames and linear resources. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (spine instantiate)
open Kernel (Grade)

variable {h : Header} {dag : String} {g : Graph} {ks : Roles} {Γ : Context}
  {t body : Raw} {x v : Ix} {e : Proof} {q : Grade} {a b : Ty}

def quotedNatural : Proof → Option Ix
  | .natural v => some v
  | .convert _ t => quotedNatural t
  | _ => none

private theorem View.full (rep : View ks t e)
    (prim : (spine t).1 = .add ∨ (spine t).1 = .mul) :
    2 ≤ (spine t).2.length := by
  induction rep with
  | @natural _ raw _ _ => cases raw <;> simp [indexRaw,spine] at *
  | convert _ ih => exact ih prim
  | app _ _ ih _ | atNat _ _ _ ih | atTy _ _ ih | atMotive _ _ ih =>
    have before := ih prim
    simp only [spine,List.length_append,List.length_singleton]
    omega
  | _ => simp [spine] at prim

private theorem View.no_primitive {op z} (rep : View ks (.app op z) e)
    (prim : op = .add ∨ op = .mul) : False := by
  rcases prim with rfl|rfl
  · exact (Nat.not_succ_le_self 1) (rep.full (.inl rfl))
  · exact (Nat.not_succ_le_self 1) (rep.full (.inr rfl))

private theorem index_inj {x y} (same : indexRaw x = indexRaw y) : x = y := by
  have parse (x : Ix) : parseIndex (indexRaw x) = some x := parseIndex_iff.mpr rfl
  exact Option.some.inj ((parse x).symm.trans (same ▸ parse y))

-- A derived operand may retain checked conversions around its
-- natural proof. The written arithmetic still has a unique reading.
theorem View.quoted (src : View ks (indexRaw x) e) (read : readIx ks x = some v) :
    quotedNatural e = some v := by
  generalize eq : indexRaw x = z at src
  induction src
  case convert ih => exact ih read eq
  case natural actual =>
    obtain rfl := index_inj eq
    exact actual.symm.trans read
  case localVar hit =>
    cases x <;> simp [indexRaw] at eq
    cases eq
    simp [readIx,guard,hit,Option.bind_eq_some_iff] at read
  all_goals cases x <;> simp [indexRaw] at eq
  all_goals
    obtain ⟨rfl,_⟩ := eq
    first
    | exact (View.no_primitive (op:=.add) (by assumption) (.inl rfl)).elim
    | exact (View.no_primitive (op:=.mul) (by assumption) (.inr rfl)).elim

private theorem Evidence.indexProof (graph : readGraph h dag = some g)
    (src : Evidence g ks (indexRaw x) e) (read : readIx ks x = some v) : e = .natural v := by
  have hit := (src.view graph).quoted read
  cases e <;> simp [quotedNatural] at hit
  · rw [hit]
  · generalize operand : indexRaw x = t at src
    cases src
    case source actual => cases actual

-- The body was checked before the field was substituted. Keeping
-- the original syntax on both sides of this equation matters under
-- binders whose arithmetic only becomes closed at this application.
private theorem substituted {m u n : Nat} {Γ : List Ty}
    (checked : Index.check (Γ.map weaken) b e) (scope : e.fitsIn m u (n+1)) (arg : v.fits n) :
    Index.check Γ (inst b v) (e.reindex (Core.cons v Ix.var)) ∧
      (e.reindex (Core.cons v Ix.var)).fitsIn m u n := by
  have result := Proof.reindex_checked (Scope.Within.one arg) checked scope
  have clear : (Γ.map weaken).map (Index.map (Core.cons v Ix.var)) = Γ := by
    rw [List.map_map]
    have eq : Index.map (Core.cons v Ix.var) ∘ weaken = id := funext fun _ => inst_weaken ..
    rw [eq,List.map_id]
  rw [clear] at result
  exact result

-- An earlier natural substitution can close part of a result type.
-- Follow the checked conversion on that lambda, preserving its actual
-- role. A natural domain in an ordinary arrow still binds an object.
private def consume (v : Ix) (source : Ty) : Proof → Option Proof
  | .convert a e => consume v a e
  | .intro _ e =>
    match source with
    | .pi _ b => some (.convert (inst b v) (e.reindex (Core.cons v Ix.var)))
    | _ => none
  | .lam _ e =>
    match source with
    | .arr _ (.base .nat) b => some (.convert b (e.supply 0 (.natural v)))
    | _ => none
  | _ => none

private theorem converted {objects grades} {source goal : Ty}
    (read : readIx ks x = some v) (view : Binder ks body e)
    (ok : Index.check objects source e)
    (fit : e.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index))
    (sc : source.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index))
    (piAt : normal source = .pi q (normal b)) (out : normal (inst b v) = normal goal) :
    ∃ z, consume v source e = some z ∧ View ks (instantiate [indexRaw x] 0 body) z ∧
      Index.check objects goal z ∧
      z.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index) ∧
      Simulates (.seq (e.flow grades) (Quantitative.arg q (v.flow grades))) (z.flow grades) := by
  induction view generalizing source with
  | convert _ ih =>
    rw [consume]
    simp only [Index.check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    exact ih ok.2 fit.2 fit.1 (ok.1.trans piAt)
  | @lam p d inner =>
    cases source <;> simp [Index.check] at ok
    rename_i d' dom result
    obtain ⟨rfl,ok⟩ := ok
    simp only [normal,arrow] at piAt
    split at piAt <;> try contradiction
    rename_i nat
    obtain rfl := normal_nat nat
    obtain ⟨rfl,eq⟩ := Ty.pi.inj piAt
    have resultEq : normal result = normal goal := by
      rw [← out,← normal_inst,← eq,inst_weaken,normal_idem]
    exact ⟨_,rfl,.convert (View.supply (.natural read) inner),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true resultEq,Proof.supply_checked ok (x:=.natural v) (decide_eq_true rfl)⟩,
      Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp sc).2,
        Proof.supply_fits (e:=p) (x:=.natural v) fit (readIx_fits read) 0⟩,
      Proof.supply_flow grades d p (.natural v)⟩
  | @intro p d inner =>
    cases source <;> simp [Index.check] at ok
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨rfl,eq⟩ := Ty.pi.inj piAt
    obtain ⟨checked,inScope⟩ := substituted ok fit (readIx_fits read)
    have converted := (inst_congr eq (rfl : v.normal = v.normal)).trans out
    exact ⟨_,rfl,.convert (inner.subst read),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true converted,checked⟩,
      Bool.and_eq_true_iff.mpr ⟨Scope.inst_fits sc (readIx_fits read),inScope⟩,
      Proof.reindex_flow grades d p v⟩
  | introTy | introMotive =>
    cases source <;> simp [Index.check] at ok
    contradiction

private def next (v : Ix) (tag : Option Ty) : Proof → Option Proof
  | .intro _ p =>
    let e := p.reindex (Core.cons v Ix.var)
    match tag with
    | none => some e
    | some b =>
      let a := inst b v
      some (if a = normal a then e else .convert a e)
  | .convert a p => consume v a p
  | _ => none

def Target (ks : Roles) (v : Ix) (b goal : Ty) : Option Ty → Prop
  | none => b = weaken goal
  | some a => a = b ∧ goal = normal (inst b v) ∧
      b.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index+1)

private theorem Target.same {goal tag} (t : Target ks v b goal tag) :
    normal (inst b v) = normal goal := by
  cases tag with
  | none =>
    have eq : b = weaken goal := t
    rw [eq,inst_weaken]
  | some =>
    obtain ⟨_,rfl,_⟩ := t
    rw [normal_idem]

theorem next_valid {objects grades} {goal tag}
    (read : readIx ks x = some v) (view : View ks (.lam body) e)
    (ok : Index.check objects (.pi q b) e)
    (fit : e.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index))
    (target : Target ks v b goal tag) :
    ∃ z, next v tag e = some z ∧ View ks (instantiate [indexRaw x] 0 body) z ∧
      Index.check objects goal z ∧
      z.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index) ∧
      Simulates (.seq (e.flow grades) (Quantitative.arg q (v.flow grades))) (z.flow grades) := by
  cases view.binder
  case convert inner =>
    simp only [Index.check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    exact converted read inner ok.2 fit.2 fit.1 ok.1 target.same
  all_goals simp [Index.check] at ok
  rename_i p d arg
  obtain ⟨rfl,ok⟩ := ok
  obtain ⟨checked,scope⟩ := substituted ok fit (readIx_fits read)
  have body := arg.subst read
  cases tag with
  | none =>
    have eq : b = weaken goal := target
    rw [eq,inst_weaken] at checked
    exact ⟨_,rfl,body,checked,scope,Proof.reindex_flow grades d p v⟩
  | some a =>
    obtain ⟨rfl,rfl,inScope⟩ := target
    refine ⟨_,rfl,?_⟩
    split
    · rename_i same
      rw [← same]
      exact ⟨body,checked,scope,Proof.reindex_flow grades d p v⟩
    · exact ⟨.convert body,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (normal_idem _).symm,checked⟩,
        Bool.and_eq_true_iff.mpr ⟨Scope.inst_fits inScope (readIx_fits read),scope⟩,
        Proof.reindex_flow grades d p v⟩

variable {env : Layout}

private theorem continueAt {objects : List Ty} {grades w act f goal tag}
    (read : readIx env.roles x = some v) (slots : objects.map shape = env.slots)
    (advance : LocalAction g env f (.lam body) act objects grades) (fn : Evidence g env.roles f e)
    (ok : Index.check objects (.pi q b) e)
    (fit : e.fitsIn (env.roles.count .motive) (env.roles.count .typeVar) (env.roles.count .index))
    (target : Target env.roles v b goal tag) (same : w = v ∨ q = .zero) :
    ∃ z, (act e).bind (next v tag) = some z ∧ View env.roles (instantiate [indexRaw x] 0 body) z ∧
      Index.check objects goal z ∧
      z.fitsIn (env.roles.count .motive) (env.roles.count .typeVar) (env.roles.count .index) ∧
      Simulates (.seq (e.flow grades) (Quantitative.arg q (Ix.flow grades w))) (z.flow grades) := by
  obtain ⟨p,hit,view,typed,fits,used⟩ := advance slots fn ok fit
  obtain ⟨z,done,out,valid,scope,step⟩ := next_valid (grades:=grades) read view typed fits target
  refine ⟨z,by rw [hit,Option.bind_some]; exact done,out,valid,scope,?_⟩
  have sim : Simulates (.seq (e.flow grades) (Quantitative.arg q (v.flow grades))) (z.flow grades) :=
    Simulates.trans (used.after _) step
  rcases same with rfl | rfl
  · exact @sim
  · intro budget residual paid
    apply sim
    simpa [Quantitative.arg,run] using paid

-- Keep the role carried by the actual application evidence. An object
-- application at natural domain has a nondependent arrow result.
def appendIndex (act : Proof → Option Proof) (v : Ix) : Proof → Option Proof
  | .app _ _ f _ => (act f).bind (next v none)
  | .atNat _ b f _ => (act f).bind (next v (some b))
  | _ => none

private theorem append_index {objects grades} {act f}
    (graph : readGraph h dag = some g) (read : readIx env.roles x = some v)
    (hot : ¬ MethodStep.inert false f)
    (advance : LocalAction g env f (.lam body) act objects grades) :
    LocalAction g env (.app f (indexRaw x))
      (instantiate [indexRaw x] 0 body) (appendIndex act v) objects grades := by
  intro goal p slots rep ok fit
  generalize argEq : indexRaw x = z at rep
  cases rep.expose graph (fun h => hot h.1) with
  | app fn arg =>
    subst z
    obtain rfl := arg.indexProof graph read
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨ok,rfl⟩ := ok
    rw [arrow,if_pos rfl] at ok
    obtain ⟨dom,_⟩ := Bool.and_eq_true_iff.mp fit
    exact continueAt (tag:=none) (grades:=grades) read slots advance fn ok
      (Bool.and_eq_true_iff.mp dom).2 rfl (.inl rfl)
  | atNat fn exp arg =>
    subst z
    obtain ⟨_,eq,quoted⟩ := argument_read graph exp arg
    obtain rfl := index_inj eq
    cases Option.some.inj (read.symm.trans quoted)
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨dom,_⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨bnd,fits⟩ := Bool.and_eq_true_iff.mp dom
    exact continueAt (tag:=some _) (grades:=grades) read slots advance fn ok fits
      ⟨rfl,rfl,bnd⟩ (.inl rfl)
  | atTy _ exp arg => subst z; exact (not_type graph exp read arg).elim
  | atMotive _ _ exp arg => subst z; exact (not_motive graph exp read arg).elim
  | derived fn idx =>
    obtain rfl := index_inj argEq
    cases Option.some.inj (read.symm.trans idx)
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨dom,_⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨bnd,fits⟩ := Bool.and_eq_true_iff.mp dom
    exact continueAt (tag:=some _) (grades:=grades) read slots advance fn ok fits
      ⟨rfl,normal_inst_arg ..,bnd⟩ (.inr rfl)

-- Conversion can alter the spelling of both domain and codomain.
-- Keep the original argument annotation at its old type when the
-- checked body expects a different but convertible type.
private def objectThrough (d : Ty) (arg : Proof) (source : Ty) : Proof → Option Proof
  | .convert a p => objectThrough d arg a p
  | .lam _ p =>
    match source with
    | .arr _ a b => some (.convert b (p.supply 0 (Proof.adapt d a arg)))
    | _ => none
  | _ => none

private abbrev Fit (ks : Roles) := Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)
private abbrev ScopedTy (ks : Roles) := Ty.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

private theorem transported {objects grades} {d source goal : Ty} {arg : Proof}
    (view : Binder ks body e) (input : View ks t arg)
    (ok : Index.check objects source e) (supplied : Index.check objects d arg)
    (fit : Fit ks e) (scope : ScopedTy ks source) (argFit : Fit ks arg) (dom : ScopedTy ks d)
    (eq : normal source = .arr q (normal d) (normal goal)) :
    ∃ z, objectThrough d arg source e = some z ∧ View ks (instantiate [t] 0 body) z ∧
      Index.check objects goal z ∧ Fit ks z ∧
      Simulates (.seq (e.flow grades) (Quantitative.arg q (arg.flow grades))) (z.flow grades) := by
  induction view generalizing source with
  | convert _ ih =>
    simp only [Index.check,Fit,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    exact ih ok.2 fit.2 fit.1 (ok.1.trans eq)
  | intro | introTy | introMotive =>
    cases source <;> simp [Index.check] at ok
    contradiction
  | @lam p grade inner =>
    cases source <;> simp [Index.check] at ok
    rename_i d' domain result
    obtain ⟨rfl,ok⟩ := ok
    simp only [normal,arrow] at eq
    split at eq <;> try contradiction
    obtain ⟨rfl,eqDom,eqBody⟩ := Ty.arr.inj eq
    have raw := input.adapt d domain
    obtain ⟨typed,sc⟩ := Proof.adapted eqDom.symm dom supplied argFit
    have sim := @Proof.supply_flow grades grade p (Proof.adapt d domain arg)
    rw [Proof.adapt_flow] at sim
    exact ⟨_,rfl,.convert (View.supply raw inner),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true eqBody,Proof.supply_checked ok typed⟩,
      Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp scope).2,
        Proof.supply_fits (e:=p) fit sc 0⟩,sim⟩

private def substituteObject (d : Ty) (arg : Proof) : Proof → Option Proof
  | .lam _ e => some (e.supply 0 arg)
  | .convert a p => objectThrough d arg a p
  | _ => none

theorem object_valid {objects grades} {d goal : Ty} {arg : Proof}
    (notNat : d ≠ .base .nat) (view : View ks (.lam body) e) (input : View ks t arg)
    (ok : Index.check objects (.arr q d goal) e) (supplied : Index.check objects d arg)
    (fit : Fit ks e) (argFit : Fit ks arg) (dom : ScopedTy ks d) :
    ∃ z, substituteObject d arg e = some z ∧ View ks (instantiate [t] 0 body) z ∧
      Index.check objects goal z ∧ Fit ks z ∧
      Simulates (.seq (e.flow grades) (Quantitative.arg q (arg.flow grades))) (z.flow grades) := by
  cases view.binder with
  | convert inner =>
    simp only [Index.check,Fit,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    have eq := ok.1
    rw [normal,arrow,if_neg (fun h => notNat (normal_nat h))] at eq
    exact transported inner input ok.2 supplied fit.2 fit.1 argFit dom eq
  | @lam p grade inner =>
    simp [Index.check] at ok
    obtain ⟨rfl,ok⟩ := ok
    exact ⟨_,rfl,View.supply input inner,Proof.supply_checked ok supplied,
      Proof.supply_fits (e:=p) fit argFit 0,Proof.supply_flow grades _ _ arg⟩
  | _ => contradiction

def appendObject (act : Proof → Option Proof) : Proof → Option Proof
  | .app _ a f arg => (act f).bind (substituteObject a arg)
  | _ => none

theorem append_object {objects grades} {f act}
    (graph : readGraph h dag = some g) (role : ObjectRole env t)
    (hot : ¬ MethodStep.inert false f)
    (advance : LocalAction g env f (.lam body) act objects grades) :
    LocalAction g env (.app f t) (instantiate [t] 0 body) (appendObject act) objects grades := by
  intro goal p slots rep ok fit
  obtain ⟨q,d,head,arg,rfl,proper,fn,operand⟩ := role.application graph slots hot rep ok
  simp only [Index.check,arrow,if_neg proper,Bool.and_eq_true] at ok
  obtain ⟨⟨dom,fit⟩,scope⟩ :=
    (show (_ ∧ _) ∧ _ from by simpa only [Proof.fitsIn,Bool.and_eq_true] using fit)
  obtain ⟨_,hit,view,typed,inScope,used⟩ := advance slots fn ok.1 fit
  obtain ⟨out,step,raw,valid,sc,sim⟩ :=
    object_valid (grades:=grades) proper view (operand.view graph) typed ok.2 inScope scope dom
  exact ⟨out,by rw [appendObject,hit,Option.bind_some]; exact step,raw,valid,sc,
    Simulates.trans (used.after _) sim⟩

-- A read index carries its precise natural rank. An object keeps its
-- complete typed operand and the domain recorded by its application.
-- A type or motive uses the telescope in its checked application.
inductive Field where
  | index (i : Ix)
  | object
  | parameter

def classify (env : Layout) (x : Raw) : Option Field :=
  match (parseIndex x).bind (readIx env.roles) with
  | some i => some (.index i)
  | none =>
    if erasedField env.roles x then some .parameter
    else if eligible env x then some .object else none

inductive Field.At (env : Layout) : Raw → Field → Prop where
  | index : readIx env.roles termIx = some i → Field.At env (indexRaw termIx) (.index i)
  | object : ObjectRole env operand → Field.At env operand .object
  | parameter : erasedField env.roles operand → Field.At env operand .parameter

theorem classified {arg field} (seen : classify env arg = some field) : Field.At env arg field := by
  unfold classify at seen
  split at seen
  · rename_i hit
    obtain ⟨i,raw,read⟩ := Option.bind_eq_some_iff.mp hit
    cases seen
    rw [parseIndex_iff.mp raw]
    exact .index read
  · split at seen
    · cases seen; exact .parameter (by assumption)
    split at seen <;> try contradiction
    cases seen
    exact .object (object_role (by assumption))

private def appendField (act : Proof → Option Proof) : Field → Proof → Option Proof
  | .index i => appendIndex act i
  | .object => appendObject act
  | .parameter => appendParameter act

private theorem append_field {objects grades} {x v act f} (graph : readGraph h dag = some g)
    (hit : Field.At env x v) (hot : ¬ MethodStep.inert false f)
    (advance : LocalAction g env f (.lam body) act objects grades) :
    LocalAction g env (.app f x) (instantiate [x] 0 body) (appendField act v) objects grades := by
  cases hit with
  | index read => exact append_index graph read hot advance
  | object proper => exact append_object graph proper hot advance
  | parameter erased => exact append_parameter graph erased hot advance

-- Earlier raw arguments are lifted over the remaining lambda. Removing
-- that binder cannot substitute into any of those arguments.
private theorem past (x t : Raw) (d i : Nat) :
    Eliminators.instantiate [x] (i+d) (Eliminators.lift (d+1) i t) = Eliminators.lift d i t := by
  induction t generalizing i with
  | var j =>
    by_cases h : j < i
    · simp [Eliminators.lift,Eliminators.instantiate,h,show j < i+d by omega]
    · have skip : j+(d+1)-(i+d)=j-i+1 := by omega
      simp [Eliminators.lift,Eliminators.instantiate,h,show ¬j+(d+1)<i+d by omega,skip,
        Eliminators.read,show j-i+(i+d)=j+d by omega]
  | _ => simp_all [Eliminators.lift,Eliminators.instantiate,show ∀ k, k+d+1=k+1+d by omega]

private theorem insert_newest (x t : Raw) (env : List Raw) (d : Nat) :
    Eliminators.instantiate [x] d (Eliminators.instantiate env (d+1) t) = Eliminators.instantiate (x::env) d t := by
  induction t generalizing d with
  | var i =>
    by_cases lo : i < d
    · simp [Eliminators.instantiate,lo,show i < d+1 by omega]
    by_cases same : i = d
    · subst i
      simp [Eliminators.instantiate,Eliminators.read]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1+d := ⟨i-d-1,by omega⟩
    have keep := past x (Eliminators.read env j) d 0
    rw [Nat.zero_add] at keep
    simp [Eliminators.instantiate,lo,show ¬j+1+d < d+1 by omega,show j+1+d-(d+1)=j by omega,keep]
    simp [Eliminators.read]
  | _ => simp_all [Eliminators.instantiate]

-- Keep the order of the original mixed telescope, including erased
-- fields. Each step consumes the immediately preceding result.
inductive Inputs (env : Layout) : List Raw → List Field → Prop where
  | nil : Inputs env [] []
  | push : Inputs env xs vs → Field.At env arg field →
      Inputs env (xs ++ [arg]) (vs ++ [field])

theorem Inputs.prepend {xs vs arg field} (prior : Inputs env xs vs) (hit : Field.At env arg field) :
    Inputs env (arg::xs) (field::vs) := by
  induction prior with
  | nil => exact Inputs.push .nil hit
  | push _ arg ih => exact ih.push arg

def applyFrom (f : Proof → Option Proof) (vs : List Field) := vs.foldl appendField f

def applyInputs := applyFrom some

private theorem expose_args {xs : List Raw} (start : ¬ MethodStep.inert false body) :
    ¬ MethodStep.inert false (Eliminators.apps body xs) := by
  induction xs generalizing body with
  | nil => exact start
  | cons x _ ih => exact ih (body:=.app body x) (fun h => start h.1)

private theorem one_more (n : Nat) (b : Raw) :
    closeLams (n+1) b = closeLams n (.lam b) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Raw.lam ih

-- The same argument action applies both after selecting a handler
-- and after opening a separately checked definition at its head.
theorem consume_from {objects grades xs vs source f}
    (graph : readGraph h dag = some g) (read : Inputs env xs vs)
    (hot : xs ≠ [] → ¬ MethodStep.inert false source)
    (start : LocalAction g env source (closeLams xs.length body) f objects grades) :
    LocalAction g env (Eliminators.apps source xs)
      (instantiate xs.reverse 0 body) (applyFrom f vs) objects grades := by
  induction read generalizing body with
  | nil =>
    rw [List.reverse_nil,← Eliminators.serial_parallel]
    exact start
  | @push xs vs x v _ hit ih =>
    have active := hot (by simp)
    rw [List.length_append,List.length_singleton,one_more] at start
    rw [applyFrom,List.foldl_append,List.foldl_cons,List.foldl_nil,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,← insert_newest,
      Eliminators.apps,List.foldl_append]
    intro a p slots rep ok fit
    exact append_field graph hit (expose_args active) (ih (fun _ => active) start) slots rep ok fit

theorem consume_inputs {xs vs}
    (graph : readGraph h dag = some g) (read : Inputs env xs vs) (body : Raw) :
    Action g env (Eliminators.apps (closeLams xs.length body) xs)
      (instantiate xs.reverse 0 body) (applyInputs vs) := by
  intro objects grades
  apply consume_from graph read
  · intro nonempty
    cases xs <;> simp_all [closeLams,MethodStep.inert]
  · intro goal p slots rep ok fit
    exact ⟨p,rfl,rep.view graph,ok,fit,Simulates.refl _⟩

theorem active {body arg : Raw} (xs : List Raw)
    (start : ¬ MethodStep.inert false body) :
    ¬ MethodStep.inert true (Eliminators.apps body (arg::xs)) := by
  induction xs generalizing body arg with
  | nil => exact fun h => start h.1
  | cons x _ ih => exact ih (body:=.app body arg) (arg:=x) (fun h => start h.1)

theorem verified_local {n fs goal objects x y act}
    (graph : readGraph h dag = some g)
    (roles : bodyLayout n (layout objects) goal = some env)
    (hot : ¬ MethodStep.inert true x) (step : ∀ {ctx gs},
      Extension ⟨[],objects,Index.signature objects⟩ ⟨env.roles,ctx,gs⟩ →
      LocalAction g env x y act ctx gs)
    (src : Represents g (closeLams n (Demand.plug fs x)) e)
    (ok : Index.verify objects goal e) :
    ∃ u, applyIn act n fs e = some u ∧
      View [] (closeLams n (Demand.plug fs y)) u ∧ Index.verify objects goal u ∧
      run (u.flow (Index.signature objects)) = run (e.flow (Index.signature objects)) := by
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨scope,fits⟩,typed⟩,used⟩ := ok
  obtain ⟨u,whereAt,view,valid,fit,sim⟩ :=
    lift_scoped (gs:=Index.signature objects) .here graph rfl roles hot step
      src typed fits
  refine ⟨u,whereAt,view,?_,sim.run_eq used⟩
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨scope,fit⟩,valid⟩,sim used⟩

theorem verified_action {n fs goal objects x y act}
    (graph : readGraph h dag = some g)
    (roles : bodyLayout n (layout objects) goal = some env)
    (hot : ¬ MethodStep.inert true x) (step : Action g env x y act)
    (src : Represents g (closeLams n (Demand.plug fs x)) e)
    (ok : Index.verify objects goal e) :
    ∃ u, applyIn act n fs e = some u ∧
      View [] (closeLams n (Demand.plug fs y)) u ∧ Index.verify objects goal u ∧
      run (u.flow (Index.signature objects)) = run (e.flow (Index.signature objects)) := by
  exact verified_local graph roles hot (fun _ => step) src ok

theorem verified_inputs {n fs goal objects xs vs}
    (graph : readGraph h dag = some g)
    (roles : bodyLayout n (layout objects) goal = some env)
    (read : Inputs env xs vs) (more : xs ≠ [])
    (src : Represents g (closeLams n (Demand.plug fs
      (Eliminators.apps (closeLams xs.length body) xs))) e)
    (ok : Index.verify objects goal e) :
    ∃ u, applyIn (applyInputs vs) n fs e = some u ∧
      View [] (closeLams n (Demand.plug fs (instantiate xs.reverse 0 body))) u ∧
      Index.verify objects goal u ∧
      run (u.flow (Index.signature objects)) = run (e.flow (Index.signature objects)) := by
  have hot : ¬ MethodStep.inert true (Eliminators.apps (closeLams xs.length body) xs) := by
    cases xs with
    | nil => contradiction
    | cons x xs => exact active xs (by simp [closeLams,MethodStep.inert])
  exact verified_action graph roles hot (consume_inputs graph read body) src ok

#print axioms View.quoted
#print axioms verified_local
#print axioms verified_action
#print axioms consume_from
#print axioms append_object
#print axioms classified
#print axioms consume_inputs
#print axioms verified_inputs
end No.EventText.MixedReduct
