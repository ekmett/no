import MixedContext
import IndexReindexUsage

/- A natural argument may share graph syntax with a bound type, but
   their projected lexical roles cannot agree in the same telescope. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Eliminators (spine spine_apps)

private theorem not_form {ks x v f a} (read : readIx ks x = some v)
    (ty : readTy ks f = some a) (eq : f.dataRaw = indexRaw x) : False := by
  have head := type_head f
  rw [eq] at head
  cases x with
  | add => exact head.1 rfl
  | mul => exact head.2 rfl
  | lit =>
    cases f with
    | atom i => cases i <;> contradiction
    | motive j xs =>
      have h := congrArg (fun t => (spine t).1) eq
      simp [Form.dataRaw,spine_apps,indexRaw,spine] at h
    | _ => contradiction
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    obtain ⟨role,_⟩ := read
    cases f with
    | atom j => cases j <;> contradiction
    | motive j xs =>
      have h := congrArg (fun t => (spine t).1) eq
      simp [Form.dataRaw,spine_apps,indexRaw,spine] at h
      subst j
      simp [readTy,resolve,guard,role,Option.bind_eq_some_iff] at ty
    | bound j =>
      have h : j = i := Explicit.Raw.var.inj eq
      subst j
      simp [readTy,resolve,guard,role,Option.bind_eq_some_iff] at ty
    | _ => contradiction

theorem not_type {h dag g n i ks x v a} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : typeArg g ks i = some a) : False := by
  obtain ⟨f,form,typed⟩ := Option.bind_eq_some_iff.mp ty
  have shared {y} (ix : g.index i = some y) (same : indexRaw y = indexRaw x) : False := by
    obtain ⟨j,rfl,rfl⟩ := index_type graph ix form
    exact not_form read typed same
  cases code : g.code i with
  | some node =>
    obtain ⟨j,rfl,rfl⟩ := Graph.index_node exp code
    exact shared (index_var graph code) rfl
  | none =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Graph.expand,code] at exp
      cases ix : g.index i with
      | some y =>
        rw [ix] at exp
        exact shared ix (Option.some.inj exp)
      | none =>
        rw [ix,form] at exp
        exact not_form read typed (Option.some.inj exp)

theorem not_motive {h dag g n i ks x v j k p} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : motiveArg g ks j i k = some p) : False := by
  obtain ⟨t,lams,body⟩ := motiveArg_iff.mp ty
  have no_lam (m : Nat) (hit : peelLams g (m+1) i = some t) : False := by
    simp [peelLams,Option.bind_eq_some_iff] at hit
    obtain ⟨node,code,rest⟩ := hit
    obtain ⟨_,_,rfl⟩ := Graph.index_node exp code
    contradiction
  cases dep : g.dependent j with
  | true => exact no_lam k (by simpa [dep] using lams)
  | false =>
    cases k with
    | succ m => exact no_lam m (by simpa [dep] using lams)
    | zero =>
      simp [dep,peelLams] at lams
      subst t
      exact not_type graph exp read (by simpa [dep] using body)

#print axioms not_type
#print axioms not_motive
end No.EventText.MixedReduct

/- A syntactic index in a selected mixed handler has a unique reading
   in its actual lexical telescope. No type slot can stand in for it. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (spine instantiate)
open Kernel (Grade)

variable {h : Header} {dag : String} {g : Graph} {ks : Roles} {Γ : Context}
  {t body : Raw} {x v : Ix} {e : Proof} {q : Grade} {a b : Ty}

private theorem Evidence.full {allow} (rep : Evidence g ks t e allow)
    (prim : (spine t).1 = .add ∨ (spine t).1 = .mul) :
    2 ≤ (spine t).2.length := by
  induction rep with
  | source exp => exact Graph.no_partial exp prim
  | app _ _ ih | atNat _ _ _ ih | derived _ _ ih | atTy _ _ _ ih | atMotive _ _ _ _ ih =>
    have before := ih prim
    simp only [spine,List.length_append,List.length_singleton]
    omega
  | _ => simp [spine] at prim

private theorem Evidence.no_primitive {op z} (rep : Evidence g ks (.app op z) e)
    (prim : op = .add ∨ op = .mul) : False := by
  rcases prim with rfl|rfl
  · exact (Nat.not_succ_le_self 1) (rep.full (.inl rfl))
  · exact (Nat.not_succ_le_self 1) (rep.full (.inr rfl))

private theorem index_inj {x y} (same : indexRaw x = indexRaw y) : x = y := by
  have parse (x : Ix) : parseIndex (indexRaw x) = some x := parseIndex_iff.mpr rfl
  exact Option.some.inj ((parse x).symm.trans (same ▸ parse y))

private theorem Evidence.indexProof (graph : readGraph h dag = some g)
    (src : Evidence g ks (indexRaw x) e) (read : readIx ks x = some v) : e = .natural v := by
  generalize eq : indexRaw x = z at src
  cases src
  case source exp actual =>
    subst z
    cases actual
    case natural arg =>
      obtain ⟨a,eq,got⟩ := argument_read graph exp arg
      obtain rfl := index_inj eq
      rw [got] at read
      cases read
      rfl
    case var proof code =>
      obtain ⟨_,rfl,slot⟩ := Graph.index_node exp code
      cases slot
      simp [readIx,guard,proof,Option.bind_eq_some_iff] at read
    all_goals
      have h := Graph.index_node exp (by assumption)
      obtain ⟨_,_,bad⟩ := h
      contradiction
  all_goals cases x <;> simp [indexRaw] at eq
  all_goals
    obtain ⟨rfl,_⟩ := eq
    first
    | exact (Evidence.no_primitive (op:=.add) (by assumption) (.inl rfl)).elim
    | exact (Evidence.no_primitive (op:=.mul) (by assumption) (.inr rfl)).elim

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

private theorem introBody {objects} (graph : readGraph h dag = some g)
    (rep : Evidence g ks (.lam body) e) (ok : Index.check objects (.pi q b) e) :
    ∃ p, e = .intro q p ∧ View (.index::ks) body p ∧ Index.check (objects.map weaken) b p := by
  cases rep.expose graph (by simp [MethodStep.inert]) <;> simp [Index.check] at ok
  rename_i src
  obtain ⟨rfl,ok⟩ := ok
  exact ⟨_,rfl,src.view graph,ok⟩

private def specialize (v : Ix) (b : Ty) (p : Proof) :=
  let result := inst b v
  let e := p.reindex (Core.cons v Ix.var)
  if result = normal result then e else .convert result e

-- Both the explicit natural application and the nondependent arrow
-- view occur in the proof language. The index has the same lexical
-- rank in each. Only the dependent elimination normalizes the target.
def applyIndex (v : Ix) : Proof → Option Proof
  | .app _ _ (.intro _ p) _ => some (p.reindex (Core.cons v Ix.var))
  | .atNat _ b (.intro _ p) _ => some (specialize v b p)
  | _ => none

private theorem atIndex {objects grades} {w : Ix}
    (graph : readGraph h dag = some g) (read : readIx ks x = some v)
    (fn : Evidence g ks (.lam body) e) (ok : Index.check objects (.pi q b) e)
    (scope : b.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index+1))
    (fit : e.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index))
    (same : w = v ∨ q = .zero ∧ w = v.normal) :
    ∃ out, applyIndex v (.atNat q b e w) = some out ∧
      View ks (instantiate [indexRaw x] 0 body) out ∧
      Index.check objects (normal (inst b w)) out ∧
      out.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index) ∧
      Simulates ((Proof.atNat q b e w).flow grades) (out.flow grades) := by
  obtain ⟨p,rfl,view,valid⟩ := introBody graph fn ok
  have arg := readIx_fits read
  obtain ⟨checked,inScope⟩ := substituted valid fit arg
  have goal : normal (inst b w) = normal (inst b v) := by
    rcases same with rfl | ⟨_,rfl⟩
    · rfl
    · exact normal_inst_arg ..
  have sim : Simulates ((Proof.atNat q b (.intro q p) w).flow grades)
      ((p.reindex (Core.cons v Ix.var)).flow grades) := by
    rcases same with rfl | ⟨rfl,rfl⟩
    · exact Proof.reindex_flow grades q p _
    · intro budget residual used
      apply Proof.reindex_flow grades .zero p v
      simpa [Proof.flow,Quantitative.arg,run] using used
  rw [goal]
  refine ⟨_,rfl,?_⟩
  simp only [specialize]
  split
  · rename_i eq
    rw [← eq]
    exact ⟨view.subst read,checked,inScope,sim⟩
  · refine ⟨.convert (view.subst read),?_,?_,sim⟩
    · simp [Index.check,normal_idem,checked]
    · exact Bool.and_eq_true_iff.mpr ⟨Scope.inst_fits scope arg,inScope⟩

theorem consume_index (graph : readGraph h dag = some g)
    (read : readIx ks x = some v) (body : Raw) :
    Action g ks (.app (.lam body) (indexRaw x))
      (instantiate [indexRaw x] 0 body) (applyIndex v) := by
  intro objects grades goal p rep ok fit
  generalize argEq : indexRaw x = z at rep
  cases rep.expose graph (by simp [MethodStep.inert]) with
  | app fn arg =>
    subst z
    obtain rfl := arg.indexProof graph read
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨ok,rfl⟩ := ok
    rw [arrow,if_pos rfl] at ok
    obtain ⟨p,rfl,view,valid⟩ := introBody graph fn ok
    obtain ⟨dom,_⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨checked,inScope⟩ := substituted valid (Bool.and_eq_true_iff.mp dom).2 (readIx_fits read)
    rw [inst_weaken] at checked
    exact ⟨_,rfl,view.subst read,checked,inScope,Proof.reindex_flow grades _ p v⟩
  | atNat fn exp arg =>
    subst z
    obtain ⟨_,eq,quoted⟩ := argument_read graph exp arg
    obtain rfl := index_inj eq
    cases Option.some.inj (read.symm.trans quoted)
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨dom,_⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨bnd,fits⟩ := Bool.and_eq_true_iff.mp dom
    exact atIndex graph read fn ok bnd fits (.inl rfl)
  | atTy _ exp arg => subst z; exact (not_type graph exp read arg).elim
  | atMotive _ _ exp arg => subst z; exact (not_motive graph exp read arg).elim
  | derived fn idx =>
    obtain rfl := index_inj argEq
    cases Option.some.inj (read.symm.trans idx)
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨dom,_⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨bnd,fits⟩ := Bool.and_eq_true_iff.mp dom
    exact atIndex graph read fn ok bnd fits (.inr ⟨rfl,rfl⟩)

theorem verified_index {n fs goal objects}
    (graph : readGraph h dag = some g) (roles : bodyRoles n [] goal = some ks)
    (read : readIx ks x = some v)
    (src : Represents g (closeLams n (Demand.plug fs (.app (.lam body) (indexRaw x)))) e)
    (ok : Index.verify objects goal e) :
    ∃ u, applyIn (applyIndex v) n fs e = some u ∧
      View [] (closeLams n (Demand.plug fs (instantiate [indexRaw x] 0 body))) u ∧
      Index.verify objects goal u ∧
      run (u.flow (Index.signature objects)) = run (e.flow (Index.signature objects)) := by
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨scope,fits⟩,typed⟩,used⟩ := ok
  obtain ⟨u,whereAt,view,valid,fit,sim⟩ :=
    lift_action (gs:=Index.signature objects) graph roles
      (by simp [MethodStep.inert]) (consume_index graph read body) src typed fits
  refine ⟨u,whereAt,view,?_,sim.run_eq used⟩
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨scope,fit⟩,valid⟩,sim used⟩

#print axioms consume_index
#print axioms verified_index
end No.EventText.MixedReduct
