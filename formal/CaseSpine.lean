import CaseDemand
import CaseTrack

/- Recover the checked application spine inside a lexical context. An
   edge carries the exact charge of its operand. Replacing the head
   keeps every argument in its own context, including erased indices. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage CasePrefix
open Explicit (Raw)
open Eliminators (apps spine_apps Ref refs)
open Kernel (Grade)
open Quantitative (arg)
open CaseFlow (mixedGrades)

structure Context where
  roles : Roles
  objects : List Ty
  grades : Grades

abbrev Context.motives (Γ : Context) := Γ.roles.count .motive
abbrev Context.types (Γ : Context) := Γ.roles.count .typeVar
abbrev Context.indices (Γ : Context) := Γ.roles.count .index
abbrev Context.fits (Γ : Context) := Ty.fitsIn Γ.motives Γ.types Γ.indices
abbrev Context.fitsTerm (Γ : Context) := Proof.fitsIn Γ.motives Γ.types Γ.indices
def Context.lookup (Γ : Context) (slot : Nat) := Γ.objects[Γ.roles.count .proof + slot]?
def Context.free (Γ : Context) (slot : Nat) :=
  ∀ n, Index.use .proof Γ.grades (Γ.roles.count .proof + slot) n = .skip

-- Graph references keep the exact lexical roles of the source. The
-- surrounding lambdas, projections and applications are reconstructed.
-- A proof can stop at a source node. To inspect a reconstructed
-- frame, require its outermost constructor to be explicit instead.
inductive Evidence (g : Graph) : Roles → Raw → Proof → (allowSource : Bool := true) → Prop
  | source : g.expand n i = some x → IndexEvents.Reads g ks i e → Evidence g ks x e true
  | cases : Evidence g ks s e → Evidence g ks l x → Evidence g ks r y →
      Evidence g ks (.cases s l r) (.cases a b e x y) allow
  | fst : Evidence g ks h e → Evidence g ks (.proj true h) (.fst b e) allow
  | snd : Evidence g ks h e → Evidence g ks (.proj false h) (.snd a e) allow
  | app : Evidence g ks f e → Evidence g ks x u → Evidence g ks (.app f x) (.app q a e u) allow
  -- An induction hypothesis can compute a fresh arithmetic argument.
  -- Check its exact raw syntax against the same lexical roles.
  | derived : Evidence g ks f e → readIx ks y = some u →
      Evidence g ks (.app f (indexRaw y)) (.atNat .zero b e u.normal) allow
  | atNat : Evidence g ks f e → g.expand n i = some x → argument g ks i = some u →
      Evidence g ks (.app f x) (.atNat q b e u) allow
  | atTy : Evidence g ks f e → g.expand n i = some x → typeArg g ks i = some a →
      Evidence g ks (.app f x) (.atTy b a e) allow
  | atMotive : Evidence g ks f e → g.code k = some (.app j i) →
      g.expand n i = some x → motiveArg g ks j i arity = some p →
      Evidence g ks (.app f x) (.atMotive arity b p e) allow
  | lam : Evidence g (.proof::ks) x e → Evidence g ks (.lam x) (.lam q e) allow
  | intro : Evidence g (.index::ks) x e → Evidence g ks (.lam x) (.intro q e) allow
  | introTy : Evidence g (.typeVar::ks) x e → Evidence g ks (.lam x) (.introTy e) allow
  | introMotive : Evidence g (.motive::ks) x e → Evidence g ks (.lam x) (.introMotive e) allow

abbrev Represents (g : Graph) := fun x e => Evidence g [] x e

def Typed (g : Graph) (Γ : Context) (x : Raw) (a : Ty) (v : Flow) :=
  ∃ e, Evidence g Γ.roles x e ∧ Index.check Γ.objects a e ∧ Γ.fitsTerm e ∧ e.flow Γ.grades = v

def Node (g : Graph) (Γ : Context) (x : Raw) (a : Ty) (v : Flow) :=
  ∃ n i e, g.expand n i = some x ∧ IndexEvents.Reads g Γ.roles i e ∧ Index.check Γ.objects a e ∧
    Γ.fitsTerm e ∧ e.flow Γ.grades = v

inductive Edge (g : Graph) (Γ : Context) : Ty → Raw → Ty → (Flow → Flow) → Prop
  | app : Node g Γ x a v → Γ.fits a → Edge g Γ (arrow q a t) x t (fun u => .seq u (arg q v))
  | atNat : g.expand n i = some x → argument g Γ.roles i = some u →
      b.fitsIn Γ.motives Γ.types (Γ.indices+1) → u.fits Γ.indices →
      Edge g Γ (.pi q b) x (normal (inst b u)) (fun v => .seq v (arg q (u.flow Γ.grades)))
  | atTy : g.expand n i = some x → typeArg g Γ.roles i = some a →
      b.fitsIn Γ.motives (Γ.types+1) Γ.indices → Γ.fits a →
      Edge g Γ (.allTy b) x (normal (instTy b a)) id
  | atMotive : g.code k = some (.app j i) → g.expand n i = some x →
      motiveArg g Γ.roles j i arity = some p → b.arityOk 0 arity →
      b.fitsIn (Γ.motives+1) Γ.types Γ.indices → p.fitsIn Γ.motives Γ.types (Γ.indices+arity) →
      Edge g Γ (.allMotive arity b) x (normal (instMotive b p)) id

inductive Spine (g : Graph) (Γ : Context) (slot : Nat) : List Raw → Ty → Flow → Prop
  | start : Γ.lookup slot = some t → Spine g Γ slot [] t .skip
  | push : Spine g Γ slot xs a u → Edge g Γ a x b charge → Spine g Γ slot (xs ++ [x]) b (charge u)

variable {g : Graph} {Γ : Context} {h : Header} {dag : String} {k n slot : Nat}
  {a b c t r : Ty} {xs : List Raw} {f x : Raw} {e : Proof} {u v : Flow} {charge : Flow → Flow}

-- The head can itself be selected from a pair. Keep the argument read
-- from the original application, including its checked specialization.
theorem Node.application {f x}
    (graph : readGraph h dag = some g) (node : Node g Γ (.app f x) t u)
    (present : Ref.global (objectKey slot) ∈ refs 0 (.app f x)) :
    ∃ a w charge, Node g Γ f a w ∧ Edge g Γ a x t charge ∧ u = charge w := by
  obtain ⟨fuel,pos,_,raw,read,checked,fits,rfl⟩ := node
  cases fuel with
  | zero => contradiction
  | succ n =>
    have parts : ∃ i j, g.code pos = some (.app i j) ∧
        g.expand n i = some f ∧ g.expand n j = some x := by
      rcases List.mem_append.mp present with left | right
      · obtain ⟨i,fn,j,src,arg⟩ := Demand.expose (.arg x) left raw
        exact ⟨i,j,src,fn,arg⟩
      · obtain ⟨j,arg,i,src,fn⟩ := Demand.expose (.subject f) right raw
        exact ⟨i,j,src,fn,arg⟩
    obtain ⟨i,j,src,fn,operand⟩ := parts
    cases read
    case natural arg => exact (CaseFlow.no_ix graph src (by simp) arg).elim
    case atMotive sf sx link =>
      obtain ⟨rfl,rfl⟩ := CheckEvents.Node.app.inj (Option.some.inj (src.symm.trans link))
      simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at checked
      simp [Context.fitsTerm,Proof.fitsIn] at fits
      obtain ⟨⟨rfl,arity⟩,tf⟩ := checked
      exact ⟨_,_,id,⟨_,_,_,fn,sf,tf,fits.2,rfl⟩,
        .atMotive src operand sx arity fits.1.1 fits.1.2,rfl⟩
    all_goals simp only [src,Option.some.injEq,CheckEvents.Node.app.injEq,reduceCtorEq] at *
    all_goals simp [Index.check] at checked
    all_goals simp [Context.fitsTerm,Proof.fitsIn] at fits
    case app sf sx eq =>
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_,_,fun v => .seq v _,⟨_,_,_,fn,sf,checked.1,fits.1.2,rfl⟩,
        .app ⟨_,_,_,operand,sx,checked.2,fits.2,rfl⟩ fits.1.1,rfl⟩
    case atNat sf sx eq =>
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨rfl,tf⟩ := checked
      exact ⟨_,_,fun v => .seq v _,⟨_,_,_,fn,sf,tf,fits.1.2,rfl⟩,
        .atNat operand sx fits.1.1 fits.2,rfl⟩
    case atTy sf sx eq =>
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨rfl,tf⟩ := checked
      exact ⟨_,_,id,⟨_,_,_,fn,sf,tf,fits.2,rfl⟩,.atTy operand sx fits.1.1 fits.1.2,rfl⟩

-- The base of a constructor or operator spine is an actual global in
-- the source graph. Type and index cells cannot provide this object.
private theorem Node.global (graph : readGraph h dag = some g) (free : Γ.free slot)
    (node : Node g Γ (.atom (objectKey slot)) t u) : Spine g Γ slot [] t u := by
  obtain ⟨n,k,e,exp,read,checked,fit,rfl⟩ := node
  clear fit
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand] at exp
    cases src : g.code k with
    | none =>
      rw [src] at exp
      cases idx : g.index k with
      | some z => rw [idx] at exp; cases z <;> simp [indexRaw] at exp
      | none =>
        rw [idx] at exp
        obtain ⟨z,_,eq⟩ := Option.map_eq_some_iff.mp exp
        have impossible := z.not_object slot 0
        simp [eq,refs] at impossible
    | some op =>
      cases op <;> simp [src,Option.bind_eq_some_iff] at exp
      rename_i s
      have same : s = slot := by unfold objectKey at exp; omega
      subst s
      cases read
      case natural arg => exact (CaseFlow.no_ix graph src (by simp) arg).elim
      all_goals simp [src] at *
      subst_vars
      rw [Proof.flow,free]
      exact .start (by simpa [Index.check,Context.lookup] using checked)

private theorem Node.spine (graph : readGraph h dag = some g) (free : Γ.free slot)
    (node : Node g Γ (apps (.atom (objectKey slot)) xs) t u) :
    Spine g Γ slot xs t u := by
  rw [← List.reverse_reverse xs] at node ⊢
  generalize xs.reverse = ys at node ⊢
  induction ys generalizing t u with
  | nil => exact Node.global graph free node
  | cons x ys ih =>
    rw [List.reverse_cons] at node ⊢
    let f := apps (.atom (objectKey slot)) ys.reverse
    have eq : apps (.atom (objectKey slot)) (ys.reverse ++ [x]) = .app f x := by
      simp [f,apps,List.foldl_append]
    rw [eq] at node
    have present : Ref.global (objectKey slot) ∈ refs 0 f :=
      CaseFlow.head_ref (by simp [f,spine_apps,Eliminators.spine])
    obtain ⟨_,_,_,prior,edge,rfl⟩ := node.application graph (List.mem_append_left _ present)
    exact (ih prior).push edge

theorem from_graph (graph : readGraph h dag = some g) (free : Γ.free slot)
    (read : IndexEvents.Reads g Γ.roles k e)
    (checked : Index.check Γ.objects t e) (fits : Γ.fitsTerm e)
    (exp : g.expand n k = some (apps (.atom (objectKey slot)) xs)) :
    Spine g Γ slot xs t (e.flow Γ.grades) :=
  Node.spine graph free ⟨n,k,e,exp,read,checked,fits,rfl⟩

theorem Spine.pop (sp : Spine g Γ slot (xs ++ [x]) t v) :
    ∃ a u charge, Spine g Γ slot xs a u ∧ Edge g Γ a x t charge ∧ v = charge u := by
  generalize h : xs ++ [x] = ys at sp
  cases sp with
  | start => simp at h
  | push prev last =>
    have eq := List.append_inj_right' h rfl
    have left := List.append_inj_left' h rfl
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl,_⟩ := eq
    subst xs
    exact ⟨_,_,_,prev,last,rfl⟩

theorem arrow_inj {p q a b u v} (h : arrow p a b = arrow q u v) :
    p = q ∧ a = u ∧ b = v := by
  simp only [arrow] at h
  split at h <;> split at h <;> simp at h
  · have same := congrArg (inst · (.lit 0)) h.2
    simp only [inst_weaken] at same
    exact ⟨h.1,by subst_vars; rfl,same⟩
  · exact h

theorem normal_arrow (q a b) : normal (arrow q a b) = arrow q (normal a) (normal b) := by
  by_cases h : a = .base .nat
  · subst a
    simp [arrow,normal,weaken,normal_ren]
  · rw [arrow,if_neg h,normal]

theorem Spine.normalized (sp : Spine g Γ slot xs t u) (init : Γ.lookup slot = some (normal a)) :
    normal t = t := by
  induction sp with
  | start head =>
    obtain rfl := Option.some.inj (head.symm.trans init)
    exact normal_idem _
  | push _ edge ih =>
    cases edge with
    | app =>
      rw [normal_arrow] at ih
      exact (arrow_inj ih).2.2
    | _ => exact normal_idem _

private theorem Edge.depth (edge : Edge g Γ a x b charge) :
    (mixedGrades a).length ≤ (mixedGrades b).length + 1 := by
  cases edge with
  | app => simp [CaseFlow.arrow_grades]
  | atNat | atTy =>
    simp only [mixedGrades,List.length_cons,CaseFlow.norm_grades,inst,Index.map,instTy]
    exact Nat.succ_le_succ (CaseFlow.mixed_prefix ..).length_le
  | atMotive =>
    simp only [mixedGrades,List.length_cons,CaseFlow.norm_grades,instMotive]
    exact Nat.succ_le_succ (CaseFlow.motive_prefix ..).length_le

private theorem Spine.depth (sp : Spine g Γ slot xs t u) (init : Γ.lookup slot = some a) :
    (mixedGrades a).length ≤ xs.length + (mixedGrades t).length := by
  induction sp with
  | start head => rw [Option.some.inj (head.symm.trans init)]; simp
  | push _ step ih =>
    have more := step.depth
    simp
    omega

-- The open result is weakened exactly once under the corresponding
-- binder. Specialization cancels this weakening without capturing any
-- variable of the enclosing lambda telescope.
private theorem ret_arr (q a b n r) :
    ret (n+1) (arrow q a b) r = arrow q a (ret n b r) := by
  simp only [arrow]
  split
  · simp only [ret,weaken,ren,ret_ren]
  · rfl

private theorem ret_nat (nf : normal r = r) (le : n ≤ (mixedGrades b).length) (x) :
    normal (inst (ret n b (weaken r)) x) = ret n (normal (inst b x)) r := by
  have cancel := inst_weaken r x
  unfold inst Index.map at *
  rw [ret_mixed _ _ le,cancel,ret_normal,nf]

private theorem ret_ty (nf : normal r = r) (le : n ≤ (mixedGrades b).length) (x) :
    normal (instTy (ret n b (weakenTy r)) x) = ret n (normal (instTy b x)) r := by
  have cancel := instTy_weakenTy r x
  unfold instTy at *
  rw [ret_mixed _ _ le,cancel,ret_normal,nf]

private theorem ret_motive (nf : normal r = r) (le : n ≤ (mixedGrades b).length) (x) :
    normal (instMotive (ret n b (weakenMotive r)) x) = ret n (normal (instMotive b x)) r := by
  have cancel := instMotive_weakenMotive r x
  unfold instMotive at *
  rw [ret_motives _ le,cancel,ret_normal,nf]

variable {p : MotiveBody} {s h : Ty}

private theorem track_nat (h : Track p.underIndex n a b) (x) :
    Track p n (normal (inst a x)) (normal (inst b x)) := by
  have moved := h.subst (Core.cons x Ix.var) Ty.tvar
  have eq : liftFamily (Core.cons x Ix.var) Ty.tvar p.underIndex = p :=
    funext fun k => liftSub_cancel k x (p k)
  rw [eq] at moved
  exact moved

private theorem track_arg {q} (step : Method (n+1) (arrow q a b) h s r)
    (clean : normal b = b) :
    ∃ t, h = arrow q a t ∧ Method n b t s r := by
  cases step with
  | fixed => exact ⟨_,ret_arr ..,.fixed⟩
  | dependent taken final =>
    unfold arrow at *
    split at taken
    · rename_i nat
      subst a
      cases taken with
      | ix body =>
        have lower := track_nat body (.lit 0)
        rw [inst_weaken,clean] at lower
        -- The constructor codomain is weakened, so uniqueness forces
        -- the handler codomain to ignore the same natural binder.
        refine ⟨_,?_,.dependent lower final⟩
        rw [if_pos rfl]
        exact congrArg (Ty.pi q) (body.unique lower.weaken)
    · rename_i other
      cases taken with
      | field body => exact ⟨_,by rw [if_neg other],.dependent body final⟩

private theorem track_ix {q} (step : Method (n+1) (.pi q b) h s r)
    (nf : normal r = r) (le : n ≤ (mixedGrades b).length) (x : Ix) :
    ∃ t, h = .pi q t ∧ Method n (normal (inst b x)) (normal (inst t x)) s r := by
  cases step with
  | fixed => exact ⟨_,rfl,by rw [ret_nat nf le]; exact .fixed⟩
  | dependent taken final =>
    cases taken with
    | ix body => exact ⟨_,rfl,.dependent (track_nat body x) final⟩

private theorem track_ty (step : Method (n+1) (.allTy b) h s r)
    (nf : normal r = r) (le : n ≤ (mixedGrades b).length) (x : Ty) :
    ∃ t, h = .allTy t ∧ Method n (normal (instTy b x)) (normal (instTy t x)) s r := by
  cases step with
  | fixed => exact ⟨_,rfl,by rw [ret_ty nf le]; exact .fixed⟩
  | @dependent p _ _ _ _ _ taken final =>
    cases taken with
    | ty body =>
      have moved := body.subst Ix.var (Core.cons x Ty.tvar)
      have eq : liftFamily Ix.var (Core.cons x Ty.tvar) (weakenTy ∘ p) = p :=
        funext fun k => liftTy_cancel k x (p k)
      rw [eq] at moved
      exact ⟨_,rfl,.dependent moved final⟩

private theorem track_motive {k} (step : Method (n+1) (.allMotive k b) h s r)
    (nf : normal r = r) (le : n ≤ (mixedGrades b).length) (arity : b.arityOk 0 k) (x : Ty) :
    ∃ t, h = .allMotive k t ∧ t.arityOk 0 k ∧
      Method n (normal (instMotive b x)) (normal (instMotive t x)) s r := by
  cases step with
  | fixed =>
    exact ⟨_,rfl,ret_arity arity (arity_weakenMotive _ _) _,by rw [ret_motive nf le]; exact .fixed⟩
  | dependent taken final =>
    cases taken with
    | motive body =>
      have moved := body.substMotive (Core.cons (fun _ => x) motiveId)
      rw [liftMotives_cancel] at moved
      exact ⟨_,rfl,body.arity arity (fun _ => arity_weakenMotive _ _),.dependent moved final⟩

open Index.Scope

theorem arrow_left {q} (fit : Γ.fits (arrow q a b)) : Γ.fits a := by
  unfold arrow at fit
  split at fit
  · subst a; rfl
  · exact (Bool.and_eq_true_iff.mp fit).1

theorem arrow_right {q} (fit : Γ.fits (arrow q a b)) : Γ.fits b := by
  unfold arrow at fit
  split at fit
  · have body : (weaken b).fitsIn Γ.motives Γ.types (Γ.indices+1) := fit
    have hit := inst_fits (x:=.lit 0) body rfl
    rwa [inst_weaken] at hit
  · exact (Bool.and_eq_true_iff.mp fit).2

-- Match the eliminations allowed by an application edge. A method and
-- an induction algebra differ only in how they relate the two tails.
structure Steps (a h : Ty) (next : Ty → Ty → Prop) : Prop where
  app : ∀ {q d b}, a = arrow q d b → normal b = b →
    ∃ t, h = arrow q d t ∧ next b t
  atNat : ∀ {q b}, a = .pi q b → ∀ x,
    ∃ t, h = .pi q t ∧ next (normal (inst b x)) (normal (inst t x))
  atTy : ∀ {b}, a = .allTy b → ∀ x,
    ∃ t, h = .allTy t ∧ next (normal (instTy b x)) (normal (instTy t x))
  atMotive : ∀ {k b}, a = .allMotive k b → b.arityOk 0 k → ∀ x,
    ∃ t, h = .allMotive k t ∧ t.arityOk 0 k ∧
      next (normal (instMotive b x)) (normal (instMotive t x))

theorem Edge.transfer {next : Ty → Ty → Prop} (edge : Edge g Γ a x b charge)
    (norm : normal b = b) (relation : Steps a h next) (valid : Γ.fits h)
    (head : Typed g Γ f h v) :
    ∃ t, next b t ∧ Γ.fits t ∧ Typed g Γ (.app f x) t (charge v) := by
  obtain ⟨e,src,ok,fit,rfl⟩ := head
  cases edge with
  | app operand domain =>
    obtain ⟨_,_,u,exp,read,checked,scope,rfl⟩ := operand
    obtain ⟨_,rfl,meth⟩ := relation.app rfl norm
    exact ⟨_,meth,arrow_right valid,_,.app src (.source exp read),Bool.and_eq_true_iff.mpr ⟨ok,checked⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨domain,fit⟩,scope⟩,rfl⟩
  | atNat exp ix body scope =>
    obtain ⟨t,rfl,meth⟩ := relation.atNat rfl _
    exact ⟨_,meth,normal_fits (inst_fits (b:=t) valid scope),_,.atNat src exp ix,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨valid,fit⟩,scope⟩,rfl⟩
  | atTy exp ty body scope =>
    obtain ⟨t,rfl,meth⟩ := relation.atTy rfl _
    exact ⟨_,meth,normal_fits (instTy_fits (b:=t) valid scope),_,.atTy src exp ty,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨valid,scope⟩,fit⟩,rfl⟩
  | atMotive link exp motive arity body scope =>
    obtain ⟨t,rfl,arity',meth⟩ := relation.atMotive rfl arity _
    exact ⟨_,meth,normal_fits (instMotive_fits arity' valid scope),_,.atMotive src link exp motive,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true rfl,arity'⟩,ok⟩,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨valid,scope⟩,fit⟩,rfl⟩

private theorem Edge.replay (edge : Edge g Γ a x b charge)
    (nf : normal r = r) (norm : normal b = b)
    (le : n+1 ≤ (mixedGrades a).length)
    (relation : Method (n+1) a h s r) (valid : Γ.fits h)
    (head : Typed g Γ f h v) :
    ∃ t, Method n b t s r ∧ Γ.fits t ∧ Typed g Γ (.app f x) t (charge v) := by
  refine edge.transfer (next:=fun a h => Method n a h s r) norm ?_ valid head
  constructor
  · rintro q d b rfl clean
    exact track_arg relation clean
  · rintro q b rfl x
    exact track_ix relation nf (by simpa [mixedGrades] using le) x
  · rintro b rfl x
    exact track_ty relation nf (by simpa [mixedGrades] using le) x
  · rintro k b rfl arity x
    exact track_motive relation nf (by simpa [mixedGrades] using le) arity x

theorem Edge.prepend (edge : Edge g Γ a x b charge) {w : Flow}
    (same : run w = run (.seq u v)) :
    run (charge w) = run (.seq u (charge v)) := by
  cases edge with
  | atTy | atMotive => exact same
  | app | atNat =>
    funext r
    simp [run,same,Option.bind_assoc]

-- Every edge reuses the checked operand and grade. The branch relation
-- identifies the final result only once the constructor is saturated.
theorem Spine.replay (sp : Spine g Γ slot xs t u) (init : Γ.lookup slot = some (normal c))
    (nf : normal r = r) (le : xs.length+n ≤ (mixedGrades (normal c)).length)
    (method : Method (xs.length+n) (normal c) h s r)
    (valid : Γ.fits h) (head : Typed g Γ f h v) :
    ∃ d w, Method n t d s r ∧ Γ.fits d ∧ Typed g Γ (apps f xs) d w ∧ run w = run (.seq v u) := by
  induction sp generalizing n with
  | start hit =>
    obtain rfl := Option.some.inj (hit.symm.trans init)
    exact ⟨h,v,by simpa using method,valid,by simpa [apps] using head,by funext r; simp [run]⟩
  | push prev edge ih =>
    rw [apps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [List.length_append,List.length_singleton,Nat.add_right_comm _ 1 n,
      Nat.add_assoc] at method le
    have depth := prev.depth init
    obtain ⟨_,_,relation,fit,read,flow⟩ := ih le method
    obtain ⟨_,next,closed,out⟩ :=
      edge.replay nf ((prev.push edge).normalized init) (by omega) relation fit read
    exact ⟨_,_,next,closed,out,edge.prepend flow⟩

#print axioms Node.application
#print axioms from_graph
#print axioms Spine.replay

end No.EventText.MixedReduct
