import ChildProjection

/- Recursive calls consume the actual constructor fields. Keep the lexical
   positions in their source indices until all fields have been supplied.
   Each index then reads back at the normalized natural argument expected by
   the specialized constructor, even when a field is open. -/
namespace No.EventText.MixedReduct
open Index IndexEvents IndexPositive
open Explicit (Raw)
open Eliminators (telescope direct serial serial_parallel)

def Quoted (ks : Roles) (x : Raw) (u : Ix) : Prop :=
  ∃ a b, x = indexRaw a ∧ readIx ks a = some b ∧ b.normal = u

inductive Quotes (ks : Roles) : List Raw → List Ix → Prop
  | nil : Quotes ks [] []
  | cons : Quoted ks x u → Quotes ks xs us → Quotes ks (x::xs) (u::us)

theorem Quotes.length {ks xs us} (ok : Quotes ks xs us) : xs.length = us.length := by
  induction ok <;> simp_all

private theorem rank_lt {ks : Roles} {i} (hit : ks[i]? = some .index) :
    (ks.take i).count .index < ks.count .index := by
  have h : readIx ks (.var i) = some (.var ((ks.take i).count .index)) := by
    simp [readIx,guard,hit]
  simpa [Ix.fits] using readIx_fits h

theorem Quoted.fits {ks x u} (ok : Quoted ks x u) : u.fits (ks.count .index) := by
  obtain ⟨a,b,_,read,rfl⟩ := ok
  rw [Scope.ix_scope,← Ix.normal_ren,(Scope.ix_scope ..).mp (readIx_fits read)]

theorem argument_read {h dag g n i x ks u} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some x) (arg : argument g ks i = some u) :
    ∃ a, x = indexRaw a ∧ readIx ks a = some u := by
  simp [argument,guard,Option.bind_eq_some_iff] at arg
  obtain ⟨a,idx,read,_⟩ := arg
  refine ⟨a,?_,read⟩
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand] at exp
    cases code : g.code i with
    | none => simp [code,idx] at exp; exact exp.symm
    | some node =>
      obtain ⟨j,rfl⟩ := index_code graph idx code
      have eq := Option.some.inj (idx.symm.trans (index_var graph code))
      subst a
      simp [code] at exp
      exact exp.symm

private theorem argument_quoted {h dag g n i x ks u} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some x) (arg : argument g ks i = some u) :
    Quoted ks x u.normal := by
  obtain ⟨a,eq,read⟩ := argument_read graph exp arg
  exact ⟨a,u,eq,read,rfl⟩

-- The prefix already consumed is a raw environment, newest field first.
-- A still pending variable is addressed in the mixed telescope but its
-- typed coordinate counts just the naturals. A supplied argument is
-- shifted past exactly those remaining natural binders.
private def raised (n : Nat) := replace (Ix.var ∘ (· + n))

private inductive Slot (ctx ks : Roles) (env : List Raw) : Nat → Ix → Prop
  | pending : ks.reverse[i]? = some .index →
      Slot ctx ks env i (.var ((ks.reverse.take i).count .index))
  | supplied : env[j]? = some x → Quoted ctx x u.normal →
      Slot ctx ks env (j + ks.length) (raised (ks.count .index) u)

private inductive Origin (ctx ks : Roles) (env : List Raw) : Ix → Ix → Prop
  | var : Slot ctx ks env i y → Origin ctx ks env (.var i) y
  | lit : Origin ctx ks env (.lit n) (.lit n)
  | add : Origin ctx ks env x a → Origin ctx ks env y b → Origin ctx ks env (.add x y) (.add a b)
  | mul : Origin ctx ks env x a → Origin ctx ks env y b → Origin ctx ks env (.mul x y) (.mul a b)

private inductive Origins (ctx ks : Roles) (env : List Raw) : List Ix → List Ix → Prop
  | nil : Origins ctx ks env [] []
  | cons : Origin ctx ks env x y → Origins ctx ks env xs ys → Origins ctx ks env (x::xs) (y::ys)

private theorem Origin.start {ctx ks x y} (ok : readIx ks.reverse x = some y) :
    Origin ctx ks [] x y := by
  induction x generalizing y with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    exact .var (.pending hit)
  | lit => cases ok; exact .lit
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨_,l,_,r,rfl⟩ := ok
    constructor <;> first | exact ih l | exact ik r

private theorem Origins.start {ctx ks xs ys} (ok : xs.mapM (readIx ks.reverse) = some ys) :
    Origins ctx ks [] xs ys := by
  induction xs generalizing ys with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,l,_,r,rfl⟩ := ok
    exact .cons (.start l) (ih r)

private theorem id_ix (x : Ix) : replace Ix.var x = x := by
  induction x <;> simp_all [replace]

private theorem Origin.finish {ctx env x y} (ok : Origin ctx [] env x y) :
    Quoted ctx (Eliminators.instantiate env 0 (indexRaw x)) y.normal := by
  induction ok with
  | var slot =>
    cases slot with
    | pending hit => contradiction
    | @supplied j r u hit quoted =>
      have eq : raised 0 u = u := id_ix u
      simpa [indexRaw,Eliminators.instantiate,Eliminators.read,hit,eq] using quoted
  | @lit n => exact ⟨.lit n,.lit n,rfl,rfl,rfl⟩
  | add _ _ ih ik =>
    obtain ⟨a,u,hx,rx,ex⟩ := ih
    obtain ⟨b,v,hy,ry,ey⟩ := ik
    refine ⟨.add a b,.add u v,?_,?_,?_⟩ <;>
      simp [indexRaw,Eliminators.instantiate,readIx,hx,hy,rx,ry,Ix.normal,ex,ey]
  | mul _ _ ih ik =>
    obtain ⟨a,u,hx,rx,ex⟩ := ih
    obtain ⟨b,v,hy,ry,ey⟩ := ik
    refine ⟨.mul a b,.mul u v,?_,?_,?_⟩ <;>
      simp [indexRaw,Eliminators.instantiate,readIx,hx,hy,rx,ry,Ix.normal,ex,ey]

private theorem Origins.finish {ctx env xs ys} (ok : Origins ctx [] env xs ys) :
    Quotes ctx ((xs.map indexRaw).map (serial env)) (ys.map Ix.normal) := by
  induction ok with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.map_cons,serial_parallel]
    exact .cons h.finish ih

private theorem under_outer (n i σ) :
    liftSub n σ (i+n) = raised n (σ i) := by
  induction n with
  | zero => exact (id_ix _).symm
  | succ n ih =>
    rw [← Nat.add_assoc,liftSub,lift,ih,shift,raised,replace_comp]
    rfl

private theorem under_var (n : Nat) : liftSub n Ix.var = Ix.var := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [liftSub,ih]
    funext i
    cases i <;> rfl

private theorem under_ren (n ν) :
    liftMany n ν n = ν 0 + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

-- An ordinary application can eliminate a pi only when its body is
-- weakened. A renaming which moves the discarded variable then fixes
-- the entire child vector. A real occurrence needs a checked argument.
private inductive Binding (ctx : Roles) (x : Raw) :
    Kind → (Nat → Ix) → (Nat → Nat) → Prop
  | other : role ≠ .index → Binding ctx x role Ix.var id
  | nat : (Quoted ctx x u.normal ∨ ν 0 ≠ 0) →
      Binding ctx x .index (Core.cons u Ix.var) ν

private theorem Binding.lower {ctx x role σ ν} (step : Binding ctx x role σ ν)
    (ks : Roles) (u : Ix) :
    replace (liftSub (ks.count .index) σ) (raised ((role::ks).count .index) u) =
      raised (ks.count .index) u := by
  cases step with
  | other ne => simp [ne,under_var,id_ix]
  | nat _ =>
    rw [List.count_cons_self,raised,replace_comp,raised]
    congr 1
    funext i
    simp only [Function.comp_apply,replace]
    rw [show i + (ks.count .index + 1) = (i + 1) + ks.count .index by omega,under_outer]
    rfl

private theorem Slot.push {ctx x role σ ν ks env i y}
    (ok : Slot ctx (role::ks) env i y) (step : Binding ctx x role σ ν)
    (fixed : replace (Ix.var ∘ liftMany (ks.count .index) ν) y = y) :
    Slot ctx ks (x::env) i (replace (liftSub (ks.count .index) σ) y) := by
  cases ok with
  | @supplied j r u hit quoted =>
    rw [step.lower,List.length_cons,show j + (ks.length + 1) = (j+1) + ks.length by omega]
    exact .supplied (j:=j+1) hit quoted
  | @pending i hit =>
    rw [List.reverse_cons] at hit ⊢
    by_cases lt : i < ks.reverse.length
    · rw [List.getElem?_append_left lt] at hit
      have short := rank_lt hit
      rw [List.count_reverse] at short
      rw [List.take_append_of_le_length (Nat.le_of_lt lt),replace,liftSub_lt σ short]
      exact .pending hit
    · rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at hit
      have eq : i = ks.reverse.length := by
        have h := (List.getElem?_eq_some_iff.mp hit).1
        simp only [List.length_singleton] at h
        omega
      subst i
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hit
      subst role
      simp only [List.reverse_cons,List.take_append_of_le_length (Nat.le_refl _),List.take_length,
        List.count_reverse,replace,Function.comp_apply,Ix.var.injEq,under_ren] at fixed
      cases step with
      | other ne => exact absurd rfl ne
      | @nat _ u quoted =>
        have arg : Quoted ctx x u.normal := quoted.resolve_right (by omega)
        have atZero := under_outer (ks.count .index) 0 (Core.cons u Ix.var)
        rw [Nat.zero_add] at atZero
        rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.count_reverse,
          List.length_reverse,replace,atZero]
        simpa only [Nat.zero_add] using
          (Slot.supplied (ks:=ks) (env:=x::env) (j:=0) rfl arg)

-- Arithmetic normalization folds only pairs of literals. It cannot
-- remove a variable, even in a product with zero.
private theorem fixed_normal (ν : Nat → Nat) (x : Ix) :
    replace (Ix.var ∘ ν) x.normal = x.normal ↔ replace (Ix.var ∘ ν) x = x := by
  induction x with
  | var | lit => rfl
  | add x y ih ik | mul x y ih ik =>
    simp only [replace,Ix.add.injEq,Ix.mul.injEq,← ih,← ik]
    rw [Ix.normal]
    cases x.normal <;> cases y.normal <;> simp only [replace,Ix.add.injEq,Ix.mul.injEq,and_self]

private theorem Origin.push {ctx x role σ ν ks env i y}
    (ok : Origin ctx (role::ks) env i y) (step : Binding ctx x role σ ν)
    (fixed : replace (Ix.var ∘ liftMany (ks.count .index) ν) y = y) :
    Origin ctx ks (x::env) i (replace (liftSub (ks.count .index) σ) y) := by
  induction ok with
  | var slot => exact .var (slot.push step fixed)
  | lit => exact .lit
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [replace] at fixed
    constructor <;> first | exact ih fixed.1 | exact ik fixed.2

private theorem Origins.push {ctx x role σ ν ks env is ys}
    (ok : Origins ctx (role::ks) env is ys) (step : Binding ctx x role σ ν)
    (fixed : (ys.map Ix.normal).map (replace (Ix.var ∘ liftMany (ks.count .index) ν)) =
       ys.map Ix.normal) :
    Origins ctx ks (x::env) is (ys.map (replace (liftSub (ks.count .index) σ))) := by
  induction ok with
  | nil => exact .nil
  | cons first _ ih =>
    simp only [List.map_cons,List.cons.injEq] at fixed
    exact .cons (first.push step ((fixed_normal ..).mp fixed.1)) (ih fixed.2)

-- Keep the pre-normalization syntax in Origins to track arithmetic
-- subterms through repeated substitutions. Trace records their normal
-- forms, exactly as each prefix application sees them.
private def Child (ctx ks : Roles) (env : List Raw) (rs : List Ix)
    (k : Nat) (q : Kernel.Grade) (t : Ty) : Prop :=
  ∃ ys, Trace k q ks t (ys.map Ix.normal) ∧ Origins ctx ks env rs ys

private theorem fixed_id (ks : Roles) (ys : List Ix) :
    ys.map (replace (Ix.var ∘ liftMany (ks.count .index) id)) = ys := by
  have eq : replace (Ix.var ∘ id) = id := funext id_ix
  rw [liftMany_id,eq,List.map_id]

private theorem descend {ctx ks env rs k q b ys x role σ ν}
    (tr : Trace k q ks b (ys.map Ix.normal))
    (src : Origins ctx (role::ks) env rs ys)
    (step : Binding ctx x role σ ν)
    (fixed : (ys.map Ix.normal).map (replace (Ix.var ∘ liftMany (ks.count .index) ν)) =
      ys.map Ix.normal) (τ) :
    Child ctx ks (x::env) rs k q (normal (mixed σ τ b)) := by
  refine ⟨_,?_,src.push step fixed⟩
  have same := Ix.replace_normal (σ:=liftSub (ks.count .index) σ) (σ':=liftSub (ks.count .index) σ)
    (fun _ => rfl)
  simpa only [List.map_map,Function.comp_def,same] using tr.subst σ τ

private theorem descend_weakened {ctx ks env rs k q b ys x}
    (tr : Trace k q ks (weaken b) (ys.map Ix.normal))
    (src : Origins ctx (.index::ks) env rs ys) (nf : normal b = b) :
    Child ctx ks (x::env) rs k q b := by
  let ν := Core.cons 1 Nat.succ
  have stable : renAll ν id id (weaken b) = weaken b := by
    rw [weaken,ren,renAll_comp]
    rfl
  have shifted := tr.ren ν
  rw [stable] at shifted
  -- This substitution is arbitrary by inst_weaken. The moved slot has
  -- no occurrence, so it contributes no quotation to the readback.
  have skip : Binding ctx x .index (Core.cons (.lit 0) Ix.var) ν :=
    .nat (.inr (by decide))
  have h := descend tr src skip (shifted.unique tr) Ty.tvar
  change Child _ _ _ _ _ _ (normal (inst (weaken b) (.lit 0))) at h
  rwa [inst_weaken,nf] at h

private theorem Origins.skip {ctx x role ks env rs ys}
    (src : Origins ctx (role::ks) env rs ys) (ne : role ≠ .index) :
    Origins ctx ks (x::env) rs ys := by
  have h := src.push (x:=x) (.other ne) (fixed_id _ _)
  have eq : replace Ix.var = id := funext id_ix
  rwa [under_var,eq,List.map_id] at h

private theorem consume {h dag g} {Γ : Context} {ks env rs k q a x t charge role}
    (graph : readGraph h dag = some g) (edge : Edge g Γ a x t charge)
    (nf : normal a = a) (result : normal t = t)
    (child : Child Γ.roles (role::ks) env rs k q a) :
    Child Γ.roles ks (x::env) rs k q t := by
  obtain ⟨ys,tr,src⟩ := child
  cases tr with
  | @ix _ b _ grade tail =>
    generalize eq : Ty.pi grade b = z at edge
    cases edge with
    | app =>
      simp only [arrow] at eq
      split at eq <;> simp at eq
      rw [eq.2] at tail
      exact descend_weakened tail src result
    | @atNat _ _ _ u _ _ exp arg _ _ =>
      cases eq
      have value := argument_quoted graph exp arg
      exact descend tail src (.nat (u:=u) (Or.inl value)) (fixed_id _ _) Ty.tvar
    | _ => contradiction
  | @ty _ b _ tail =>
    generalize eq : Ty.allTy b = z at edge
    cases edge with
    | app => simp only [arrow] at eq; split at eq <;> contradiction
    | @atTy _ _ _ val _ _ _ _ _ =>
      cases eq
      exact descend tail src (.other (by decide)) (fixed_id _ _) (Core.cons val Ty.tvar)
    | _ => contradiction
  | @motive _ b _ arity tail =>
    generalize eq : Ty.allMotive arity b = z at edge
    cases edge with
    | app => simp only [arrow] at eq; split at eq <;> contradiction
    | @atMotive _ _ _ _ _ _ p _ _ _ _ _ _ _ =>
      cases eq
      refine ⟨ys,?_,src.skip (by decide)⟩
      simpa only [List.map_map,Function.comp_def,Ix.normal_idem,instMotive] using
        tail.motiveSubst (Core.cons (fun _ => p) motiveId)
    | _ => contradiction
  | @field _ b _ grade a tail =>
    rw [normal_arrow] at nf
    have done := (arrow_inj nf).2.2
    generalize eq : arrow grade a b = z at edge
    cases edge with
    | app =>
      rw [← (arrow_inj eq).2.2]
      exact ⟨ys,tail,src.skip (by decide)⟩
    | atNat =>
      simp only [arrow] at eq
      split at eq <;> simp at eq
      rw [← eq.2,inst_weaken,done]
      exact ⟨ys,tail,src.skip (by decide)⟩
    | _ => simp only [arrow] at eq; split at eq <;> contradiction

private theorem walk {h dag g} {Γ : Context} {slot xs t v c} {rev ks : Roles} {rs k q}
    (graph : readGraph h dag = some g) (init : Γ.lookup slot = some (normal c))
    (sp : Spine g Γ slot xs t v) (length : rev.length = xs.length)
    (start : Child Γ.roles (rev.reverse ++ ks) [] rs k q (normal c)) :
    Child Γ.roles ks xs.reverse rs k q t := by
  induction sp generalizing rev ks with
  | start head =>
    have empty : rev = [] := List.length_eq_zero_iff.mp length
    rw [Option.some.inj (head.symm.trans init)]
    simpa [empty] using start
  | @push xs a u x b charge prev edge ih =>
    cases rev with
    | nil => simp at length
    | cons role rev =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at start
      have child := ih (rev:=rev) (ks:=role::ks) (by simpa using length) start
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append]
      exact consume graph edge (prev.normalized init) ((prev.push edge).normalized init) child

theorem child_index {h dag g} {Γ : Context} {slot xs t v f c head i form k q d js}
    (graph : readGraph h dag = some g) (init : Γ.lookup slot = some (normal c))
    (read : readTy [] f = some c) (proj : projectedArm .induction head i [] f = some form)
    (key : head.dataRaw = .atom k) (sp : Spine g Γ slot xs t v)
    (field : (telescope f.dataRaw).1[xs.length]? = some (q,d))
    (directField : direct k d = some js) :
    ∃ ys a b, t = arrow q a b ∧ At k a (natArgs ys) ∧
      Quotes Γ.roles (js.map (serial xs.reverse)) ys := by
  obtain ⟨ks,rs,ys,len,rfl,raw,tr⟩ := trace_child read proj key field directField
  have start : Child Γ.roles (ks.reverse.reverse ++ []) [] rs k q (normal c) := by
    rw [List.reverse_reverse,List.append_nil]
    exact ⟨ys,tr,.start raw⟩
  obtain ⟨zs,done,origins⟩ := walk graph init sp (by simpa using len) start
  cases done with
  | here atChild => exact ⟨_,_,_,rfl,atChild,origins.finish⟩

#print axioms Quoted.fits
#print axioms child_index

end No.EventText.MixedReduct
