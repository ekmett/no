import IndexEvents
import IndexScope

/- Resolve declarations in an empty mixed telescope. A successful lookup
   always refers to a preceding binder of the right sort. Consequently
   changing the outer variables preserves every source declaration. -/
namespace No.IndexEvents
open Index EventText Index.Scope

private def Fixes (ks : Roles) (k : Kind) (σ : Nat → Nat) : Prop :=
  ∀ i, ks[i]? = some k → σ ((ks.take i).count k) = (ks.take i).count k

private theorem Fixes.push {ks k σ} (h : Fixes ks k σ) (j : Kind) :
    Fixes (j::ks) k (if j = k then Core.liftIndex σ else σ) := by
  intro i hit
  cases i with
  | zero =>
    have eq : j = k := Option.some.inj hit
    subst j
    simp [Core.liftIndex]
  | succ i =>
    have eq := h i (by simpa using hit)
    by_cases same : j = k
    · subst j; simp [Core.liftIndex,eq]
    · simp [same,eq]

private structure Fixed (ks : Roles) (ν τ κ : Nat → Nat) : Prop where
  idx : Fixes ks .index ν
  ty : Fixes ks .typeVar τ
  mot : Fixes ks .motive κ

private theorem Fixed.push {ks ν τ κ} (h : Fixed ks ν τ κ) (j : Kind) :
    Fixed (j::ks) (if j = .index then Core.liftIndex ν else ν)
      (if j = .typeVar then Core.liftIndex τ else τ)
      (if j = .motive then Core.liftIndex κ else κ) :=
  ⟨h.idx.push j,h.ty.push j,h.mot.push j⟩

private theorem ix_fixed {ks x y ν} (ok : readIx ks x = some y)
    (h : Fixes ks .index ν) : replace (Ix.var ∘ ν) y = y := by
  induction x generalizing y with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    simp [replace,h i hit]
  | lit i => cases ok; rfl
  | add x y hx hy | mul x y hx hy =>
    simp [readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    simp only [replace,hx left,hy right]

private theorem ixs_fixed {ks xs ys ν} (ok : List.mapM (readIx ks) xs = some ys)
    (h : Fixes ks .index ν) : ys.map (replace (Ix.var ∘ ν)) = ys := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    simp only [List.map_cons,ix_fixed left h,ih right]

-- Family arguments are read in reverse order. The pending suffix must
-- already be invariant under the same three renamings as the head.
private theorem resolve_fixed {ks f xs a ν τ κ} (ok : resolve ks f xs = some a)
    (scope : Fixed ks ν τ κ) (args : xs.renAll ν τ κ = xs) : renAll ν τ κ a = a := by
  induction f generalizing ks xs a ν τ κ with
  | head p => cases ok; exact congrArg (Ty.family p) args
  | natArg f x ih =>
    obtain ⟨y,ry,res⟩ := Option.bind_eq_some_iff.mp ok
    exact ih res scope (by simp only [Args.renAll,ix_fixed ry scope.idx,args])
  | tyArg f t ih ht =>
    obtain ⟨b,rb,res⟩ := Option.bind_eq_some_iff.mp ok
    exact ih res scope (by simp only [Args.renAll,ht rb scope rfl,args])
  | atom i =>
    cases xs <;> simp [resolve] at ok
    subst a
    cases i <;> rfl
  | bound i =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    exact congrArg Ty.tvar (scope.ty i hit)
  | motive i x =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,_,rx,rfl⟩ := ok
    simp only [renAll,scope.mot i hit,ixs_fixed rx scope.idx]
  | all _ f ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rb,rfl⟩ := ok
    exact congrArg Ty.allTy (ih rb (scope.push .typeVar) rfl)
  | allMotive _ k f ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rb,rfl⟩ := ok
    exact congrArg (Ty.allMotive k) (ih rb (scope.push .motive) rfl)
  | implicitNat f ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rb,rfl⟩ := ok
    exact congrArg (Ty.pi .zero) (ih rb (scope.push .index) rfl)
  | arr name q f g ih hg =>
    cases xs with
    | nil =>
      by_cases isNat : f = .atom 0
      · simp [resolve,isNat,Option.bind_eq_some_iff] at ok
        obtain ⟨_,rb,rfl⟩ := ok
        exact congrArg (Ty.pi q) (hg rb (scope.push .index) rfl)
      · simp [resolve,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,left,_,right,rfl⟩ := ok
        rw [renAll,ih left scope rfl]
        exact congrArg (Ty.arr _ _) (hg right (scope.push .proof) rfl)
    | _ => simp [resolve] at ok
  | both f g ih hg =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    simp only [renAll,ih left scope rfl,hg right scope rfl]
  | neg f ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rb,rfl⟩ := ok
    exact congrArg Ty.neg (ih rb scope rfl)

theorem read_fixed {f a} (ok : readTy [] f = some a) (ν τ κ : Nat → Nat) :
    renAll ν τ κ a = a := by
  simp [readTy,guard,Option.bind_eq_some_iff] at ok
  exact resolve_fixed ok.2.1 (by constructor <;> simp [Fixes]) rfl

private theorem declarations_fixed {objs : List (String × Form)} {ts}
    (ok : objs.mapM (fun obj => readTy [] obj.2) = some ts) (ν τ κ : Nat → Nat) :
    ts.map (renAll ν τ κ) = ts := by
  induction objs generalizing ts with
  | nil => simp at ok; subst ts; rfl
  | cons o os ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    simp only [List.map_cons,read_fixed left,ih right]

theorem raw_fixed {h dag s} (ok : statement h dag = some s) (ν τ κ : Nat → Nat) :
    s.declarations.map (renAll ν τ κ) = s.declarations := by
  simp [statement,model,profile,Option.bind_eq_some_iff,-List.mapM_append] at ok
  obtain ⟨_,_,_,_,⟨objects,_⟩,rfl⟩ := ok
  exact declarations_fixed objects ν τ κ

theorem globals_fixed {h dag s} (ok : statement h dag = some s) (ν τ κ : Nat → Nat) :
    s.globals.map (renAll ν τ κ) = s.globals := by
  have eq := congrArg (List.map normal) (raw_fixed ok ν τ κ)
  simpa only [Statement.globals,List.map_map,Function.comp_def,normal_renAll] using eq

-- A binary type operation commuting with renaming introduces no free variables.
theorem transform_fits {a b : Ty} {m u n} (ok : a.fitsIn m u n) (arg : b.fitsIn m u n)
    (f : Ty → Ty → Ty) (comm : ∀ ν τ κ,
      renAll ν τ κ (f a b) = f (renAll ν τ κ a) (renAll ν τ κ b)) : (f a b).fitsIn m u n := by
  apply (ty_scope ..).mpr
  rw [comm,(ty_scope ..).mp ok,(ty_scope ..).mp arg]

private theorem fixes_raise (ks : Roles) (k : Kind) : Fixes ks k (raise (ks.count k)) := by
  intro i hit
  apply (raise_eq _ _).mpr
  induction ks generalizing i with
  | nil => simp at hit
  | cons a ks ih =>
    cases i with
    | zero => simp at hit; simp [hit]
    | succ i => simpa [List.count_cons] using ih i (by simpa using hit)

private def within (ks : Roles) := Ty.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

private theorem read_scoped {ks f a} (ok : readTy ks f = some a) : within ks a := by
  simp [readTy,guard,Option.bind_eq_some_iff] at ok
  exact (ty_scope ..).mpr (resolve_fixed ok.2.1
    ⟨fixes_raise _ _,fixes_raise _ _,fixes_raise _ _⟩ rfl)

-- The subject binder occupies a graph position but introduces no
-- variable into any of the three namespaces of the motive body.
private theorem motive_scoped {g ks i j k p} (ok : motiveArg g ks i j k = some p) :
    p.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index + k) := by
  obtain ⟨_,_,body⟩ := motiveArg_iff.mp ok
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp body
  have hp := read_scoped read
  cases h : g.dependent i <;>
    simpa [h,within,List.count_append,List.count_replicate,Nat.add_comm] using hp

theorem readIx_fits {ks a b} (ok : readIx ks a = some b) : b.fits (ks.count .index) :=
  (ix_scope ..).mpr (ix_fixed ok (fixes_raise _ _))

private theorem arg_scoped {g ks k x} (ok : argument g ks k = some x) : x.fits (ks.count .index) := by
  simp [argument,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,h,_⟩ := ok
  exact readIx_fits h

theorem weaken_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (weaken a).fitsIn m u (n+1) := by
  apply (ty_scope ..).mpr
  have e := congrArg weaken ((ty_scope ..).mp h)
  simp only [raise,weaken,ren,renAll_comp] at e ⊢
  exact e

theorem weakenTy_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (weakenTy a).fitsIn m (u+1) n := by
  apply (ty_scope ..).mpr
  have e := congrArg weakenTy ((ty_scope ..).mp h)
  simp only [raise,weakenTy,ren,renAll_comp] at e ⊢
  exact e

theorem weakenMotive_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (weakenMotive a).fitsIn (m+1) u n := by
  apply (ty_scope ..).mpr
  have e := congrArg weakenMotive ((ty_scope ..).mp h)
  simp only [raise,weakenMotive,renAll_comp] at e ⊢
  exact e

theorem arrow_fits {a b : Ty} {m u n} (q) (ha : a.fitsIn m u n) (hb : b.fitsIn m u n) :
    (arrow q a b).fitsIn m u n := by
  rw [arrow]
  split
  · exact weaken_fits hb
  · exact Bool.and_eq_true_iff.mpr ⟨ha,hb⟩

mutual
  private theorem rebind_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (rebind a).fitsIn m u n := by
    cases a with
    | family k xs => exact argsRebind_fits h
    | pi _ b | allTy b | allMotive _ b | neg b => exact rebind_fits (a:=b) h
    | arr q a b =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact arrow_fits q (rebind_fits (a:=a) l) (rebind_fits (a:=b) r)
    | both a b =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨rebind_fits (a:=a) l,rebind_fits (a:=b) r⟩
    | _ => exact h
  termination_by structural a
  private theorem argsRebind_fits {xs : Args} {m u n} (h : xs.fitsIn m u n) :
      (argsRebind xs).fitsIn m u n := by
    cases xs with
    | nil => rfl
    | nat x xs =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨l,argsRebind_fits (xs:=xs) r⟩
    | ty a xs =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨rebind_fits (a:=a) l,argsRebind_fits (xs:=xs) r⟩
  termination_by structural xs
end

private theorem natFits {b t : Ty} {x m u n} (ok : specializeNat b x = some t)
    (body : b.fitsIn m u (n+1)) (arg : x.fits n) : t.fitsIn m u n := by
  simp [specializeNat,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rfl⟩ := ok
  exact inst_fits body arg

theorem instTy_fits {b a : Ty} {m u n}
    (body : b.fitsIn m (u+1) n) (arg : a.fitsIn m u n) : (instTy b a).fitsIn m u n := by
  have eq := mixed_square (σ:=Ix.var) (σ':=Ix.var) (ν:=raise n) (ν':=raise n)
    (μ:=raise (u+1)) (μ':=raise u) (κ:=raise m)
    (τ:=Core.cons a Ty.tvar) (τ':=Core.cons a Ty.tvar) (fun _ => rfl)
    (by intro i; cases i with
        | zero => exact ((ty_scope ..).mp arg).symm
        | succ i => rfl) b
  rw [(ty_scope ..).mp body] at eq
  exact (ty_scope ..).mpr eq.symm

private theorem typeFits {b t : Ty} {a m u n} (ok : specializeTy b a = some t)
    (body : b.fitsIn m (u+1) n) (arg : a.fitsIn m u n) : t.fitsIn m u n := by
  simp [specializeTy,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rfl⟩ := ok
  exact rebind_fits (instTy_fits body arg)

-- A checked binder only observes its replacement at the declared arity.
-- The other slots are unconstrained and must therefore agree everywhere.
private def Agree (π π' : MotiveSub) (i k : Nat) :=
  ∀ j l, (j = i → l = k) → π j l = π' j l

mutual
  private theorem motives_congr_at {a : Ty} {π π' i k}
      (ok : a.arityOk i k) (same : Agree π π' i k) : motives π a = motives π' a := by
    cases a with
    | motive j xs =>
      exact congrArg (fun t => instMany t xs) (same j _ (of_decide_eq_true ok))
    | family p xs => exact congrArg (Ty.family p) (args_congr_at ok same)
    | pi q b =>
      apply congrArg (Ty.pi q)
      exact motives_congr_at (a:=b) ok (fun j l hit => congrArg (liftFree l) (same j l hit))
    | allTy b =>
      apply congrArg Ty.allTy
      exact motives_congr_at (a:=b) ok (fun j l hit => congrArg weakenTy (same j l hit))
    | allMotive arity b =>
      apply congrArg (Ty.allMotive arity)
      apply motives_congr_at (a:=b) (i:=i+1) (k:=k) ok
      rintro (_|j) l hit
      · rfl
      · exact congrArg weakenMotive (same j l fun e => hit (congrArg Nat.succ e))
    | arr _ a b | both a b =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      simp only [motives,motives_congr_at (a:=a) left same,motives_congr_at (a:=b) right same]
    | neg a => exact congrArg Ty.neg (motives_congr_at (a:=a) ok same)
    | _ => rfl
  termination_by structural a
  private theorem args_congr_at {xs : Args} {π π' i k}
      (ok : xs.arityOk i k) (same : Agree π π' i k) : xs.motives π = xs.motives π' := by
    cases xs with
    | nil => rfl
    | nat _ xs => exact congrArg (Args.nat _) (args_congr_at (xs:=xs) ok same)
    | ty a xs =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Args.motives,motives_congr_at (a:=a) left same,args_congr_at (xs:=xs) right same]
  termination_by structural xs
end

theorem instMotive_fits {b p : Ty} {m u n k} (ok : b.arityOk 0 k)
    (body : b.fitsIn (m+1) u n) (arg : p.fitsIn m u (n+k)) :
    (instMotive b p).fitsIn m u n := by
  let π := Core.cons (fun _ : Nat => p) motiveId
  let π' := Core.cons (fun l => renAll (liftMany l (raise n)) (raise u) (raise m) p) motiveId
  have eq := motives_square (π:=π) (π':=π') (ν:=raise n) (μ:=raise u)
    (κ:=raise (m+1)) (κ':=raise m) (by
      intro i l
      cases i with
      | zero => rfl
      | succ i => simp only [raise,Core.liftIndex,Core.cons,motiveId,renAll,boundIndices_rename,π,π']) b
  rw [(ty_scope ..).mp body] at eq
  apply (ty_scope ..).mpr
  exact eq.symm.trans (motives_congr_at ok (by
    rintro (_|j) l hit
    · rw [hit rfl]
      simpa only [raise_add] using (ty_scope ..).mp arg
    · rfl))

private theorem motiveFits {b t : Ty} {p m u n k} (ok : specializeMotive k b p = some t)
    (body : b.fitsIn (m+1) u n) (arg : p.fitsIn m u (n+k)) : t.fitsIn m u n := by
  simp [specializeMotive,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨arity,_⟩,_,rfl⟩ := ok
  exact rebind_fits (instMotive_fits arity body arg)

private theorem strengthened {b t : Ty} {m u n} (ok : strengthen? b = some t)
    (body : b.fitsIn m u (n+1)) : t.fitsIn m u n := by
  rw [(strengthen_iff ..).mp ok] at body
  have h := (ty_scope ..).mp body
  have comm : renAll (raise (n+1)) (raise u) (raise m) (weaken t) =
      weaken (renAll (raise n) (raise u) (raise m) t) := by
    simp only [raise,weaken,ren,renAll_comp]
    rfl
  rw [comm] at h
  exact (ty_scope ..).mpr (by simpa only [inst_weaken] using congrArg (fun a => inst a (.lit 0)) h)

private def ScopedTerm (ks : Roles) := Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

private theorem value_fits {g ks k t} (ok : value g ks k = some t) :
    within ks t.ty ∧ ScopedTerm ks t.term := by
  unfold value at ok
  split at ok <;> try contradiction
  all_goals
    rename_i hit
    cases ok
    exact ⟨rfl,arg_scoped hit⟩

-- Widths constrain how a motive can be applied. Each motive still
-- occupies one slot in the mixed stack, whatever its arity.
private theorem annotate_fits {g fuel ks widths Γ i want out}
    (ok : annotate g fuel ks widths Γ i want = some out)
    (ctx : Γ.all (within ks)) (goal : want.all (within ks)) :
    within ks out.ty ∧ ScopedTerm ks out.term := by
  induction fuel generalizing ks widths Γ i want out with
  | zero => contradiction
  | succ fuel ih =>
    rw [annotate] at ok
    split at ok
    case h_1 i _ =>
      split at ok
      · obtain ⟨_,hit,ret⟩ := Option.bind_eq_some_iff.mp ok; cases ret
        exact ⟨List.all_eq_true.mp ctx _ (List.mem_of_getElem? hit),rfl⟩
      · exact value_fits ok
    case h_2 => exact value_fits ok
    case h_3 =>
      obtain ⟨_,hit,ret⟩ := Option.bind_eq_some_iff.mp ok; cases ret
      exact ⟨List.all_eq_true.mp ctx _ (List.mem_of_getElem? hit),rfl⟩
    case h_4 =>
      split at ok <;> try contradiction
      all_goals
        obtain ⟨t,child,ret⟩ := Option.bind_eq_some_iff.mp ok
        cases ret
        refine ⟨goal,?_⟩
      · have shift : (Γ.map weakenMotive).all (within (.motive::ks)) := by
          simp [List.all_map,List.all_eq_true,within]
          intro a h
          exact weakenMotive_fits (List.all_eq_true.mp ctx a h)
        simpa [ScopedTerm,List.count_cons,Proof.fitsIn] using
          (ih child shift (by simpa [within,Ty.fitsIn,List.count_cons] using goal)).2
      · have shift : (Γ.map weakenTy).all (within (.typeVar::ks)) := by
          simp [List.all_map,List.all_eq_true,within]
          intro a h
          exact weakenTy_fits (List.all_eq_true.mp ctx a h)
        simpa [ScopedTerm,List.count_cons,Proof.fitsIn] using
          (ih child shift (by simpa [within,Ty.fitsIn,List.count_cons] using goal)).2
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp goal
        have under := ih child (by simpa [within,List.count_cons,l] using ctx)
          (by simpa [within,List.count_cons] using r)
        simpa [ScopedTerm,List.count_cons,Proof.fitsIn] using under.2
      · have shift : (Γ.map weaken).all (within (.index::ks)) := by
          simp [List.all_map,List.all_eq_true,within]
          intro a h
          exact weaken_fits (List.all_eq_true.mp ctx a h)
        simpa [ScopedTerm,List.count_cons,Proof.fitsIn] using
          (ih child shift (by simpa [within,Ty.fitsIn,List.count_cons] using goal)).2
    case h_5 =>
      obtain ⟨f,fn,next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨body,ft⟩ := ih fn ctx rfl
      split at next <;> try contradiction
      · rename_i q a b h
        rw [h] at body
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp body
        obtain ⟨x,arg,ret⟩ := Option.bind_eq_some_iff.mp next
        cases ret
        have xt := (ih arg ctx ha).2
        exact ⟨hb,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨normal_fits ha,ft⟩,xt⟩⟩
      · rename_i arity b h
        rw [h] at body
        split at next <;> try contradiction
        rename_i p read
        obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨_,spec,ret⟩ := Option.bind_eq_some_iff.mp next
        cases ret
        have fits := motive_scoped read
        simp [within,Ty.fitsIn] at body
        exact ⟨motiveFits spec body fits,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨normal_fits body,fits⟩,ft⟩⟩
      · rename_i b h
        rw [h] at body
        split at next <;> try contradiction
        rename_i a read
        obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨_,spec,ret⟩ := Option.bind_eq_some_iff.mp next
        cases ret
        obtain ⟨_,_,arg⟩ := Option.bind_eq_some_iff.mp read
        have fits := read_scoped arg
        simp [within,Ty.fitsIn] at body
        exact ⟨typeFits spec body fits,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨normal_fits body,fits⟩,ft⟩⟩
      · rename_i q b h
        rw [h] at body
        simp [within,Ty.fitsIn] at body
        split at next
        · rename_i x read
          have fits := arg_scoped read
          have instantiated : ∃ c, specializeNat b x = some c ∧ out.ty = c ∧
              out.term = .atNat q (normal b) f.term x := by
            cases x <;> simp [guard,Option.bind_eq_some_iff] at next <;> grind
          obtain ⟨c,spec,ty,tm⟩ := instantiated
          rw [ty,tm]
          exact ⟨natFits spec body fits,Bool.and_eq_true_iff.mpr
            ⟨Bool.and_eq_true_iff.mpr ⟨normal_fits body,ft⟩,fits⟩⟩
        · simp [Option.bind_eq_some_iff] at next
          obtain ⟨_,_,spec,_,arg,rfl⟩ := next
          exact ⟨strengthened spec body,Bool.and_eq_true_iff.mpr
            ⟨Bool.and_eq_true_iff.mpr ⟨rfl,ft⟩,(ih arg ctx rfl).2⟩⟩
    case h_6 =>
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨x,left,y,right,_,rfl⟩ := ok
      have goals : (pairGoals want).1.all (within ks) ∧ (pairGoals want).2.all (within ks) := by
        cases want with
        | none => exact ⟨rfl,rfl⟩
        | some a =>
          cases a <;> try exact ⟨rfl,rfl⟩
          exact Bool.and_eq_true_iff.mp goal
      obtain ⟨xt,xp⟩ := ih left ctx goals.1
      obtain ⟨yt,yp⟩ := ih right ctx goals.2
      exact ⟨Bool.and_eq_true_iff.mpr ⟨xt,yt⟩,Bool.and_eq_true_iff.mpr ⟨xp,yp⟩⟩
    case h_7 first =>
      obtain ⟨p,child,next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ty,tm⟩ := ih child ctx rfl
      split at next <;> try contradiction
      rename_i a b h
      rw [h] at ty
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ty
      split at next <;> cases next
      · exact ⟨l,Bool.and_eq_true_iff.mpr ⟨normal_fits r,tm⟩⟩
      · exact ⟨r,Bool.and_eq_true_iff.mpr ⟨normal_fits l,tm⟩⟩
    case h_8 =>
      split at ok <;> try contradiction
      rename_i a b _
      obtain ⟨x,child,ret⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp goal
      have tm := (ih child ctx (by split <;> first | exact l | exact r)).2
      split at ret <;> cases ret <;> exact ⟨goal,tm⟩
    case h_9 =>
      obtain ⟨target,h,rest⟩ := Option.bind_eq_some_iff.mp ok
      cases h
      obtain ⟨p,subject,next⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨ty,tm⟩ := ih subject ctx rfl
      split at next <;> try contradiction
      rename_i a b h
      rw [h] at ty
      simp [within,Ty.fitsIn] at ty
      simp [Option.bind_eq_some_iff] at next
      obtain ⟨_,l,_,r,rfl⟩ := next
      have lp := (ih l ctx (arrow_fits .one ty.1 goal)).2
      have rp := (ih r ctx (arrow_fits .one ty.2 goal)).2
      refine ⟨goal,?_⟩
      simp only [ScopedTerm,Proof.fitsIn,Bool.and_eq_true]
      exact ⟨⟨⟨⟨normal_fits ty.1,normal_fits ty.2⟩,tm⟩,lp⟩,rp⟩

-- The graph's header supplies the initial context and expected type.
-- Retain the general checks in program for callers with other origins.
theorem program_of_annotation {h dag s t} (hs : statement h dag = some s)
    (ready : annotation s = some t) :
    ∃ p, program s = some p ∧ p.term = t.term := by
  have ctx : s.declarations.all (within []) := by
    have eq := raw_fixed hs (raise 0) (raise 0) (raise 0)
    simp only [within,List.count_nil,List.all_eq_true,ty_scope]
    intro a ha
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp ha
    have atIndex := congrArg (fun xs => xs[i]?) eq
    simpa [h] using atIndex
  have goal : within [] s.target := by
    simp [statement,model,profile,Option.bind_eq_some_iff] at hs
    obtain ⟨_,_,_,_,⟨_,target⟩,rfl⟩ := hs
    exact read_scoped target
  have term := (annotate_fits (fuel:=256) ready ctx goal).2
  have globals : s.globals.all (Ty.fits 0) := by
    rw [Statement.globals,List.all_map,List.all_eq_true]
    intro a ha
    exact normal_fits (List.all_eq_true.mp ctx _ ha)
  have hfit : s.globals.all (Ty.fits 0) && s.goal.fits 0 && t.term.fits 0 :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨globals,normal_fits goal⟩,term⟩
  refine ⟨⟨t.term,t.source,hfit⟩,?_,rfl⟩
  simp only [program,ready,Option.bind_eq_bind,Option.bind_some,dif_pos hfit]
  rfl

theorem annotation_iff {h dag s} (hs : statement h dag = some s) :
    (annotation s).isSome ↔ (program s).isSome := by
  constructor
  · intro ok
    obtain ⟨_,ht⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨_,hp,_⟩ := program_of_annotation hs ht
    exact Option.isSome_iff_exists.mpr ⟨_,hp⟩
  · intro ok
    cases eq : annotation s
    · simp [program,eq] at ok
    · rfl

#print axioms read_fixed
#print axioms raw_fixed
#print axioms globals_fixed
#print axioms instTy_fits
#print axioms instMotive_fits
#print axioms program_of_annotation
#print axioms annotation_iff
end No.IndexEvents
