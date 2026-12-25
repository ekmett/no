import IndexEvents

/- Resolve declarations in an empty mixed telescope. A successful lookup
   always refers to a preceding binder of the right sort. Consequently
   changing the outer variables preserves every source declaration. -/
namespace No.IndexEvents
open Index EventText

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
    simp only [renAll,scope.mot i hit,ix_fixed rx scope.idx]
  | all _ f ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rb,rfl⟩ := ok
    exact congrArg Ty.allTy (ih rb (scope.push .typeVar) rfl)
  | allMotive _ f ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rb,rfl⟩ := ok
    exact congrArg Ty.allMotive (ih rb (scope.push .motive) rfl)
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
  simp [statement,model,profile,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,⟨objects,_⟩,rfl⟩ := ok
  exact declarations_fixed objects ν τ κ

theorem globals_fixed {h dag s} (ok : statement h dag = some s) (ν τ κ : Nat → Nat) :
    s.globals.map (renAll ν τ κ) = s.globals := by
  have eq := congrArg (List.map normal) (raw_fixed ok ν τ κ)
  simpa only [Statement.globals,List.map_map,Function.comp_def,normal_renAll] using eq

#print axioms read_fixed
#print axioms raw_fixed
#print axioms globals_fixed
end No.IndexEvents
