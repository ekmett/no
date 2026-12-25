import EventTyping
import IndexedUsage

/- Compare a family and its entire ordered argument spine. A type
   argument cannot stand in for a natural, and the constructors of an
   open index expression must agree before comparing their children.
   A literal itself can occupy an entire bounded word. -/
namespace No.IndexTyping
open Index EventTyping
open Kernel (Grade)

private def number : Grade → Nat
  | .zero => 0
  | .one => 1
  | .many => 2

private theorem grade_eq {a b} (h : number a = number b) : a = b := by
  cases a <;> cases b <;> simp_all [number]

private def ixTag : Ix → Nat
  | .var _ => 0
  | .lit _ => 1
  | .add .. => 2
  | .mul .. => 3

private def ix (a b : Ix) (s : Tags) : Tags :=
  let out := s.insert (ixTag a,ixTag b)
  match a,b with
  | .var i,.var j | .lit i,.lit j => out.insert (i,j)
  | .add x u,.add y v | .mul x u,.mul y v => ix u v (ix x y out)
  | _,_ => out

private theorem ix_equal {a b s} : Agree (ix a b s) ↔ a = b ∧ Agree s := by
  induction a generalizing b s <;> cases b <;>
    simp_all [ix,ixTag,EventTyping.insert,and_assoc,and_left_comm]

-- Compare every position in order. A shortened spine must fail even
-- when every position present in both inputs agrees.
private def indices : List Ix → List Ix → Tags → Tags
  | [],[],s => s
  | x::xs,y::ys,s => indices xs ys (ix x y s)
  | _,_,s => s.insert (0,1)

theorem indices_equal {xs ys s} :
    Agree (indices xs ys s) ↔ xs = ys ∧ Agree s := by
  induction xs generalizing ys s with
  | nil => cases ys <;> simp [indices,EventTyping.insert]
  | cons x xs ih =>
    cases ys <;> simp [indices,ih,ix_equal,EventTyping.insert,and_assoc,and_left_comm]

private def tag (other : Nat) : Ty → Nat
  | .base _ => 2
  | .family .. => 3
  | .pi .. => 4
  | .arr .. => 5
  | .both .. => 6
  | .tvar _ => 7
  | .allTy _ => 8
  | .neg _ => 9
  | .motive .. => 10
  | .allMotive .. => 11
  | _ => other

private def base (other : Nat) : Core.Ty → Nat
  | .nat => 2
  | .atom i => 3+i
  | _ => other

private theorem base_equal {a b} (ok : base 0 a = base 1 b) : a = b := by
  cases a <;> cases b <;> simp [base] at ok ⊢ <;> omega

mutual
  def compareTypes (a b : Ty) (s : Tags) : Tags :=
    let out := s.insert (tag 0 a,tag 1 b)
    match a,b with
    | .base x,.base y => out.insert (base 0 x,base 1 y)
    | .tvar i,.tvar j => out.insert (i,j)
    | .motive i xs,.motive j ys => indices xs ys (out.insert (i,j))
    | .family p xs,.family q ys => compareArgs xs ys (out.insert (p,q))
    | .pi p x,.pi q y => compareTypes x y (out.insert (number p,number q))
    | .arr p x u,.arr q y v =>
      compareTypes u v (compareTypes x y (out.insert (number p,number q)))
    | .allMotive k x,.allMotive l y => compareTypes x y (out.insert (k,l))
    | .allTy x,.allTy y | .neg x,.neg y => compareTypes x y out
    | .both x u,.both y v => compareTypes u v (compareTypes x y out)
    | _,_ => out
  def compareArgs (xs ys : Args) (s : Tags) : Tags :=
    match xs,ys with
    | .nil,.nil => s
    | .nat i as, .nat j bs => compareArgs as bs (ix i j (s.insert (0,0)))
    | .ty a as, .ty b bs => compareArgs as bs (compareTypes a b (s.insert (1,1)))
    | _,_ => s.insert (0,1)
end

mutual
  theorem equal {a b s} (ok : Agree (compareTypes a b s)) : a = b ∧ Agree s := by
    cases a <;> cases b <;> simp only [compareTypes,tag,EventTyping.insert] at ok
    case base.base =>
      obtain rfl := base_equal ok.1
      exact ⟨rfl,ok.2.2⟩
    case tvar.tvar =>
      obtain rfl := ok.1
      exact ⟨rfl,ok.2.2⟩
    case motive.motive =>
      obtain ⟨rfl,t⟩ := indices_equal.mp ok
      obtain ⟨rfl,v⟩ := EventTyping.insert.mp t
      exact ⟨rfl,(EventTyping.insert.mp v).2⟩
    case family.family =>
      obtain ⟨rfl,t⟩ := args_equal ok
      obtain ⟨rfl,v⟩ := EventTyping.insert.mp t
      exact ⟨rfl,(EventTyping.insert.mp v).2⟩
    case pi.pi =>
      obtain ⟨rfl,t⟩ := equal ok
      obtain ⟨h,v⟩ := EventTyping.insert.mp t
      obtain rfl := grade_eq h
      exact ⟨rfl,(EventTyping.insert.mp v).2⟩
    case arr.arr =>
      obtain ⟨rfl,more⟩ := equal ok
      obtain ⟨rfl,t⟩ := equal more
      obtain ⟨h,w⟩ := EventTyping.insert.mp t
      obtain rfl := grade_eq h
      exact ⟨rfl,(EventTyping.insert.mp w).2⟩
    case both.both =>
      obtain ⟨rfl,more⟩ := equal ok
      obtain ⟨rfl,t⟩ := equal more
      exact ⟨rfl,(EventTyping.insert.mp t).2⟩
    case allMotive.allMotive =>
      obtain ⟨rfl,t⟩ := equal ok
      obtain ⟨rfl,v⟩ := EventTyping.insert.mp t
      exact ⟨rfl,(EventTyping.insert.mp v).2⟩
    case allTy.allTy =>
      obtain ⟨rfl,t⟩ := equal ok
      exact ⟨rfl,(EventTyping.insert.mp t).2⟩
    case neg.neg =>
      obtain ⟨rfl,t⟩ := equal ok
      exact ⟨rfl,(EventTyping.insert.mp t).2⟩
    all_goals simp at ok
  termination_by structural a

  theorem args_equal {xs ys s} (ok : Agree (compareArgs xs ys s)) :
      xs = ys ∧ Agree s := by
    cases xs <;> cases ys <;> simp only [compareArgs,EventTyping.insert] at ok
    case nil.nil => exact ⟨rfl,ok⟩
    case nat.nat =>
      obtain ⟨rfl,u⟩ := args_equal ok
      obtain ⟨rfl,t⟩ := ix_equal.mp u
      exact ⟨rfl,(EventTyping.insert.mp t).2⟩
    case ty.ty =>
      obtain ⟨rfl,u⟩ := args_equal ok
      obtain ⟨rfl,t⟩ := equal u
      exact ⟨rfl,(EventTyping.insert.mp t).2⟩
    all_goals simp at ok
  termination_by structural xs
end

def demand (Γ : List Ty) (goal : Ty) : Proof → Tags → Tags
  | .localVar i,s =>
    match Γ[i]? with
    | some a => compareTypes a goal s
    | none => s.insert (0,1)
  | .natural _,s => compareTypes (.base .nat) goal s
  | .lam q t,s =>
    match goal with
    | .arr p a b => demand (a::Γ) b t (s.insert (number q,number p))
    | _ => s.insert (0,1)
  -- If a is nat, the entire function must have the nondependent
  -- natural product type, including the shift of all outer indices.
  | .app q a f x,s => demand Γ a x (demand Γ (arrow q a goal) f s)
  | .intro q t,s =>
    match goal with
    | .pi p b => demand (Γ.map weaken) b t (s.insert (number q,number p))
    | _ => s.insert (0,1)
  | .introTy t,s =>
    match goal with
    | .allTy b => demand (Γ.map weakenTy) b t s
    | _ => s.insert (0,1)
  | .introMotive t,s =>
    match goal with
    | .allMotive _ b => demand (Γ.map weakenMotive) b t s
    | _ => s.insert (0,1)
  | .atMotive k b p f,s =>
    if b.arityOk 0 k then
      demand Γ (.allMotive k b) f (compareTypes (normal (instMotive b p)) goal s)
    else s.insert (0,1)
  | .atTy b a f,s =>
    demand Γ (.allTy b) f (compareTypes (normal (instTy b a)) goal s)
  | .atNat q b f x,s =>
    demand Γ (.pi q b) f (compareTypes (normal (inst b x)) goal s)
  | .pair x y,s =>
    match goal with
    | .both a b => demand Γ b y (demand Γ a x s)
    | _ => s.insert (0,1)
  | .fst b p,s => demand Γ (.both goal b) p s
  | .snd a p,s => demand Γ (.both a goal) p s
  | .inl x,s =>
    match goal with
    | .neg (.both (.neg a) (.neg _)) => demand Γ a x s
    | _ => s.insert (0,1)
  | .inr y,s =>
    match goal with
    | .neg (.both (.neg _) (.neg b)) => demand Γ b y s
    | _ => s.insert (0,1)
  | .cases a b t l r,s =>
    demand Γ (arrow .one b goal) r (demand Γ (arrow .one a goal) l (demand Γ (either a b) t s))
  | _,s => s.insert (0,1)

theorem typed {Γ goal e s} (ok : Agree (demand Γ goal e s)) :
    check Γ goal e = true ∧ Agree s := by
  induction e generalizing Γ goal s with
  | localVar i =>
    cases h : Γ[i]? with
    | none => simp [demand,h,EventTyping.insert] at ok
    | some a =>
      simp only [demand,h] at ok
      simp [check,h,(equal ok).1,(equal ok).2]
  | natural x =>
    obtain ⟨rfl,rest⟩ := equal ok
    exact ⟨rfl,rest⟩
  | lam q t ih | intro q t ih =>
    cases goal <;> simp [demand,EventTyping.insert] at ok
    obtain ⟨body,rest⟩ := ih ok
    obtain ⟨h,tag⟩ := EventTyping.insert.mp rest
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (grade_eq h),body⟩,tag⟩
  | app q a f x hf hx =>
    simp only [demand] at ok
    obtain ⟨arg,more⟩ := hx ok
    obtain ⟨fn,rest⟩ := hf more
    exact ⟨Bool.and_eq_true_iff.mpr ⟨fn,arg⟩,rest⟩
  | introTy t ih | introMotive t ih =>
    cases goal <;> simp [demand,EventTyping.insert] at ok
    exact ih ok
  | atMotive k b p f ih =>
    rw [demand] at ok
    split at ok
    next shape =>
      obtain ⟨fn,more⟩ := ih ok
      obtain ⟨rfl,rest⟩ := equal more
      exact ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨by simp,shape⟩,fn⟩,rest⟩
    · simp [EventTyping.insert] at ok
  | atTy b a f ih | atNat _ b f _ ih =>
    simp only [demand] at ok
    obtain ⟨fn,more⟩ := ih ok
    obtain ⟨rfl,rest⟩ := equal more
    exact ⟨Bool.and_eq_true_iff.mpr ⟨by simp,fn⟩,rest⟩
  | pair x y hx hy =>
    cases goal <;> simp [demand,EventTyping.insert] at ok
    obtain ⟨right,more⟩ := hy ok
    obtain ⟨left,rest⟩ := hx more
    exact ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,rest⟩
  | fst b p ih | snd b p ih =>
    simp only [demand] at ok
    exact ih ok
  | inl x ih | inr x ih =>
    rw [demand.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact ih ok
    · simp [EventTyping.insert] at ok
  | cases a b t l r ht hl hr =>
    simp only [demand] at ok
    obtain ⟨right,more⟩ := hr ok
    obtain ⟨left,more⟩ := hl more
    obtain ⟨subject,rest⟩ := ht more
    exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨subject,left⟩,right⟩,rest⟩
  | _ => simp [demand,EventTyping.insert] at ok

-- An ordinary value application can use a function with a natural
-- domain only through a product whose body ignores the new index.
-- The same body gives the goal at every index, including under further
-- type binders. No syntactic index for the actual term is required.
theorem natural_value {Γ q goal f x s}
    (ok : Agree (demand Γ goal (.app q (.base .nat) f x) s)) :
    check Γ (.base .nat) x = true ∧
      ∃ body, check Γ (.pi q body) f = true ∧ ∀ i, inst body i = goal := by
  have h := (typed ok).1
  simp only [check,arrow,if_true,Bool.and_eq_true] at h
  exact ⟨h.2,_,h.1,inst_weaken goal⟩

private def agrees (s : Tags) := s.toList.all fun p => p.1 == p.2

-- A natural index can depend on the argument. A plain value
-- application of the same argument must reject such a product.
private def fiber := Ty.pred 0 (.var 0)
private def plain := Proof.app .one (.base .nat) (.localVar 0) (.natural (.var 0))
#guard agrees (demand [.pi .one (weaken fiber)] fiber plain ∅)
#guard !agrees (demand [.pi .one fiber] fiber plain ∅)
#guard agrees (demand [.pi .one fiber] fiber (.atNat .one fiber (.localVar 0) (.var 0)) ∅)

-- Mixed spines retain their argument order and open arithmetic.
private def vec (n : Ix) (a : Ty) := Ty.family 0 (.nat n (.ty a .nil))
private def openVec := vec (.add (.var 0) (.lit 1)) (.tvar 0)
#guard agrees (compareTypes openVec openVec ∅)
#guard !agrees (compareTypes openVec (vec (.mul (.var 0) (.lit 1)) (.tvar 0)) ∅)
#guard !agrees (compareTypes openVec (.family 0 (.ty (.tvar 0) (.nat (.add (.var 0) (.lit 1)) .nil))) ∅)

-- As in transpose, the erased motive captures the width and element
-- type. Only its length parameter is replaced under the step binder.
private def step := Ty.pi .zero (.motive 0 [.add (.var 0) (.lit 1)])
private def transpose := vec (.var 1) (vec (.var 0) (.tvar 0))
private def expected := Ty.pi .zero (vec (.var 1) openVec)
#guard agrees (demand [.allMotive 1 step] expected (.atMotive 1 step transpose (.localVar 0)) ∅)
#guard !agrees (demand [.allMotive 1 step] expected (.atMotive 1 step (vec (.var 0) openVec) (.localVar 0)) ∅)
#guard !agrees (compareTypes (.motive 0 [.var 0]) (.motive 1 [.var 0]) ∅)
#guard !agrees (compareTypes (.motive 0 [.var 0]) (.pred 0 (.var 0)) ∅)

#guard agrees (compareTypes (.motive 0 []) (.motive 0 []) ∅)
#guard !agrees (compareTypes (.motive 0 []) (.motive 0 [.lit 0]) ∅)
#guard !agrees (compareTypes (.motive 0 [.lit 3,.lit 7]) (.motive 0 [.lit 7,.lit 3]) ∅)
#guard !agrees (compareTypes (.allMotive 0 fiber) (.allMotive 2 fiber) ∅)
#guard !agrees (demand [.allMotive 2 (.motive 0 [.lit 0])] fiber
  (.atMotive 2 (.motive 0 [.lit 0]) fiber (.localVar 0)) ∅)

#print axioms indices_equal
#print axioms args_equal
#print axioms equal
#print axioms typed
#print axioms natural_value
end No.IndexTyping
