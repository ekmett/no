import EventTyping
import IndexedUsage

/- Compile open unary predicate applications by comparing both the
   family and its index. A literal and a variable never share a tag.
   The literal itself can occupy an entire bounded word. -/
namespace No.IndexTyping
open Index EventTyping
open Kernel (Grade)

private def number : Grade → Nat
  | .zero => 0
  | .one => 1
  | .many => 2

private theorem grade_eq {a b} (h : number a = number b) : a = b := by
  cases a <;> cases b <;> simp_all [number]

private def ix (a b : Ix) (s : Tags) :=
  match a,b with
  | .var i,.var j => (s.insert (0,0)).insert (i,j)
  | .lit i,.lit j => (s.insert (1,1)).insert (i,j)
  | .var _,.lit _ => s.insert (0,1)
  | .lit _,.var _ => s.insert (1,0)
  | _,_ => s.insert (0,1)

private theorem ix_equal {a b s} (ok : Agree (ix a b s)) : a = b ∧ Agree s := by
  cases a <;> cases b <;> simp [ix,EventTyping.insert] at ok ⊢ <;> exact ok

private def tag (other : Nat) : Ty → Nat
  | .base _ => 2
  | .pred .. => 3
  | .pi .. => 4
  | .arr .. => 5
  | .both .. => 6
  | _ => other

private def base (other : Nat) : Core.Ty → Nat
  | .nat => 2
  | .atom i => 3+i
  | _ => other

private theorem base_equal {a b} (ok : base 0 a = base 1 b) : a = b := by
  cases a <;> cases b <;> simp [base] at ok ⊢ <;> omega

def compareTypes (a b : Ty) (s : Tags) : Tags :=
  let out := s.insert (tag 0 a,tag 1 b)
  match a,b with
  | .base x,.base y => out.insert (base 0 x,base 1 y)
  | .pred p x,.pred q y => ix x y (out.insert (p,q))
  | .pi p x,.pi q y => compareTypes x y (out.insert (number p,number q))
  | .arr p x u,.arr q y v =>
    compareTypes u v (compareTypes x y (out.insert (number p,number q)))
  | .both x u,.both y v => compareTypes u v (compareTypes x y out)
  | _,_ => out

theorem equal {a b s} (ok : Agree (compareTypes a b s)) : a = b ∧ Agree s := by
  induction a generalizing b s <;> cases b <;>
    simp only [compareTypes,tag,EventTyping.insert] at ok
  case base.base =>
    obtain rfl := base_equal ok.1
    exact ⟨rfl,ok.2.2⟩
  case pred.pred =>
    obtain ⟨rfl,t⟩ := ix_equal ok
    obtain ⟨rfl,v⟩ := EventTyping.insert.mp t
    exact ⟨rfl,(EventTyping.insert.mp v).2⟩
  case pi.pi p x ih q y =>
    obtain ⟨rfl,t⟩ := ih ok
    obtain ⟨h,v⟩ := EventTyping.insert.mp t
    obtain rfl := grade_eq h
    exact ⟨rfl,(EventTyping.insert.mp v).2⟩
  case arr.arr p x u hx hu q y v =>
    obtain ⟨rfl,more⟩ := hu ok
    obtain ⟨rfl,t⟩ := hx more
    obtain ⟨h,w⟩ := EventTyping.insert.mp t
    obtain rfl := grade_eq h
    exact ⟨rfl,(EventTyping.insert.mp w).2⟩
  case both.both x u hx hu y v =>
    obtain ⟨rfl,more⟩ := hu ok
    obtain ⟨rfl,t⟩ := hx more
    exact ⟨rfl,(EventTyping.insert.mp t).2⟩
  all_goals simp at ok

def demand (Γ : List Ty) (goal : Ty) : Proof → Tags → Tags
  | .localVar i,s =>
    match Γ[i]? with
    | some a => compareTypes a goal s
    | none => s.insert (0,1)
  | .lam q t,s =>
    match goal with
    | .arr p a b => demand (a::Γ) b t (s.insert (number q,number p))
    | _ => s.insert (0,1)
  | .app q a f x,s => demand Γ a x (demand Γ (.arr q a goal) f s)
  | .intro q t,s =>
    match goal with
    | .pi p b => demand (Γ.map weaken) b t (s.insert (number q,number p))
    | _ => s.insert (0,1)
  | .atNat q b f x,s =>
    demand Γ (.pi q b) f (compareTypes (inst b x) goal s)
  | .pair x y,s =>
    match goal with
    | .both a b => demand Γ b y (demand Γ a x s)
    | _ => s.insert (0,1)
  | .fst b p,s => demand Γ (.both goal b) p s
  | .snd a p,s => demand Γ (.both a goal) p s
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
  | atNat q b f x ih =>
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
  | _ => simp [demand,EventTyping.insert] at ok

#print axioms equal
#print axioms typed
end No.IndexTyping
