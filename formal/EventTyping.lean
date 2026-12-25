import Checker
import Scalar

/- Public syntax determines the context of every read and the type
   required there. Compare the two type trees by their constructor tags.
   Reads in different scopes can share a tag equation only after lookup. -/
namespace No.EventTyping
open Core Record

abbrev Tags := Std.HashSet (Nat × Nat)

def Agree (s : Tags) := ∀ p ∈ s, p.1 = p.2

theorem insert {s : Tags} {x y} :
    Agree (s.insert (x,y)) ↔ x = y ∧ Agree s := by
  simp [Agree,Std.HashSet.mem_insert, or_imp, forall_and]

-- Reserve two distinct error tags for unsupported types. Source arrows
-- retain their grade. Their binder names and visibility are immaterial.
private def headTag (bad : Nat) : Ty → Nat
  | .arr _ _ .one => 2
  | .arr _ _ .many => 3
  | .both .. => 4
  | .neg .. => 5
  | .allTy _ => 6
  | .atom i => 7+i
  | _ => bad

def compareTypes (a b : Ty) (s : Tags) : Tags :=
  let out := s.insert (headTag 0 a, headTag 1 b)
  match a,b with
  | .arr x y _, .arr u v _ | .both x y, .both u v =>
    compareTypes y v (compareTypes x u out)
  | .neg x, .neg u | .allTy x, .allTy u => compareTypes x u out
  | _,_ => out

theorem equal {a b s} (ok : Agree (compareTypes a b s)) : a = b ∧ Agree s := by
  induction a generalizing b s <;> cases b <;>
    simp only [compareTypes, insert] at ok
  case arr.arr x y q hx hy u v r =>
    obtain ⟨rfl,more⟩ := hy ok
    obtain ⟨rfl,tags⟩ := hx more
    cases q <;> cases r <;> simp [insert,headTag] at tags ⊢ <;> exact tags
  case both.both x y hx hy u v =>
    obtain ⟨rfl,more⟩ := hy ok
    obtain ⟨rfl,tags⟩ := hx more
    exact ⟨rfl,(insert.mp tags).2⟩
  case allTy.allTy x hx u =>
    obtain ⟨rfl,tags⟩ := hx ok
    exact ⟨rfl,(insert.mp tags).2⟩
  case neg.neg x hx u =>
    obtain ⟨rfl,tags⟩ := hx ok
    exact ⟨rfl,(insert.mp tags).2⟩
  all_goals repeat cases ‹Kernel.Grade›
  all_goals simp [headTag] at ok ⊢ <;> first | exact ok | omega

-- The two annotations at eliminations come from public synthesis. In
-- particular a global is just an index beyond the local binders.
def demand (Γ : Ctx) (goal : Ty) : Evidence → Tags → Tags
  | .var i, s =>
    match Γ[i]? with
    | some a => compareTypes a goal s
    | none => s.insert (0,1)
  | .introTy t, s =>
    match goal with
    | .allTy b => demand (Γ.map raiseTy) b t s
    | _ => s.insert (0,1)
  | .elimTy b a f, s =>
    demand Γ (.allTy b) f (compareTypes (inst b a) goal s)
  | .lam t, s =>
    match goal with
    | .arr a b _ => demand (a::Γ) b t s
    | _ => s.insert (0,1)
  | .app q a f x, s => demand Γ a x (demand Γ (.arr a goal q) f s)
  | .pair x y, s =>
    match goal with
    | .both a b => demand Γ b y (demand Γ a x s)
    | _ => s.insert (0,1)
  | .fst b p, s => demand Γ (.both goal b) p s
  | .snd a p, s => demand Γ (.both a goal) p s
  | .inl x, s =>
    match goal with
    | .neg (.both (.neg a) (.neg _)) => demand Γ a x s
    | _ => s.insert (0,1)
  | .inr x, s =>
    match goal with
    | .neg (.both (.neg _) (.neg b)) => demand Γ b x s
    | _ => s.insert (0,1)
  | .cases a b t l r, s =>
    demand Γ (.arr b goal) r (demand Γ (.arr a goal) l (demand Γ (either a b) t s))
  | _, s => s.insert (0,1)

theorem typed {Γ goal e s} (ok : Agree (demand Γ goal e s)) :
    Core.check Γ goal e = true ∧ Agree s := by
  induction e generalizing Γ goal s with
  | var i =>
    cases h : Γ[i]? with
    | none => simp [demand,h,insert] at ok
    | some t =>
      simp [demand,h] at ok
      simp [Core.check,h,(equal ok).1,(equal ok).2]
  | introTy t ih =>
    cases goal <;> simp [demand,insert] at ok
    exact ih ok
  | elimTy b a f ih =>
    simp only [demand] at ok
    obtain ⟨fn,proof⟩ := ih ok
    obtain ⟨rfl,rest⟩ := equal proof
    exact ⟨Bool.and_eq_true_iff.mpr ⟨by simp,fn⟩,rest⟩
  | lam t ih =>
    cases goal <;> simp [demand,insert] at ok
    exact ih ok
  | app q a f x hf hx =>
    simp only [demand] at ok
    obtain ⟨arg,more⟩ := hx ok
    obtain ⟨fn,rest⟩ := hf more
    exact ⟨Bool.and_eq_true_iff.mpr ⟨fn,arg⟩, rest⟩
  | pair x y hx hy =>
    cases goal <;> simp [demand,insert] at ok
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
    · simp [insert] at ok
  | cases a b t l r ht hl hr =>
    simp only [demand] at ok
    obtain ⟨right,more⟩ := hr ok
    obtain ⟨left,more⟩ := hl more
    obtain ⟨subject,rest⟩ := ht more
    exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨subject,left⟩,right⟩,rest⟩
  | _ => simp [demand,insert] at ok

-- The order is independent of hash table traversal. Each equation gets
-- two literal slots so the two inputs are explicit even when they agree.
def ordered (tags : Tags) :=
  tags.toList.mergeSort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)

def equations (Γ : Ctx) (goal : Ty) (e : Evidence) := ordered (demand Γ goal e ∅)

def literals : List (Nat × Nat) → Slots
  | [] => []
  | (x,y) :: more => some x :: some y :: literals more

def gates : List (Nat × Nat) → Nat → List Gate
  | [], _ => []
  | _ :: more, i => .eq i (i+1) :: gates more (i+2)

private theorem lower {ps : List (Nat × Nat)} {v : Values} {i}
    (fixed : ∀ j n, (literals ps)[j]? = some (some n) → v (i+j) = n) :
    Accept (gates ps i) v ↔ ∀ p ∈ ps, p.1 = p.2 := by
  induction ps generalizing i with
  | nil => simp [Accept,gates]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have tail := ih (i := i+2) (by
      intro j n h
      rw [Nat.add_assoc,Nat.add_comm 2]
      exact fixed (j+2) n (by simpa [literals] using h))
    have left : v i = x := fixed 0 x rfl
    have right := fixed 1 y rfl
    rw [show gates ((x,y)::ps) i = [.eq i (i+1)] ++ gates ps (i+2) from rfl, independent,tail]
    simp [Accept,Gate.holds,left,right]

theorem agreement {tags pre inputs xs}
    (bind : Binds (pre ++ literals (ordered tags)) inputs xs)
    (pass : Accept (gates (ordered tags) pre.length) (values xs)) :
    Agree tags := by
  have fixed (j n) (hit : (literals (ordered tags))[j]? = some (some n)) :
      values xs (pre.length+j) = n := by
    apply Scalar.constant bind
    rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have ok := (lower fixed).mp pass
  simpa only [Agree,ordered,List.mem_mergeSort,Std.HashSet.mem_toList] using ok

theorem compiled {Γ goal e pre inputs xs}
    (bind : Binds (pre ++ literals (equations Γ goal e)) inputs xs)
    (pass : Accept (gates (equations Γ goal e) pre.length) (values xs)) :
    Core.check Γ goal e = true :=
  (typed (agreement bind pass)).1

theorem bound (ps i) : ∀ g ∈ gates ps i, Bridge.exponent 256 g ≤ 257 := by
  induction ps generalizing i <;> simp_all [gates,Bridge.exponent] <;> solve_by_elim

#print axioms equal
#print axioms typed
#print axioms compiled
end No.EventTyping
