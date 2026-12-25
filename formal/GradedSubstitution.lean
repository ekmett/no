import Tracked
import Footprint

/- A substitution acts additively on counts. It need not preserve every
   disjoint pair. It suffices that its image of the whole footprint fits
   in one bit per slot, as guaranteed at a checked beta redex. -/
namespace No.Quantitative
open No.Core No.Usage No.Footprint
open No.Kernel (Grade)

-- Both the explicit core and indexed evidence act on the same packed
-- tape. Only their interpretation of lexical variables is different.
namespace Substitution

structure Action where
  map : Counts → Counts
  empty : map zero = zero
  add : ∀ x y, map (merge x y) = merge (map x) (map y)

private def Action.id : Action := ⟨fun x => x,rfl,fun _ _ => rfl⟩

private def Action.lift (m : Action) : Action where
  map x := cons (x 0) (m.map (lower x))
  empty := by
    change cons 0 (m.map zero) = zero
    rw [m.empty]
    funext i; cases i <;> rfl
  add x y := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun (m.add (lower x) (lower y)) i

def Action.under (m : Action) : Grade → Action
  | .one => m.lift
  | _ => m

def extend : Grade → Action
  | .one => ⟨cons 0, by funext i; cases i <;> rfl,
      by intro x y; funext i; cases i <;> rfl⟩
  | _ => .id

def replace (z : Counts) : Grade → Action
  | .one => ⟨fun x i => x (i+1) + x 0 * z i, by funext i; simp [Footprint.zero],
      by intro x y; funext i; simp [merge,Nat.add_mul]; omega⟩
  | _ => .id

private def Bounded (x : Counts) := ∀ i, x i ≤ 1

def Moves (m : Action) (f g : Flow) :=
  ∀ ⦃x⦄, Uses f x → Bounded (m.map x) → Uses g (m.map x)

theorem Moves.skip (m : Action) : Moves m .skip .skip := by
  intro x u _
  cases u
  rw [m.empty]
  exact .skip

theorem Moves.seq {m f g f' g'} (left : Moves m f f') (right : Moves m g g') :
    Moves m (.seq f g) (.seq f' g') := by
  intro x u ok
  cases u with
  | seq a b _ =>
    rw [m.add] at ok ⊢
    unfold Bounded merge at ok
    exact .seq (left a (fun i => by have := ok i; omega))
      (right b (fun i => by have := ok i; omega)) (fun i => by have := ok i; omega)

theorem Moves.alt {m f g f' g'} (left : Moves m f f') (right : Moves m g g') :
    Moves m (.alt f g) (.alt f' g') := by
  intro x u ok
  cases u with
  | alt a b => exact .alt (left a ok) (right b ok)

theorem Moves.arg {m f g} (h : Moves m f g) (q : Grade) :
    Moves m (arg q f) (arg q g) := by
  cases q with
  | one => exact h
  | zero =>
    intro x u _
    cases u
    rw [m.empty]
    exact .erased
  | many =>
    intro x u ok
    cases u with
    | many b =>
      have body := h b ok
      rw [m.empty] at body ⊢
      exact .many body

theorem Moves.scope {m f g q} (h : Moves (m.under q) f g) :
    Moves m (scope q f) (scope q g) := by
  cases q with
  | many | zero => exact h
  | one =>
    intro x u ok
    cases u with
    | bind body head =>
      refine .bind (h body ?_) head
      intro i
      cases i with
      | zero => exact Nat.le_of_eq head
      | succ i => exact ok i

-- Reading the binder itself is fixed by an action lifted under it.
theorem head {q gs ds} (m : Action) :
    Moves (m.under q) (lookup (q::gs) 0) (lookup (q::ds) 0) := by
  cases q with
  | zero => intro x u; cases u
  | many => exact Moves.skip _
  | one =>
    intro x u _
    cases u
    have eq : lower (Footprint.singleton 0) = zero := by
      funext i; simp [lower,Footprint.singleton,Footprint.zero]
    have fix : m.lift.map (Footprint.singleton 0) = Footprint.singleton 0 := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simpa [Footprint.singleton,Footprint.zero] using
          congrFun ((congrArg m.map eq).trans m.empty) i
    change Uses (.read 0) (m.lift.map (Footprint.singleton 0))
    rw [fix]
    exact .read

private theorem lookup_shift (gs : List Grade) (i : Nat) :
    lookup (.one::gs) (i+1) =
      match gs[i]? with
      | some .one => .read ((gs.take i).countP linear + 1)
      | some .many => .skip
      | _ => .blocked := by
  simp [lookup,linear]; rfl

private theorem lookup_skip {gs : List Grade} {i q} (h : q ≠ Grade.one) :
    lookup (q::gs) (i+1) = lookup gs i := by
  simp [lookup,linear,h]

private theorem shift_single (i : Nat) :
    (extend .one).map (Footprint.singleton i) = Footprint.singleton (i+1) := by
  funext j
  cases j <;> simp [extend,cons,Footprint.singleton]

theorem shift_lookup (gs : List Grade) (q : Grade) (i : Nat) :
    Moves (extend q) (lookup gs i) (lookup (q::gs) (i+1)) := by
  intro x u _
  cases q with
  | zero | many =>
    rw [lookup_skip (by decide)]
    exact u
  | one =>
    rw [lookup_shift]
    unfold lookup at u
    cases h : gs[i]? with
    | none => rw [h] at u; cases u
    | some q =>
      rw [h] at u
      cases q <;> cases u
      · rw [shift_single]; exact .read
      · rw [(extend .one).empty]; exact .skip

private theorem unshift_lookup {gs i x q} (u : Uses (lookup (q::gs) (i+1)) x) :
    ∃ y, Uses (lookup gs i) y ∧ x = (extend q).map y := by
  cases q with
  | zero | many =>
    rw [lookup_skip (by decide)] at u
    exact ⟨x,u,rfl⟩
  | one =>
    rw [lookup_shift] at u
    unfold lookup
    cases h : gs[i]? with
    | none => rw [h] at u; cases u
    | some q =>
      rw [h] at u
      cases q <;> cases u
      · exact ⟨_,.read,(shift_single _).symm⟩
      · exact ⟨_,.skip,(extend .one).empty.symm⟩

theorem Moves.tail {gs i m f g} (h : Moves m (lookup gs i) f) {q}
    (wk : Moves (extend q) f g) :
    Moves (m.under q) (lookup (q::gs) (i+1)) g := by
  intro x u ok
  obtain ⟨y,hy,rfl⟩ := unshift_lookup u
  have eq : (m.under q).map ((extend q).map y) = (extend q).map (m.map y) := by
    cases q <;> rfl
  rw [eq] at ok ⊢
  exact wk (h hy (by
    cases q with
    | zero | many => exact ok
    | one => exact fun i => ok (i+1))) ok

theorem replace_head {gs q g z} (used : Uses (arg q g) z) :
    Moves (replace z q) (lookup (q::gs) 0) g := by
  intro y u _
  cases q with
  | zero => cases u
  | many =>
    cases u
    cases used with
    | many h => exact h
  | one =>
    cases u
    have eq : (replace z .one).map (Footprint.singleton 0) = z := by
      funext i; simp [replace,Footprint.singleton]
    change Uses g ((replace z .one).map (Footprint.singleton 0))
    rw [eq]
    exact used

theorem replace_tail (gs q i z) :
    Moves (replace z q) (lookup (q::gs) (i+1)) (lookup gs i) := by
  intro y u _
  obtain ⟨v,hv,rfl⟩ := unshift_lookup u
  have eq : (replace z q).map ((extend q).map v) = v := by
    cases q with
    | zero | many => rfl
    | one => funext j; simp [replace,extend,cons]
  rw [eq]
  exact hv

-- The checked redex supplies a footprint for the argument. Any body
-- transformed by the corresponding action spends the original total.
theorem redex {q f g v} (ok : Uses (.seq (scope q f) (arg q g)) v) :
    ∃ z, Uses (arg q g) z ∧ ∀ {k}, Moves (replace z q) f k → Uses k v := by
  have bound := ok.bit
  cases ok with
  | @seq _ y _ z h u _ =>
    refine ⟨z,u,?_⟩
    intro k m
    have pull : ∃ w, Uses f w ∧ (replace z q).map w = merge y z := by
      cases q with
      | zero | many =>
        cases u
        exact ⟨_,h,by funext i; simp [merge,Footprint.zero,replace,Action.id]⟩
      | one =>
        cases h with
        | bind body head =>
          exact ⟨_,body,by funext i; simp [merge,replace,lower,head]⟩
    obtain ⟨w,hw,e⟩ := pull
    rw [← e] at bound ⊢
    exact m hw bound

end Substitution
open Substitution

-- The core traversal is shared by weakening and simultaneous substitution.
-- A local map only has to explain what it does to variables and binders.
private theorem move {ρ : Type} (read : ρ → Nat → Term) (up : ρ → ρ)
    (OK : Ctx → Ctx → List Grade → List Grade → ρ → Action → Prop)
    (var : ∀ {Γ Δ gs ds σ m i a}, OK Γ Δ gs ds σ m → Γ[i]? = some a →
      ∃ g, Tracked Δ ds (read σ i) a g ∧ Moves m (lookup gs i) g)
    (push : ∀ {Γ Δ gs ds σ m a q}, OK Γ Δ gs ds σ m →
      OK (a::Γ) (a::Δ) (q::gs) (q::ds) (up σ) (m.under q))
    (pushTy : ∀ {Γ Δ gs ds σ m}, OK Γ Δ gs ds σ m →
      OK (Γ.map raiseTy) (Δ.map raiseTy) gs ds σ m)
    {Γ Δ gs ds t a f σ m} (h : Tracked Γ gs t a f) (ok : OK Γ Δ gs ds σ m) :
    ∃ g, Tracked Δ ds (walk read up σ t) a g ∧ Moves m f g := by
  induction h generalizing Δ ds σ m with
  | var hit => exact var ok hit
  | num => exact ⟨_,.num,Moves.skip m⟩
  | decide d => exact ⟨_,.decide d,Moves.skip m⟩
  | introTy _ ih =>
    obtain ⟨_,h,r⟩ := ih (pushTy ok)
    exact ⟨_,.introTy h,r⟩
  | elimTy _ ih =>
    obtain ⟨_,h,r⟩ := ih ok
    exact ⟨_,.elimTy h,r⟩
  | conv _ eq ih =>
    obtain ⟨_,h,r⟩ := ih ok
    exact ⟨_,.conv h eq,r⟩
  | @lam a _ q _ _ _ _ _ ih =>
    obtain ⟨_,h,r⟩ := ih (push (a:=a) (q:=q) ok)
    exact ⟨_,.lam h,Moves.scope r⟩
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | hide _ ih =>
    obtain ⟨_,h,r⟩ := ih ok
    first | exact ⟨_,.fst h,r⟩ | exact ⟨_,.snd h,r⟩ | exact ⟨_,.inl h,r⟩
          | exact ⟨_,.inr h,r⟩ | exact ⟨_,.hide h,r⟩
  | @counter _ _ _ _ _ _ _ _ q _ _ l r =>
    obtain ⟨_,x,p⟩ := l ok
    obtain ⟨_,y,u⟩ := r ok
    exact ⟨_,.counter x y,Moves.seq (p.arg q) u⟩
  | app _ _ l r | pair _ _ l r | cut _ _ l r
  | unpack _ _ l r | openTy _ _ l r =>
    obtain ⟨_,x,p⟩ := l ok
    obtain ⟨_,y,q⟩ := r ok
    first | exact ⟨_,.app x y,p.seq (q.arg _)⟩ | exact ⟨_,.pair x y,p.alt q⟩
          | exact ⟨_,.cut x y,p.seq q⟩
          | exact ⟨_,.unpack x y,p.seq q⟩ | exact ⟨_,.openTy x y,p.seq q⟩
  | cases _ _ _ s l r =>
    obtain ⟨_,v,d⟩ := s ok
    obtain ⟨_,x,p⟩ := l ok
    obtain ⟨_,y,q⟩ := r ok
    exact ⟨_,.cases v x y,d.seq (p.alt q)⟩

private theorem weaken {Γ gs t a f} (h : Tracked Γ gs t a f) (b : Ty) (q : Grade) :
    ∃ g, Tracked (b::Γ) (q::gs) (shift t) a g ∧ Moves (extend q) f g := by
  let OK := fun (Γ Δ : Ctx) (gs ds : List Grade) (σ : Nat → Nat) (m : Action) =>
    ∀ i, Γ[i]? = Δ[σ i]? ∧ Moves m (lookup gs i) (lookup ds (σ i))
  refine move (fun σ i => .var (σ i)) liftIndex OK ?_ ?_ ?_ (σ:=Nat.succ) (Δ:=b::Γ) (ds:=q::gs) (m:=extend q) h
    (fun i => ⟨rfl,shift_lookup gs q i⟩)
  · intro Γ Δ gs ds σ m i a ok hit
    exact ⟨_,.var ((ok i).1.symm.trans hit),(ok i).2⟩
  · intro Γ Δ gs ds σ m a q ok i
    cases i with
    | zero => exact ⟨rfl,head m⟩
    | succ i => exact ⟨(ok i).1,Moves.tail (ok i).2 (shift_lookup ds q (σ i))⟩
  · intro Γ Δ gs ds σ m ok i
    exact ⟨by simp [(ok i).1],(ok i).2⟩

private theorem substitute {Γ gs t a b f x q g z}
    (body : Tracked (a::Γ) (q::gs) t b f) (value : Tracked Γ gs x a g)
    (used : Uses (arg q g) z) :
    ∃ k, Tracked Γ gs (subst x t) b k ∧ Moves (replace z q) f k := by
  let OK := fun (Γ Δ : Ctx) (gs ds : List Grade) (σ : Nat → Term) (m : Action) =>
    ∀ i c, Γ[i]? = some c → ∃ k, Tracked Δ ds (σ i) c k ∧ Moves m (lookup gs i) k
  unfold subst
  refine move (fun σ i => σ i) liftTerm OK (fun ok hit => ok _ _ hit) ?_ ?_ body ?_
  · intro Γ Δ gs ds σ m a q ok i c hit
    cases i with
    | zero => exact ⟨_,.var hit,head m⟩
    | succ i =>
      obtain ⟨_,h,r⟩ := ok i c hit
      obtain ⟨_,w,s⟩ := weaken h a q
      exact ⟨_,w,r.tail s⟩
  · intro Γ Δ gs ds σ m ok i c hit
    rw [List.getElem?_map] at hit
    obtain ⟨d,look,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨_,h,r⟩ := ok i d look
    exact ⟨_,h.weakenTy,r⟩
  · intro i c hit
    cases i with
    | zero =>
      simp at hit
      subst c
      exact ⟨_,value,replace_head used⟩
    | succ i => exact ⟨_,.var hit,replace_tail gs q i z⟩

/-- Substitute an open argument at any grade. Linear consumption is
    transferred to the argument. Unrestricted uses can be repeated only
    with empty footprint. Erased positions impose no resource obligation. -/
theorem Tracked.subst {Γ gs t a b f x q g v}
    (body : Tracked (a::Γ) (q::gs) t b f) (value : Tracked Γ gs x a g)
    (ok : Uses (.seq (scope q f) (arg q g)) v) :
    ∃ k, Tracked Γ gs (Core.subst x t) b k ∧ Uses k v := by
  obtain ⟨_,u,pay⟩ := redex ok
  obtain ⟨k,d,m⟩ := substitute body value u
  exact ⟨k,d,pay m⟩

/-- Weaken under a fresh linear binder, retaining an unused head slot. -/
theorem Tracked.weaken_linear {Γ gs t a f x} (h : Tracked Γ gs t a f) (u : Uses f x)
    (b : Ty) : ∃ g, Tracked (b::Γ) (.one::gs) (shift t) a g ∧ Uses g (cons 0 x) := by
  obtain ⟨_,d,p⟩ := weaken h b .one
  refine ⟨_,d,p u ?_⟩
  intro i
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact u.bit i

#print axioms Tracked.weaken_linear
#print axioms Tracked.subst
end No.Quantitative
