import GradedSubstitution
import Preservation

/- Subject reduction for the same explicit verifier, on open budgets.
   The reduct may have different control flow and reuse different
   annotations. Its footprint, and hence the entire residual, are fixed. -/
namespace No.Quantitative
open No.Core No.Core.Ty No.Usage No.Footprint
open No.Kernel (Grade)

theorem beta {Γ gs a b t q f x g v}
    (fn : Tracked Γ gs (.lam t) (arr a b q) f) (value : Tracked Γ gs x a g)
    (ok : Uses (.seq f (arg q g)) v) :
    ∃ k, Tracked Γ gs (subst x t) b k ∧ Uses k v := by
  obtain ⟨_,_,_,body,dom,cod,rfl⟩ := fn.lambda
  obtain ⟨_,result,used⟩ := body.subst (value.conv dom) ok
  exact ⟨_,result.conv cod,used⟩

-- Cases and unpacking put the handler before the selected payload.
private theorem swap {f g v} (h : Uses (.seq f g) v) : Uses (.seq g f) v := by
  cases h with
  | @seq _ x _ y l r sep =>
    have eq : merge x y = merge y x := funext fun _ => Nat.add_comm _ _
    rw [eq]
    exact .seq r l (fun i => (sep i).symm)

private theorem rotate {f g h v} (u : Uses (.seq (.seq f g) h) v) :
    Uses (.seq (.seq h f) g) v := by
  cases swap u with
  | @seq _ x _ _ hx pair sep =>
    cases pair with
    | @seq _ y _ z hy hz dis =>
      have eq : merge x (merge y z) = merge (merge x y) z :=
        funext fun _ => (Nat.add_assoc _ _ _).symm
      rw [eq]
      unfold disjoint merge at sep
      exact .seq (.seq hx hy (fun i => by have := sep i; omega)) hz
        (by intro i; have := sep i; have := dis i; unfold merge; omega)

private theorem reduce_arg {Γ gs t a f q u v}
    (h : Tracked Γ gs t a f)
    (ih : ∀ {s w}, Reduce t s → Uses f w → ∃ k, Tracked Γ gs s a k ∧ Uses k w)
    (r : Reduce t u) (ok : Uses (arg q f) v) :
    ∃ k, Tracked Γ gs u a k ∧ Uses (arg q k) v := by
  cases q with
  | one => exact ih r ok
  | zero =>
    -- Erasure skips resource checks, never type checks.
    cases ok
    obtain ⟨_,d⟩ := track_has (Core.preserve h.forget r) gs
    exact ⟨_,d,.erased⟩
  | many =>
    cases ok with
    | many used =>
      obtain ⟨_,d,p⟩ := ih r used
      exact ⟨_,d,.many p⟩

theorem preserve {Γ gs t a f u v}
    (h : Tracked Γ gs t a f) (red : Reduce t u) (ok : Uses f v) :
    ∃ g, Tracked Γ gs u a g ∧ Uses g v := by
  induction h generalizing u v with
  | introTy _ ih =>
    obtain ⟨_,d,p⟩ := ih red ok
    exact ⟨_,.introTy d,p⟩
  | elimTy _ ih =>
    obtain ⟨_,d,p⟩ := ih red ok
    exact ⟨_,.elimTy d,p⟩
  | conv _ eq ih =>
    obtain ⟨_,d,p⟩ := ih red ok
    exact ⟨_,.conv d eq,p⟩
  | var hit => cases red; exact ⟨_,.var hit,ok⟩
  | num => cases red; exact ⟨_,.num,ok⟩
  | decide d => cases red; exact ⟨_,.decide d,ok⟩
  | @lam _ _ q _ _ _ _ body ih =>
    cases red with
    | same => exact ⟨_,.lam body,ok⟩
    | lam r =>
      cases q with
      | zero | many =>
        obtain ⟨_,d,p⟩ := ih r ok
        exact ⟨_,.lam d,p⟩
      | one =>
        cases ok with
        | bind used head =>
          obtain ⟨_,d,p⟩ := ih r used
          exact ⟨_,.lam d,.bind p head⟩
  | app fn x i j =>
    cases red with
    | same => exact ⟨_,.app fn x,ok⟩
    | beta => exact beta fn x ok
    | app r s =>
      cases ok with
      | seq l a sep =>
        obtain ⟨_,d,p⟩ := i r l
        obtain ⟨_,e,q⟩ := reduce_arg x j s a
        exact ⟨_,.app d e,.seq p q sep⟩
  | pair x y i j =>
    cases red with
    | same => exact ⟨_,.pair x y,ok⟩
    | pair r s =>
      cases ok with
      | alt l a =>
        obtain ⟨_,d,p⟩ := i r l
        obtain ⟨_,e,q⟩ := j s a
        exact ⟨_,.pair d e,.alt p q⟩
  | fst x i =>
    cases red with
    | same => exact ⟨_,.fst x,ok⟩
    | proj r =>
      obtain ⟨_,d,p⟩ := i r ok
      exact ⟨_,.fst d,p⟩
    | fst =>
      obtain ⟨_,_,l,_,rfl⟩ := x.components
      cases ok with
      | alt p _ => exact ⟨_,l,p⟩
  | snd x i =>
    cases red with
    | same => exact ⟨_,.snd x,ok⟩
    | proj r =>
      obtain ⟨_,d,p⟩ := i r ok
      exact ⟨_,.snd d,p⟩
    | snd =>
      obtain ⟨_,_,_,r,rfl⟩ := x.components
      cases ok with
      | alt _ p => exact ⟨_,r,p⟩
  | inl x i =>
    cases red with
    | same => exact ⟨_,.inl x,ok⟩
    | inj r =>
      obtain ⟨_,d,p⟩ := i r ok
      exact ⟨_,.inl d,p⟩
  | inr x i =>
    cases red with
    | same => exact ⟨_,.inr x,ok⟩
    | inj r =>
      obtain ⟨_,d,p⟩ := i r ok
      exact ⟨_,.inr d,p⟩
  | cases s l r i j k =>
    cases red with
    | same => exact ⟨_,.cases s l r,ok⟩
    | cases x y z =>
      cases ok with
      | seq a b sep =>
        cases b with
        | alt bl br =>
          obtain ⟨_,d,p⟩ := i x a
          obtain ⟨_,e,q⟩ := j y bl
          obtain ⟨_,f,u⟩ := k z br
          exact ⟨_,.cases d e f,.seq p (.alt q u) sep⟩
    | left | right =>
      cases swap ok with
      | seq alt a sep =>
        cases alt with
        | alt bl br =>
          first | exact ⟨_,.app l s.injection,.seq bl a sep⟩
                | exact ⟨_,.app r s.injection,.seq br a sep⟩
  | counter x n i j =>
    cases red with
    | same => exact ⟨_,.counter x n,ok⟩
    | counter r s =>
      cases ok with
      | seq a b sep =>
        obtain ⟨_,d,p⟩ := reduce_arg x i r a
        obtain ⟨_,e,q⟩ := j s b
        exact ⟨_,.counter d e,.seq p q sep⟩
  | hide x i =>
    cases red with
    | same => exact ⟨_,.hide x,ok⟩
    | hide r =>
      obtain ⟨_,d,p⟩ := i r ok
      exact ⟨_,.hide d,p⟩
  | unpack s k i j =>
    cases red with
    | same => exact ⟨_,.unpack s k,ok⟩
    | handler r t =>
      cases ok with
      | seq a b sep =>
        obtain ⟨_,d,p⟩ := i r a
        obtain ⟨_,e,q⟩ := j t b
        exact ⟨_,.unpack d e,.seq p q sep⟩
    | unpack =>
      obtain ⟨_,_,x,n,rfl⟩ := s.unpair
      exact ⟨_,.app (.app k x) n,rotate ok⟩
    | openTy => exact s.no_hidden_arrow.elim
  | openTy s k i j =>
    cases red with
    | same => exact ⟨_,.openTy s k,ok⟩
    | handler r t =>
      cases ok with
      | seq a b sep =>
        obtain ⟨_,d,p⟩ := i r a
        obtain ⟨_,e,q⟩ := j t b
        exact ⟨_,.openTy d e,.seq p q sep⟩
    | openTy =>
      obtain ⟨ty,payload⟩ := s.open_hidden
      have handler := k.elimTy (s:=ty)
      simp only [inst,replaceTy] at handler
      rw [show ∀ c, replaceTy (cons ty atom) (raiseTy c) = c from fun c => inst_raise c ty] at handler
      exact ⟨_,.app handler payload,swap ok⟩
    | unpack => exact s.no_counter_all.elim
  | cut x n i j =>
    cases red with
    | same => exact ⟨_,.cut x n,ok⟩
    | cut r s =>
      cases ok with
      | seq a b sep =>
        obtain ⟨_,d,p⟩ := i r a
        obtain ⟨_,e,q⟩ := j s b
        exact ⟨_,.cut d e,.seq p q sep⟩

theorem preserve_many {Γ gs t a f u v}
    (h : Tracked Γ gs t a f) (steps : Steps t u) (ok : Uses f v) :
    ∃ g, Tracked Γ gs u a g ∧ Uses g v := by
  induction steps generalizing f with
  | refl => exact ⟨_,h,ok⟩
  | more r _ ih =>
    obtain ⟨_,d,p⟩ := preserve h r ok
    exact ih d p

/-- A single reduct certificate works simultaneously for all budgets,
    including inputs on which the original verification failed. -/
theorem same_verifier {Γ gs a e u v} (valid : check Γ a e = true)
    (used : Uses (flow gs a e) v) (steps : Steps (erase e) u) :
    ∃ d, erase d = u ∧ check Γ a d = true ∧ verify Γ gs a d = verify Γ gs a e := by
  obtain ⟨_,d,p⟩ := preserve_many (track valid gs) steps used
  obtain ⟨e',eraseEq,ok,rfl⟩ := tracked_iff.mp d
  exact ⟨e',eraseEq,ok,by funext r; simp [verify,valid,ok,p.run_eq used]⟩

theorem recheck {Γ gs a e r s u} (ok : verify Γ gs a e r = some s)
    (steps : Steps (erase e) u) : ∃ d, erase d = u ∧ verify Γ gs a d r = some s := by
  have h := ok
  unfold verify at h
  split at h
  · rename_i checked
    obtain ⟨_,used,_⟩ := extract h
    obtain ⟨d,eq,_,same⟩ := same_verifier checked.2.2 used steps
    exact ⟨d,eq,by rw [same,ok]⟩
  · contradiction

-- The polytype wrapper is absent from the term being reduced. The two
-- uses are alternatives. A spent slot and an untouched slot survive.
private def bothUses : Evidence :=
  .app .one nat
    (.elimTy (arr (atom 0) (both (atom 0) (atom 0))) nat
      (.introTy (.lam (.pair (.var 0) (.var 0)))))
    (.var 1)

example : ∃ d, erase d = .var 1 ∧ verify [nat,nat,nat] [.one,.one,.one] nat d
    [false,true,true] = some [false,false,true] :=
  recheck (e:=.fst nat bothUses) (by decide)
    (.more (.proj .beta) (.more .fst .refl))

-- Taking only the selected path would incorrectly accept this projection.
example : verify [nat] [.one] nat (.fst nat (.pair (.var 0) (.num 2))) [true] = none := by decide

-- Dropping the argument may discard its reads only at grade zero.
example : verify [nat] [.one] nat (.app .many nat (.lam (.num 3)) (.var 0)) [true] = none := by decide
example : ∃ d, erase d = .num 3 ∧ verify [nat] [.one] nat d [true] = some [true] :=
  recheck (e:=.app .zero nat (.lam (.num 3)) (.var 0)) (by decide) (.more .beta .refl)

-- Failing to shift under this unrestricted binder would leave the slot live.
example : ∃ d, erase d = .lam (.var 1) ∧
    verify [nat] [.one] (arr nat nat .many) d [true] = some [false] :=
  recheck (e:=.app .one nat (.lam (.lam (.var 1))) (.var 0)) (by decide) (.more .beta .refl)
example : verify [nat] [.one] (arr nat nat .many) (.lam (.var 0)) [true] = some [true] := by decide

#print axioms beta
#print axioms preserve
#print axioms same_verifier
#print axioms recheck
end No.Quantitative
