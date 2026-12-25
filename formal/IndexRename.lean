import IndexReindex

/- A lexical renaming has one coordinate map for each role. Crossing
   a binder fixes its own coordinate zero and leaves the other three
   maps unchanged. -/
namespace No.Index

abbrev Renaming := Kind → Nat → Nat

def Renaming.under (ρ : Renaming) (k : Kind) : Renaming :=
  fun j => if j = k then Core.liftIndex (ρ j) else ρ j

def Renaming.insert (k : Kind) : Renaming :=
  fun j => if j = k then Nat.succ else id

def Renaming.ty (ρ : Renaming) : Ty → Ty :=
  renAll (ρ .index) (ρ .typeVar) (ρ .motive)

def Renaming.ix (ρ : Renaming) : Ix → Ix :=
  replace (Ix.var ∘ ρ .index)

def Proof.rename (ρ : Renaming) : Proof → Proof
  | .localVar i => .localVar (ρ .proof i)
  | .natural x => .natural (ρ.ix x)
  | .lam q e => .lam q (e.rename (ρ.under .proof))
  | .intro q e => .intro q (e.rename (ρ.under .index))
  | .introTy e => .introTy (e.rename (ρ.under .typeVar))
  | .introMotive e => .introMotive (e.rename (ρ.under .motive))
  | .app q a f t => .app q (ρ.ty a) (f.rename ρ) (t.rename ρ)
  | .atNat q b f x => .atNat q ((ρ.under .index).ty b) (f.rename ρ) (ρ.ix x)
  | .atTy b a f => .atTy ((ρ.under .typeVar).ty b) (ρ.ty a) (f.rename ρ)
  | .atMotive k b p f => .atMotive k ((ρ.under .motive).ty b)
      (renAll (liftMany k (ρ .index)) (ρ .typeVar) (ρ .motive) p) (f.rename ρ)
  | .pair l r => .pair (l.rename ρ) (r.rename ρ)
  | .fst b t => .fst (ρ.ty b) (t.rename ρ)
  | .snd a t => .snd (ρ.ty a) (t.rename ρ)
  | .inl t => .inl (t.rename ρ)
  | .inr t => .inr (t.rename ρ)
  | .cases a b s l r => .cases (ρ.ty a) (ρ.ty b) (s.rename ρ) (l.rename ρ) (r.rename ρ)
  | .counter q x e => .counter q (ρ.ix x) (e.rename ρ)
  | .unpack q b p k => .unpack q ((ρ.under .index).ty b) (p.rename ρ) (k.rename ρ)
  | .cut a t n => .cut (ρ.ty a) (t.rename ρ) (n.rename ρ)
  | .double t => .double (t.rename ρ)
  | .cancel t => .cancel (t.rename ρ)
  | .convert a t => .convert (ρ.ty a) (t.rename ρ)
  | e => e

def Proof.push (k : Kind) (e : Proof) : Proof := e.rename (.insert k)

-- The natural and type argument stacks are independent. At a motive
-- application the formal natural arguments must remain bound as well.
private theorem Renaming.atTy (ρ : Renaming) (b a) :
    instTy ((ρ.under .typeVar).ty b) (ρ.ty a) = ρ.ty (instTy b a) :=
  mixed_square (ν:=ρ .index) (ν':=ρ .index) (μ:=Core.liftIndex (ρ .typeVar))
    (μ':=ρ .typeVar) (κ:=ρ .motive) (σ:=Ix.var) (σ':=Ix.var)
    (τ:=Core.cons a Ty.tvar) (τ':=Core.cons (ρ.ty a) Ty.tvar)
    (fun _ => rfl) (by intro i; cases i <;> rfl) b

private theorem Renaming.arity (ρ : Renaming) {b : Ty} {k} (ok : b.arityOk 0 k) :
    ((ρ.under .motive).ty b).arityOk 0 k :=
  arity_rename (κ:=Core.liftIndex (ρ .motive)) ok
    (by intro i; cases i <;> simp [Core.liftIndex]) _ _

private theorem Renaming.atMotive (ρ : Renaming) {b : Ty} {k} (ok : b.arityOk 0 k) (p) :
    instMotive ((ρ.under .motive).ty b)
      (renAll (liftMany k (ρ .index)) (ρ .typeVar) (ρ .motive) p) =
    ρ.ty (instMotive b p) := by
  let lifted := fun n => renAll (liftMany n (ρ .index)) (ρ .typeVar) (ρ .motive) p
  unfold instMotive
  calc
    _ = motives (Core.cons lifted motiveId) ((ρ.under .motive).ty b) := by
      apply Scope.motives_congr_at (ρ.arity ok)
      rintro (_|i) n hit
      · rw [hit rfl]; rfl
      · rfl
    _ = _ := by
      apply motives_square (κ:=Core.liftIndex (ρ .motive))
      rintro (_|i) n
      · rfl
      · simp only [Core.liftIndex,Core.cons,motiveId,renAll,boundIndices_rename]

private theorem Renaming.truth (ρ : Renaming) (a) :
    truth (renAll (ρ .index) (ρ .typeVar) (ρ .motive) a) = truth a := by
  have closed (x : Ix) : ground (replace (Ix.var ∘ ρ .index) x) = ground x := by
    induction x <;> simp_all [ground,replace]
  cases a with
  | lt | ne => simp [renAll,Index.truth,closed]
  | neg a => simp only [renAll,Index.truth,Renaming.truth ρ a]
  | both a b => simp only [renAll,Index.truth,Renaming.truth ρ a,Renaming.truth ρ b]
  | _ => rfl
termination_by structural a

private def Preserves (ρ : Renaming) (Γ Δ : List Ty) :=
  ∀ i a, Γ[i]? = some a → Δ[ρ .proof i]? = some (ρ.ty a)

private theorem Preserves.bind {ρ Γ Δ} (ctx : Preserves ρ Γ Δ) (a) :
    Preserves (ρ.under .proof) (a::Γ) (ρ.ty a::Δ) := by
  rintro (_|i) b hit
  · cases hit; rfl
  · exact ctx i b hit

private theorem Preserves.shift {ρ Γ Δ} (ctx : Preserves ρ Γ Δ) {k : Kind} (h : k ≠ .proof) :
    Preserves (ρ.under k) (Γ.map (Renaming.insert k).ty) (Δ.map (Renaming.insert k).ty) := by
  intro i a hit
  rw [List.getElem?_map] at hit ⊢
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hit
  have proof : ρ.under k .proof = ρ .proof := by simp [Renaming.under,Ne.symm h]
  rw [proof,ctx i b hb]
  simp only [Option.map_some,Renaming.ty,renAll_comp]
  cases k <;> rfl

theorem Proof.rename_checked {Γ Δ a} {e : Proof} (ρ : Renaming)
    (ctx : ∀ i a, Γ[i]? = some a → Δ[ρ .proof i]? = some (ρ.ty a))
    (ok : check Γ a e) : check Δ (ρ.ty a) (e.rename ρ) := by
  revert ok
  change Preserves ρ Γ Δ at ctx
  intro ok
  induction e generalizing Γ Δ ρ a with
  | localVar i => exact decide_eq_true (ctx i a (of_decide_eq_true ok))
  | base => cases a <;> simp [check] at ok; exact ok
  | natural =>
    obtain rfl := of_decide_eq_true ok
    exact decide_eq_true rfl
  | decide =>
    change arithmetic (ρ.ty a)
    rwa [arithmetic,Renaming.ty,ρ.truth]
  | lam q _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨rfl,body⟩ := ok
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih _ (ctx.bind _) body⟩
  | intro _ _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨rfl,body⟩ := ok
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true rfl,ih _ (ctx.shift (k:=.index) (by decide)) body⟩
  | introTy _ ih =>
    cases a <;> simp [check] at ok
    exact ih _ (ctx.shift (k:=.typeVar) (by decide)) ok
  | introMotive _ ih =>
    cases a <;> simp [check] at ok
    exact ih _ (ctx.shift (k:=.motive) (by decide)) ok
  | app _ _ _ _ l r =>
    obtain ⟨fn,arg⟩ := Bool.and_eq_true_iff.mp ok
    have fn' := l ρ ctx fn
    rw [Renaming.ty,ren_arrow] at fn'
    exact Bool.and_eq_true_iff.mpr ⟨fn',r ρ ctx arg⟩
  | atNat _ b _ x ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,fn⟩ := ok
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,ih ρ ctx fn⟩
    exact ((congrArg normal (inst_rename (ρ .index) (ρ .typeVar) (ρ .motive) b x)).trans
      (normal_renAll ..)).symm
  | atTy b t _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,fn⟩ := ok
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,ih ρ ctx fn⟩
    exact ((congrArg normal (ρ.atTy b t)).trans (normal_renAll ..)).symm
  | atMotive _ _ p _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,arity⟩,fn⟩ := ok
    refine Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,ρ.arity arity⟩,ih ρ ctx fn⟩
    exact ((congrArg normal (ρ.atMotive arity p)).trans (normal_renAll ..)).symm
  | pair _ _ l r =>
    cases a <;> simp [check] at ok
    exact Bool.and_eq_true_iff.mpr ⟨l ρ ctx ok.1,r ρ ctx ok.2⟩
  | fst _ _ ih | snd _ _ ih | cancel _ ih =>
    rw [check] at ok
    exact ih ρ ctx ok
  | inl _ ih | inr _ ih | double _ ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    exact ih ρ ctx ok
  | cases _ _ _ _ _ s l r =>
    simp only [check,Bool.and_eq_true] at ok
    have left := l ρ ctx ok.1.2
    have right := r ρ ctx ok.2
    rw [Renaming.ty,ren_arrow] at left right
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨s ρ ctx ok.1.1,left⟩,right⟩
  | counter _ x _ ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    obtain ⟨grade,ok⟩ := Bool.and_eq_true_iff.mp ok
    have below := ih ρ ctx ok
    rw [Renaming.ty,renAll,← inst_rename] at below
    exact Bool.and_eq_true_iff.mpr ⟨grade,below⟩
  | cut _ _ _ l r =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,hl⟩,hr⟩ := ok
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true rfl,l ρ ctx hl⟩,r ρ ctx hr⟩
  | unpack _ _ _ _ l r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    have below := r ρ ctx y
    refine Bool.and_eq_true_iff.mpr ⟨l ρ ctx x,?_⟩
    simp only [Renaming.ty,renAll,weaken,ren,renAll_comp] at below ⊢
    exact below
  | convert _ _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [Proof.rename,check,Bool.and_eq_true,decide_eq_true_eq,Renaming.ty,
      normal_renAll,ok.1,true_and]
    exact ih ρ ctx ok.2

#print axioms Proof.rename_checked

-- A scoped annotation is invariant under shifting the free slots.
-- Commuting with this operation suffices for weakening, including under
-- the telescope of natural arguments abstracted by a motive.
private def Within (r : Nat → Nat) (n n' : Nat) :=
  Scope.raise n' ∘ r = r ∘ Scope.raise n

private theorem Within.many {r n n'} (h : Within r n n') (k) :
    Within (liftMany k r) (n+k) (n'+k) := by
  unfold Within
  rw [Scope.raise_add,Scope.raise_add,liftMany_comp,liftMany_comp,h]

private theorem renamedTy {ν τ κ m u n m' u' n'} {a : Ty}
    (mot : Within κ m m') (type : Within τ u u') (idx : Within ν n n')
    (ok : a.fitsIn m u n) :
    (renAll ν τ κ a).fitsIn m' u' n' := by
  apply (Scope.ty_scope ..).mpr
  rw [renAll_comp,idx,type,mot,← renAll_comp,(Scope.ty_scope ..).mp ok]

private theorem renamedIx {ν n n'} {x : Ix} (idx : Within ν n n') (ok : x.fits n) :
    (replace (Ix.var ∘ ν) x).fits n' := by
  apply (Scope.ix_scope ..).mpr
  have comp (r s) : replace (Ix.var ∘ r) (replace (Ix.var ∘ s) x) =
      replace (Ix.var ∘ (r ∘ s)) x := replace_comp _ _ _
  rw [comp,idx,← comp,(Scope.ix_scope ..).mp ok]

private theorem Proof.rename_fits {m u n m' u' n'} {e : Proof} (ρ : Renaming)
    (mot : Within (ρ .motive) m m') (ty : Within (ρ .typeVar) u u')
    (idx : Within (ρ .index) n n') (fit : e.fitsIn m u n) :
    (e.rename ρ).fitsIn m' u' n' := by
  induction e generalizing ρ m u n m' u' n' with
  | localVar | base | decide => rfl
  | natural => exact renamedIx idx fit
  | lam _ _ ih => exact ih (ρ.under .proof) mot ty idx fit
  | intro _ _ ih => exact ih (ρ.under .index) mot ty (idx.many 1) fit
  | introTy _ ih => exact ih (ρ.under .typeVar) mot (ty.many 1) idx fit
  | introMotive _ ih => exact ih (ρ.under .motive) (mot.many 1) ty idx fit
  | app _ _ _ _ l r | cut _ _ _ l r =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨⟨renamedTy mot ty idx fit.1.1,l ρ mot ty idx fit.1.2⟩,r ρ mot ty idx fit.2⟩
  | atNat _ _ _ _ ih =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨⟨renamedTy mot ty (idx.many 1) fit.1.1,ih ρ mot ty idx fit.1.2⟩,renamedIx idx fit.2⟩
  | atTy _ _ _ ih =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨⟨renamedTy mot (ty.many 1) idx fit.1.1,renamedTy mot ty idx fit.1.2⟩,ih ρ mot ty idx fit.2⟩
  | atMotive k _ _ _ ih =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨⟨renamedTy (mot.many 1) ty idx fit.1.1,renamedTy mot ty (idx.many k) fit.1.2⟩,
      ih ρ mot ty idx fit.2⟩
  | pair _ _ l r =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨l ρ mot ty idx fit.1,r ρ mot ty idx fit.2⟩
  | fst _ _ ih | snd _ _ ih | convert _ _ ih =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨renamedTy mot ty idx fit.1,ih ρ mot ty idx fit.2⟩
  | inl _ ih | inr _ ih | double _ ih | cancel _ ih => exact ih ρ mot ty idx fit
  | cases _ _ _ _ _ s l r =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨⟨⟨⟨renamedTy mot ty idx fit.1.1.1.1,renamedTy mot ty idx fit.1.1.1.2⟩,
      s ρ mot ty idx fit.1.1.2⟩,l ρ mot ty idx fit.1.2⟩,r ρ mot ty idx fit.2⟩
  | counter _ _ _ ih =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨renamedIx idx fit.1,ih ρ mot ty idx fit.2⟩
  | unpack _ _ _ _ l r =>
    simp only [Proof.rename,fitsIn,Bool.and_eq_true] at fit ⊢
    exact ⟨⟨renamedTy mot ty (idx.many 1) fit.1.1,l ρ mot ty idx fit.1.2⟩,r ρ mot ty idx fit.2⟩

theorem Proof.push_fits {m u n} {e : Proof} (k : Kind) (fit : e.fitsIn m u n) :
    (e.push k).fitsIn (if k = .motive then m+1 else m)
      (if k = .typeVar then u+1 else u) (if k = .index then n+1 else n) := by
  exact rename_fits (.insert k) (by cases k <;> rfl) (by cases k <;> rfl)
    (by cases k <;> rfl) fit

#print axioms Proof.push_fits

end No.Index
