import ChildIndex
import IndexSupply

/- Raw substitution counts every binder. The typed substitution counts
   only natural binders, and leaves proof positions at the same rank. -/
namespace No.EventText.MixedReduct
open Index IndexEvents

private theorem outer_hit (before ks : Roles) (i : Nat) :
    (before ++ ks)[i + before.length]? = ks[i]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]

private theorem outer_rank (before ks : Roles) (i : Nat) (k : Kind) :
    ((before ++ ks).take (i + before.length)).count k =
    (ks.take i).count k + before.count k := by
  rw [List.take_append, Nat.add_sub_cancel, List.take_of_length_le (by omega),
    List.count_append, Nat.add_comm]

private theorem outer_lift (n i σ) :
    liftSub n σ (i + n) = replace (Ix.var ∘ (· + n)) (σ i) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,liftSub]
    change σ i = replace Ix.var (σ i)
    symm
    generalize σ i = x
    induction x <;> simp_all [replace]
  | succ n ih =>
    rw [← Nat.add_assoc,liftSub,lift,ih,shift,replace_comp]
    rfl

private theorem quote_shift {ks : Roles} {x u} (arg : readIx ks x = some u)
    (before : Roles) :
    ∃ w, Eliminators.lift before.length 0 (indexRaw x) = indexRaw w ∧
      readIx (before ++ ks) w = some (replace (Ix.var ∘ (· + before.count .index)) u) := by
  induction x generalizing u with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at arg
    obtain ⟨hit,rfl⟩ := arg
    refine ⟨.var (i+before.length), by simp [indexRaw,Eliminators.lift], ?_⟩
    simp [readIx,guard,outer_hit,outer_rank,hit,replace]
  | lit n => cases arg; exact ⟨.lit n,rfl,rfl⟩
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [readIx,Option.bind_eq_some_iff] at arg
    obtain ⟨_,l,_,r,rfl⟩ := arg
    obtain ⟨a,la,ra⟩ := ih l
    obtain ⟨b,lb,rb⟩ := ik r
    simp only [indexRaw,Eliminators.lift,la,lb]
    first | refine ⟨.add a b, rfl, ?_⟩ | refine ⟨.mul a b, rfl, ?_⟩
    simp [readIx,ra,rb,replace]

private theorem beyond (x : Ix) (n j : Nat) :
    Eliminators.instantiate [indexRaw x] n (.var (j+1+n)) = .var (j+n) := by
  simp [Eliminators.instantiate,Eliminators.read,Eliminators.lift,show ¬j+1+n < n by omega]

private theorem rank_below {ks : Roles} {i role} (hit : ks[i]? = some role) :
    (ks.take i).count role < ks.count role := by
  induction i generalizing ks with
  | zero =>
    cases ks with
    | nil => contradiction
    | cons k ks => simp at hit; subst k; simp
  | succ i ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      have bound := ih (ks := ks) hit
      simp only [List.take_succ_cons,List.count_cons]
      omega

-- Removing one role preserves the rank of every other role.
private theorem other_slot {ks : Roles} {drop keep : Kind} (ne : drop ≠ keep) (x : Ix) (before : Roles) {i : Nat}
    (hit : (before ++ drop :: ks)[i]? = some keep) :
    ∃ j, Eliminators.instantiate [indexRaw x] before.length (.var i) = .var j ∧
      (before ++ ks)[j]? = some keep ∧
      ((before ++ ks).take j).count keep = ((before ++ drop :: ks).take i).count keep := by
  by_cases local' : i < before.length
  · refine ⟨i,by simp [Eliminators.instantiate,local'],?_,?_⟩
    · simpa [List.getElem?_append_left local'] using hit
    · simp only [List.take_append_of_le_length (Nat.le_of_lt local')]
  obtain ⟨j,rfl⟩ : ∃ j, i = j + before.length := ⟨i-before.length,by omega⟩
  rw [outer_hit] at hit
  cases j with
  | zero => simp [ne] at hit
  | succ j =>
    refine ⟨j+before.length,beyond x _ _,?_,?_⟩
    · rw [outer_hit]; exact hit
    · simp [outer_rank,ne]

theorem reindex_slot {ks : Roles} (x : Ix) (before : Roles) {i : Nat}
    (hit : (before ++ .index :: ks)[i]? = some .proof) :
    ∃ j, Eliminators.instantiate [indexRaw x] before.length (.var i) = .var j ∧
      (before ++ ks)[j]? = some .proof ∧
      ((before ++ ks).take j).count .proof = ((before ++ .index :: ks).take i).count .proof :=
  other_slot (by decide) x before hit

theorem reindex_raw {ks : Roles} {x u : Ix} (arg : readIx ks x = some u)
    (before : Roles) {t v} (read : readIx (before ++ .index :: ks) t = some v) :
    ∃ w, Eliminators.instantiate [indexRaw x] before.length (indexRaw t) = indexRaw w ∧
      readIx (before ++ ks) w =
        some (replace (liftSub (before.count .index) (Core.cons u Ix.var)) v) := by
  induction t generalizing v with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    obtain ⟨hit,rfl⟩ := read
    by_cases local' : i < before.length
    · rw [List.getElem?_append_left local'] at hit
      have bound := rank_below hit
      refine ⟨.var i,by simp [indexRaw,Eliminators.instantiate,local'],?_⟩
      rw [List.take_append_of_le_length (Nat.le_of_lt local'), replace, liftSub_lt _ bound]
      simp [readIx,guard,List.getElem?_append_left local',hit,List.take_append_of_le_length (Nat.le_of_lt local')]
    obtain ⟨j,rfl⟩ : ∃ j, i = j + before.length := ⟨i-before.length,by omega⟩
    rw [outer_hit] at hit
    rw [outer_rank,replace,outer_lift]
    cases j with
    | zero =>
      simpa [indexRaw,Eliminators.instantiate,Eliminators.read,Core.cons] using quote_shift arg before
    | succ j =>
      refine ⟨.var (j+before.length),beyond x _ _,?_⟩
      simp [readIx,guard,outer_hit,outer_rank,show ks[j]? = some .index from hit,Core.cons,replace]
  | lit n => cases read; exact ⟨.lit n,rfl,rfl⟩
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [readIx,Option.bind_eq_some_iff] at read
    obtain ⟨_,l,_,r,rfl⟩ := read
    obtain ⟨a,la,ra⟩ := ih l
    obtain ⟨b,lb,rb⟩ := ik r
    simp only [indexRaw,Eliminators.instantiate,la,lb]
    first | refine ⟨.add a b, rfl, ?_⟩ | refine ⟨.mul a b, rfl, ?_⟩
    simp [readIx,ra,rb,replace]

#print axioms reindex_raw
#print axioms reindex_slot
end No.EventText.MixedReduct

/- Read back indexed evidence against raw syntax at erasure. Keep the
   role of every binder and the written natural operands. Terms have
   already been checked at their types before forgetting the payload
   of a type or motive argument. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

inductive View : Roles → Raw → Proof → Prop where
  | localVar : ks[i]? = some .proof →
      View ks (.var i) (.localVar ((ks.take i).count .proof))
  | global : View ks (.atom (objectKey i)) (.localVar (ks.count .proof+i))
  | natural : readIx ks x = some u → View ks (indexRaw x) (.natural u)
  | lam : View (.proof::ks) x e → View ks (.lam x) (.lam q e)
  | intro : View (.index::ks) x e → View ks (.lam x) (.intro q e)
  | introTy : View (.typeVar::ks) x e → View ks (.lam x) (.introTy e)
  | introMotive : View (.motive::ks) x e → View ks (.lam x) (.introMotive e)
  | app : View ks f e → View ks x v → View ks (.app f x) (.app q a e v)
  | atNat : View ks f e → readIx ks x = some u → (u = v ∨ q = .zero ∧ u.normal = v.normal) →
      View ks (.app f (indexRaw x)) (.atNat q b e v)
  | atTy : View ks f e → View ks (.app f x) (.atTy b a e)
  | atMotive : View ks f e → View ks (.app f x) (.atMotive k b p e)
  | pair : View ks x t → View ks y u → View ks (.pair x y) (.pair t u)
  | fst : View ks x t → View ks (.proj true x) (.fst b t)
  | snd : View ks x t → View ks (.proj false x) (.snd a t)
  | inl : View ks x t → View ks (.inj true x) (.inl t)
  | inr : View ks x t → View ks (.inj false x) (.inr t)
  | cases : View ks s e → View ks l x → View ks r y →
      View ks (.cases s l r) (.cases a b e x y)
  | convert : View ks x e → View ks x (.convert a e)

private theorem source_view {h dag g ks i e n x} (graph : readGraph h dag = some g)
    (src : IndexEvents.Reads g ks i e) (raw : g.expand n i = some x) : View ks x e := by
  induction src generalizing n x
  case natural arg =>
    obtain ⟨_,rfl,read⟩ := argument_read graph raw arg
    exact .natural read
  all_goals cases n <;> try contradiction
  all_goals simp_all only [Graph.expand,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq]
  case var.succ hit n => cases raw; exact .localVar hit
  case global.succ => cases raw; exact .global
  case lam.succ ih n | intro.succ ih n | introTy.succ ih n | introMotive.succ ih n |
       fst.succ ih n | snd.succ ih n | inl.succ ih n | inr.succ ih n =>
    obtain ⟨_,part,rfl⟩ := raw
    first | exact .lam (ih part) | exact .intro (ih part) | exact .introTy (ih part)
          | exact .introMotive (ih part) | exact .fst (ih part) | exact .snd (ih part)
          | exact .inl (ih part) | exact .inr (ih part)
  case pair.succ l r n | app.succ l r n =>
    obtain ⟨_,a,_,b,rfl⟩ := raw
    first | exact .pair (l a) (r b) | exact .app (l a) (r b)
  case atNat.succ arg ih n =>
    obtain ⟨_,f,_,exp,rfl⟩ := raw
    obtain ⟨_,rfl,read⟩ := argument_read graph exp arg
    exact .atNat (ih f) read (.inl rfl)
  case atTy.succ ih n | atMotive.succ ih n =>
    obtain ⟨_,f,_,_,rfl⟩ := raw
    first | exact .atTy (ih f) | exact .atMotive (ih f)
  case cases.succ s l r n =>
    obtain ⟨_,a,_,b,_,c,rfl⟩ := raw
    exact .cases (s a) (l b) (r c)

theorem Evidence.view {h dag g ks x e allow} (graph : readGraph h dag = some g)
    (rep : Evidence g ks x e allow) : View ks x e := by
  induction rep with
  | source raw src => exact source_view graph src raw
  | cases _ _ _ s l r => exact .cases s l r
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | app _ _ l r => exact .app l r
  | derived _ read ih => exact .atNat ih read (.inr ⟨rfl,(Ix.normal_idem _).symm⟩)
  | atNat _ raw arg ih =>
    obtain ⟨_,rfl,read⟩ := argument_read graph raw arg
    exact .atNat ih read (.inl rfl)
  | atTy _ _ _ ih => exact .atTy ih
  | atMotive _ _ _ _ ih => exact .atMotive ih
  | lam _ ih => exact .lam ih
  | intro _ ih => exact .intro ih
  | introTy _ ih => exact .introTy ih
  | introMotive _ ih => exact .introMotive ih

private theorem View.adjust {ks f e} (h : View ks f e) (σ b a) :
    View ks f (Proof.adjust σ b a e) := by
  unfold Proof.adjust
  split
  · exact h
  · exact .convert h

-- A derived argument may already have been normalized by an induction
-- step. Only a grade-zero argument can use this weaker comparison.
private theorem operand {q : Kernel.Grade} {u v : Ix}
    (ok : u = v ∨ q = .zero ∧ u.normal = v.normal) (σ) :
    replace σ u = replace σ v ∨ q = .zero ∧ (replace σ u).normal = (replace σ v).normal := by
  rcases ok with rfl | ⟨erased,eq⟩
  · exact .inl rfl
  refine .inr ⟨erased,?_⟩
  have same : ∀ i, (σ i).normal = (σ i).normal := fun _ => rfl
  rw [← Ix.replace_normal same u,eq,Ix.replace_normal same v]

-- The raw cutoff counts the full prefix. The index substitution lifts
-- once for each intervening natural, independently of its grade.
private theorem View.subst_under {ks x u b e rs}
    (arg : readIx ks x = some u) (body : View rs b e)
    (before : Roles) (split : rs = before ++ .index :: ks) :
    View (before ++ ks) (Eliminators.instantiate [indexRaw x] before.length b)
      (e.reindex (liftSub (before.count .index) (Core.cons u Ix.var))) := by
  induction body generalizing before <;> subst_vars
  case localVar hit =>
    obtain ⟨j,raw,slot,rank⟩ := reindex_slot x before hit
    rw [raw,← rank]
    exact .localVar slot
  case global =>
    simp [Eliminators.instantiate,Proof.reindex]
    rw [← List.count_append]
    exact .global
  case natural read =>
    obtain ⟨_,raw,slot⟩ := reindex_raw arg before read
    rw [raw,Proof.reindex]
    exact .natural slot
  all_goals simp only [Eliminators.instantiate,Proof.reindex]
  case lam ih =>
    apply View.lam
    simpa using ih (.proof::before) rfl
  case intro ih =>
    apply View.intro
    simpa [liftSub] using ih (.index::before) rfl
  case introTy ih =>
    apply View.introTy
    simpa using ih (.typeVar::before) rfl
  case introMotive ih =>
    apply View.introMotive
    simpa using ih (.motive::before) rfl
  case atNat eq _ read ih =>
    obtain ⟨_,raw,slot⟩ := reindex_raw arg before read
    rw [raw]
    apply View.adjust
    exact .atNat (ih before rfl) slot (operand eq _)
  case atTy ih => apply View.adjust; exact .atTy (ih before rfl)
  case atMotive ih => apply View.adjust; exact .atMotive (ih before rfl)
  case app l r => exact .app (l before rfl) (r before rfl)
  case pair l r => exact .pair (l before rfl) (r before rfl)
  case fst ih => exact .fst (ih before rfl)
  case snd ih => exact .snd (ih before rfl)
  case inl ih => exact .inl (ih before rfl)
  case inr ih => exact .inr (ih before rfl)
  case cases s l r => exact .cases (s before rfl) (l before rfl) (r before rfl)
  case convert ih => exact .convert (ih before rfl)

theorem View.subst {ks x u b e} (arg : readIx ks x = some u)
    (body : View (.index::ks) b e) :
    View ks (Eliminators.instantiate [indexRaw x] 0 b) (e.reindex (Core.cons u Ix.var)) :=
  body.subst_under arg [] rfl

-- The operand is inserted in an object position. Existing natural
-- expressions only lose a raw slot and retain all their natural ranks.
private theorem supply_raw {ks : Roles} (x : Ix) (before : Roles) {t v}
    (read : readIx (before ++ .proof :: ks) t = some v) :
    ∃ w, Eliminators.instantiate [indexRaw x] before.length (indexRaw t) = indexRaw w ∧
      readIx (before ++ ks) w = some v := by
  induction t generalizing v with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    obtain ⟨hit,rfl⟩ := read
    obtain ⟨j,moved,valid,rank⟩ := other_slot (by decide) x before hit
    exact ⟨.var j,moved,by simp [readIx,guard,valid,rank]⟩
  | lit n => cases read; exact ⟨.lit n,rfl,rfl⟩
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [readIx,Option.bind_eq_some_iff] at read
    obtain ⟨_,l,_,r,rfl⟩ := read
    obtain ⟨a,la,ra⟩ := ih l
    obtain ⟨b,lb,rb⟩ := ik r
    simp only [indexRaw,Eliminators.instantiate,la,lb]
    first | refine ⟨.add a b, rfl, ?_⟩ | refine ⟨.mul a b, rfl, ?_⟩
    simp [readIx,ra,rb]

private def inserted (ks : Roles) (u : Ix) :=
  liftSub (ks.count .index) (Core.cons u Ix.var) (ks.count .index)

private theorem supply_slot {ks x u i} (arg : readIx ks x = some u) (before : Roles)
    (hit : (before ++ .proof :: ks)[i]? = some .proof) :
    View (before ++ ks) (Eliminators.instantiate [indexRaw x] before.length (.var i))
      ((Proof.localVar (((before ++ .proof :: ks).take i).count .proof)).supply
        (before.count .proof) (inserted before u)) := by
  by_cases young : i < before.length
  · rw [List.getElem?_append_left young] at hit
    have short := rank_below hit
    rw [List.take_append_of_le_length (Nat.le_of_lt young),Proof.supply,
        if_neg (by omega),if_pos short,Eliminators.instantiate,if_pos young]
    have kept : (before ++ ks)[i]? = some .proof := by
      rw [List.getElem?_append_left young,hit]
    simpa only [List.take_append_of_le_length (Nat.le_of_lt young)] using View.localVar kept
  obtain ⟨j,rfl⟩ : ∃ j, i = j + before.length := ⟨i-before.length,by omega⟩
  rw [outer_hit] at hit
  rw [outer_rank,Proof.supply]
  cases j with
  | zero =>
    obtain ⟨w,moved,read⟩ := quote_shift arg before
    have edge := outer_lift (before.count .index) 0 (Core.cons u Ix.var)
    rw [Nat.zero_add] at edge
    simpa [Eliminators.instantiate,Eliminators.read,moved,inserted,edge,Core.cons]
      using View.natural read
  | succ j =>
    rw [beyond,List.take_succ_cons,List.count_cons_self,if_neg (by omega),
      if_neg (by omega)]
    have kept : (before ++ ks)[j+before.length]? = some .proof := by
      rw [outer_hit]; exact hit
    have valid := View.localVar kept
    rw [outer_rank] at valid
    rw [show (ks.take j).count .proof + 1 + before.count .proof - 1 =
          (ks.take j).count .proof + before.count .proof by omega]
    exact valid

private theorem View.supply_under {ks x u b e rs}
    (arg : readIx ks x = some u) (body : View rs b e)
    (before : Roles) (split : rs = before ++ .proof :: ks) :
    View (before ++ ks) (Eliminators.instantiate [indexRaw x] before.length b)
      (e.supply (before.count .proof) (inserted before u)) := by
  induction body generalizing before <;> subst_vars
  case localVar hit => exact supply_slot arg before hit
  case global =>
    rename_i i
    simp only [Eliminators.instantiate,Proof.supply,List.count_append,List.count_cons_self]
    rw [if_neg (by omega),if_neg (by omega)]
    have valid := View.global (ks:=before ++ ks) (i:=i)
    rw [show before.count .proof + (ks.count .proof + 1) + i - 1 =
          (before ++ ks).count .proof + i by rw [List.count_append]; omega]
    exact valid
  case natural read =>
    obtain ⟨_,raw,slot⟩ := supply_raw x before read
    rw [raw]
    exact .natural slot
  all_goals simp only [Eliminators.instantiate,Proof.supply]
  case lam ih =>
    apply View.lam
    simpa [inserted] using ih (.proof::before) rfl
  case intro ih =>
    apply View.intro
    simpa [inserted,liftSub,lift] using ih (.index::before) rfl
  case introTy ih =>
    apply View.introTy
    simpa [inserted] using ih (.typeVar::before) rfl
  case introMotive ih =>
    apply View.introMotive
    simpa [inserted] using ih (.motive::before) rfl
  case atNat eq _ read ih =>
    obtain ⟨_,raw,slot⟩ := supply_raw x before read
    rw [raw]
    exact .atNat (ih before rfl) slot eq
  case atTy ih => exact .atTy (ih before rfl)
  case atMotive ih => exact .atMotive (ih before rfl)
  case app l r => exact .app (l before rfl) (r before rfl)
  case pair l r => exact .pair (l before rfl) (r before rfl)
  case fst ih => exact .fst (ih before rfl)
  case snd ih => exact .snd (ih before rfl)
  case inl ih => exact .inl (ih before rfl)
  case inr ih => exact .inr (ih before rfl)
  case cases s l r => exact .cases (s before rfl) (l before rfl) (r before rfl)
  case convert ih => exact .convert (ih before rfl)

theorem View.supply {ks x u b e} (arg : readIx ks x = some u)
    (body : View (.proof::ks) b e) :
    View ks (Eliminators.instantiate [indexRaw x] 0 b) (e.supply 0 u) :=
  body.supply_under arg [] rfl

#print axioms View.supply
#print axioms Evidence.view
#print axioms View.subst

end No.EventText.MixedReduct
