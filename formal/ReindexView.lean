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

private theorem beyond (x : Explicit.Raw) (n j : Nat) :
    Eliminators.instantiate [x] n (.var (j+1+n)) = .var (j+n) := by
  simp [Eliminators.instantiate,Eliminators.read,Eliminators.lift,show ¬j+1+n < n by omega]

theorem rank_below {ks : Roles} {i role} (hit : ks[i]? = some role) :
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
theorem other_slot {ks : Roles} {drop keep : Kind} (ne : drop ≠ keep)
    (x : Explicit.Raw) (before : Roles) {i : Nat}
    (hit : (before ++ drop :: ks)[i]? = some keep) :
    ∃ j, Eliminators.instantiate [x] before.length (.var i) = .var j ∧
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
  other_slot (by decide) (indexRaw x) before hit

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
      refine ⟨.var (j+before.length),beyond (indexRaw x) _ _,?_⟩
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

/- Read back indexed evidence against raw syntax. A checked readback
   retains the graph source of erased arguments. Substitution can
   change the raw terms, so its conclusion forgets only those origins
   and retains the actual roles and natural operands. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

abbrev TypePayload (checked : Option Graph) (ks : Roles) (x : Raw) (a : Ty) :=
  match checked with
  | none => True
  | some g => ∃ n i, g.expand n i = some x ∧ typeArg g ks i = some a

abbrev MotivePayload (checked : Option Graph) (ks : Roles) (x : Raw) (k : Nat) (p : Ty) :=
  match checked with
  | none => True
  | some g => ∃ n i j, g.expand n i = some x ∧ motiveArg g ks j i k = some p

inductive Readback (checked : Option Graph) : Roles → Raw → Proof → Prop where
  | localVar : ks[i]? = some .proof →
      Readback checked ks (.var i) (.localVar ((ks.take i).count .proof))
  | global : Readback checked ks (.atom (objectKey i)) (.localVar (ks.count .proof+i))
  | natural : readIx ks x = some u → Readback checked ks (indexRaw x) (.natural u)
  | lam : Readback checked (.proof::ks) x e → Readback checked ks (.lam x) (.lam q e)
  | intro : Readback checked (.index::ks) x e → Readback checked ks (.lam x) (.intro q e)
  | introTy : Readback checked (.typeVar::ks) x e → Readback checked ks (.lam x) (.introTy e)
  | introMotive : Readback checked (.motive::ks) x e → Readback checked ks (.lam x) (.introMotive e)
  | app : Readback checked ks f e → Readback checked ks x v → Readback checked ks (.app f x) (.app q a e v)
  | atNat : Readback checked ks f e → readIx ks x = some u → (u = v ∨ q = .zero ∧ u.normal = v.normal) →
      Readback checked ks (.app f (indexRaw x)) (.atNat q b e v)
  | atTy : Readback checked ks f e → TypePayload checked ks x a → Readback checked ks (.app f x) (.atTy b a e)
  | atMotive : Readback checked ks f e → MotivePayload checked ks x k p →
      Readback checked ks (.app f x) (.atMotive k b p e)
  | pair : Readback checked ks x t → Readback checked ks y u → Readback checked ks (.pair x y) (.pair t u)
  | fst : Readback checked ks x t → Readback checked ks (.proj true x) (.fst b t)
  | snd : Readback checked ks x t → Readback checked ks (.proj false x) (.snd a t)
  | inl : Readback checked ks x t → Readback checked ks (.inj true x) (.inl t)
  | inr : Readback checked ks x t → Readback checked ks (.inj false x) (.inr t)
  | cases : Readback checked ks s e → Readback checked ks l x → Readback checked ks r y →
      Readback checked ks (.cases s l r) (.cases a b e x y)
  | convert : Readback checked ks x e → Readback checked ks x (.convert a e)

abbrev View := Readback none
abbrev CheckedView (g : Graph) := Readback (some g)

theorem Readback.forget {ks x e c} (v : Readback c ks x e) : View ks x e := by
  induction v with
  | localVar hit => exact .localVar hit
  | global => exact .global
  | natural read => exact .natural read
  | lam _ ih => exact .lam ih
  | intro _ ih => exact .intro ih
  | introTy _ ih => exact .introTy ih
  | introMotive _ ih => exact .introMotive ih
  | app _ _ l r => exact .app l r
  | atNat _ read eq ih => exact .atNat ih read eq
  | atTy _ _ ih => exact .atTy ih trivial
  | atMotive _ _ ih => exact .atMotive ih trivial
  | pair _ _ l r => exact .pair l r
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | cases _ _ _ s l r => exact .cases s l r
  | convert _ ih => exact .convert ih

private theorem source_view {h dag g ks i e n x} (graph : readGraph h dag = some g)
    (src : IndexEvents.Reads g ks i e) (raw : g.expand n i = some x) : CheckedView g ks x e := by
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
  case atTy.succ arg ih n =>
    obtain ⟨_,f,_,operand,rfl⟩ := raw
    exact .atTy (ih f) ⟨n,_,operand,arg⟩
  case atMotive.succ arg ih n =>
    obtain ⟨_,f,_,operand,rfl⟩ := raw
    exact .atMotive (ih f) ⟨n,_,_,operand,arg⟩
  case cases.succ s l r n =>
    obtain ⟨_,a,_,b,_,c,rfl⟩ := raw
    exact .cases (s a) (l b) (r c)

theorem Evidence.checkedView {h dag g ks x e allow} (graph : readGraph h dag = some g)
    (rep : Evidence g ks x e allow) : CheckedView g ks x e := by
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
  | atTy _ raw arg ih => exact .atTy ih ⟨_,_,raw,arg⟩
  | atMotive _ _ raw arg ih => exact .atMotive ih ⟨_,_,_,raw,arg⟩
  | lam _ ih => exact .lam ih
  | intro _ ih => exact .intro ih
  | introTy _ ih => exact .introTy ih
  | introMotive _ ih => exact .introMotive ih

theorem Evidence.view {h dag g ks x e allow} (graph : readGraph h dag = some g)
    (rep : Evidence g ks x e allow) : View ks x e :=
  (rep.checkedView graph).forget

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
    apply Readback.lam
    simpa using ih (.proof::before) rfl
  case intro ih =>
    apply Readback.intro
    simpa [liftSub] using ih (.index::before) rfl
  case introTy ih =>
    apply Readback.introTy
    simpa using ih (.typeVar::before) rfl
  case introMotive ih =>
    apply Readback.introMotive
    simpa using ih (.motive::before) rfl
  case atNat eq _ read ih =>
    obtain ⟨_,raw,slot⟩ := reindex_raw arg before read
    rw [raw]
    apply View.adjust
    exact .atNat (ih before rfl) slot (operand eq _)
  case atTy ih => apply View.adjust; exact .atTy (ih before rfl) trivial
  case atMotive ih => apply View.adjust; exact .atMotive (ih before rfl) trivial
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

-- Raw lifting moves every outer slot. In each typed coordinate it
-- skips the binders of that kind and moves just the inserted role.
private def insertAt (before : Roles) (k : Kind) : Renaming :=
  fun j i => if j = k ∧ before.count j ≤ i then i+1 else i

private theorem insert_zero (k : Kind) : insertAt [] k = Renaming.insert k := by
  funext j i
  by_cases same : j = k <;> simp [insertAt, Renaming.insert, same]

private theorem insert_cons (before : Roles) (k j : Kind) :
    insertAt (j::before) k = (insertAt before k).under j := by
  funext r i
  by_cases same : r = j
  · subst r
    cases i <;> simp [insertAt, Renaming.under, Core.liftIndex]
    split <;> rfl
  · simp [insertAt, Renaming.under, same, Ne.symm same]

private theorem inserted_slot {ks : Roles} {i : Nat} {role : Kind}
    (before : Roles) (k : Kind) (hit : (before ++ ks)[i]? = some role) :
    ∃ j, Eliminators.lift 1 before.length (.var i) = .var j ∧
      (before ++ k::ks)[j]? = some role ∧
      ((before ++ k::ks).take j).count role =
        insertAt before k role (((before ++ ks).take i).count role) := by
  by_cases young : i < before.length
  · rw [List.getElem?_append_left young] at hit
    have short := rank_below hit
    refine ⟨i, by simp [Eliminators.lift, young], ?_, ?_⟩
    · rw [List.getElem?_append_left young, hit]
    · simp [List.take_append_of_le_length (Nat.le_of_lt young), insertAt, Nat.not_le_of_gt short]
  obtain ⟨j,rfl⟩ : ∃ j, i = j + before.length := ⟨i-before.length, by omega⟩
  rw [outer_hit] at hit
  refine ⟨j+1+before.length, ?_, ?_, ?_⟩
  · rw [Eliminators.lift, if_neg young]
    exact congrArg Raw.var (by omega)
  · rw [outer_hit]; exact hit
  · rw [outer_rank, outer_rank, List.take_succ_cons]
    by_cases same : role = k
    · subst role; simp [insertAt]; omega
    · simp [insertAt, same, Ne.symm same]

private theorem inserted_ix {ks : Roles} {x u} (before : Roles) (k : Kind)
    (read : readIx (before ++ ks) x = some u) :
    ∃ w, Eliminators.lift 1 before.length (indexRaw x) = indexRaw w ∧
      readIx (before ++ k::ks) w = some ((insertAt before k).ix u) := by
  induction x generalizing u with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    obtain ⟨hit,rfl⟩ := read
    obtain ⟨j,moved,ok,rank⟩ := inserted_slot before k hit
    exact ⟨.var j,moved,by simp [readIx,guard,ok,rank,Renaming.ix,replace]⟩
  | lit n => cases read; exact ⟨.lit n,rfl,rfl⟩
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [readIx,Option.bind_eq_some_iff] at read
    obtain ⟨_,l,_,r,rfl⟩ := read
    obtain ⟨a,la,ra⟩ := ih l
    obtain ⟨b,lb,rb⟩ := ik r
    simp only [indexRaw,Eliminators.lift,la,lb]
    first | refine ⟨.add a b, rfl, ?_⟩ | refine ⟨.mul a b, rfl, ?_⟩
    simp [readIx,ra,rb,Renaming.ix,replace]

private theorem View.push_under {ks b e rs}
    (body : View rs b e) (k : Kind) (before : Roles) (split : rs = before ++ ks) :
    View (before ++ k::ks) (Eliminators.lift 1 before.length b)
      (e.rename (insertAt before k)) := by
  induction body generalizing before <;> subst_vars
  case localVar hit =>
    obtain ⟨j,raw,ok,rank⟩ := inserted_slot before k hit
    rw [raw,Proof.rename,← rank]
    exact .localVar ok
  case global =>
    rename_i i
    have rank : insertAt before k .proof ((before ++ ks).count .proof + i) =
        (before ++ k::ks).count .proof + i := by
      by_cases same : k = .proof
      · subst k; simp [insertAt]; split <;> omega
      · simp [insertAt, same, Ne.symm same]
    rw [Proof.rename,rank]
    exact .global
  case natural read =>
    obtain ⟨_,raw,slot⟩ := inserted_ix before k read
    rw [raw, Proof.rename]
    exact .natural slot
  all_goals simp only [Eliminators.lift,Proof.rename]
  case lam ih =>
    apply Readback.lam
    simpa only [List.cons_append,List.length_cons,insert_cons] using ih (.proof::before) rfl
  case intro ih =>
    apply Readback.intro
    simpa only [List.cons_append,List.length_cons,insert_cons] using ih (.index::before) rfl
  case introTy ih =>
    apply Readback.introTy
    simpa only [List.cons_append,List.length_cons,insert_cons] using ih (.typeVar::before) rfl
  case introMotive ih =>
    apply Readback.introMotive
    simpa only [List.cons_append,List.length_cons,insert_cons] using ih (.motive::before) rfl
  case atNat eq _ read ih =>
    obtain ⟨_,raw,slot⟩ := inserted_ix before k read
    rw [raw]
    exact .atNat (ih before rfl) slot (operand eq _)
  case atTy ih => exact .atTy (ih before rfl) trivial
  case atMotive ih => exact .atMotive (ih before rfl) trivial
  case app l r => exact .app (l before rfl) (r before rfl)
  case pair l r => exact .pair (l before rfl) (r before rfl)
  case fst ih => exact .fst (ih before rfl)
  case snd ih => exact .snd (ih before rfl)
  case inl ih => exact .inl (ih before rfl)
  case inr ih => exact .inr (ih before rfl)
  case cases s l r => exact .cases (s before rfl) (l before rfl) (r before rfl)
  case convert ih => exact .convert (ih before rfl)

theorem View.push {ks x u} (arg : View ks x u) (k : Kind) :
    View (k::ks) (Eliminators.lift 1 0 x) (u.push k) := by
  simpa only [insert_zero, Proof.push] using arg.push_under (ks:=ks) k [] rfl

private theorem View.cross {ks before : Roles} {x u}
    (arg : View (before ++ ks) (Eliminators.lift before.length 0 x) u) (k : Kind) :
    View ((k::before) ++ ks) (Eliminators.lift (k::before).length 0 x) (u.push k) := by
  have step := arg.push k
  rw [Eliminators.lift_comp x 1 before.length 0 0 (Nat.zero_le _)] at step
  exact step

-- Removing a binder of any other role shifts raw positions while
-- preserving every natural rank, including those in arithmetic trees.
theorem other_index {ks : Roles} {drop : Kind} (ne : drop ≠ .index)
    (x : Raw) (before : Roles) {t v}
    (read : readIx (before ++ drop :: ks) t = some v) :
    ∃ w, Eliminators.instantiate [x] before.length (indexRaw t) = indexRaw w ∧
      readIx (before ++ ks) w = some v := by
  induction t generalizing v with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    obtain ⟨hit,rfl⟩ := read
    obtain ⟨j,moved,valid,rank⟩ := other_slot ne x before hit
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

private theorem supply_slot {ks : Roles} {x u i} (before : Roles)
    (arg : View (before ++ ks) (Eliminators.lift before.length 0 x) u)
    (hit : (before ++ .proof :: ks)[i]? = some .proof) :
    View (before ++ ks) (Eliminators.instantiate [x] before.length (.var i))
      ((Proof.localVar (((before ++ .proof :: ks).take i).count .proof)).supply
        (before.count .proof) u) := by
  by_cases young : i < before.length
  · rw [List.getElem?_append_left young] at hit
    have short := rank_below hit
    rw [List.take_append_of_le_length (Nat.le_of_lt young),Proof.supply,
        if_neg (by omega),if_pos short,Eliminators.instantiate,if_pos young]
    have kept : (before ++ ks)[i]? = some .proof := by
      rw [List.getElem?_append_left young,hit]
    simpa only [List.take_append_of_le_length (Nat.le_of_lt young)] using Readback.localVar (checked:=none) kept
  obtain ⟨j,rfl⟩ : ∃ j, i = j + before.length := ⟨i-before.length,by omega⟩
  rw [outer_hit] at hit
  rw [outer_rank,Proof.supply]
  cases j with
  | zero =>
    simpa [Eliminators.instantiate,Eliminators.read] using arg
  | succ j =>
    rw [beyond,List.take_succ_cons,List.count_cons_self,if_neg (by omega),
      if_neg (by omega)]
    have kept : (before ++ ks)[j+before.length]? = some .proof := by
      rw [outer_hit]; exact hit
    have valid := Readback.localVar (checked:=none) kept
    rw [outer_rank] at valid
    rw [show (ks.take j).count .proof + 1 + before.count .proof - 1 =
          (ks.take j).count .proof + before.count .proof by omega]
    exact valid

private theorem View.supply_under {ks x b e rs} (body : View rs b e)
    (before : Roles) (split : rs = before ++ .proof :: ks) {u}
    (arg : View (before ++ ks) (Eliminators.lift before.length 0 x) u) :
    View (before ++ ks) (Eliminators.instantiate [x] before.length b)
      (e.supply (before.count .proof) u) := by
  induction body generalizing before u <;> subst_vars
  case localVar hit => exact supply_slot before arg hit
  case global =>
    rename_i i
    simp only [Eliminators.instantiate,Proof.supply,List.count_append,List.count_cons_self]
    rw [if_neg (by omega),if_neg (by omega)]
    have valid := Readback.global (checked:=none) (ks:=before ++ ks) (i:=i)
    rw [show before.count .proof + (ks.count .proof + 1) + i - 1 =
          (before ++ ks).count .proof + i by rw [List.count_append]; omega]
    exact valid
  case natural read =>
    obtain ⟨_,raw,slot⟩ := other_index (by decide) x before read
    rw [raw]
    exact .natural slot
  all_goals simp only [Eliminators.instantiate,Proof.supply]
  case lam ih =>
    apply Readback.lam
    simpa using ih (.proof::before) rfl (arg.cross .proof)
  case intro ih =>
    apply Readback.intro
    simpa using ih (.index::before) rfl (arg.cross .index)
  case introTy ih =>
    apply Readback.introTy
    simpa using ih (.typeVar::before) rfl (arg.cross .typeVar)
  case introMotive ih =>
    apply Readback.introMotive
    simpa using ih (.motive::before) rfl (arg.cross .motive)
  case atNat eq _ read ih =>
    obtain ⟨_,raw,slot⟩ := other_index (by decide) x before read
    rw [raw]
    exact .atNat (ih before rfl arg) slot eq
  case atTy ih => exact .atTy (ih before rfl arg) trivial
  case atMotive ih => exact .atMotive (ih before rfl arg) trivial
  case app l r => exact .app (l before rfl arg) (r before rfl arg)
  case pair l r => exact .pair (l before rfl arg) (r before rfl arg)
  case fst ih => exact .fst (ih before rfl arg)
  case snd ih => exact .snd (ih before rfl arg)
  case inl ih => exact .inl (ih before rfl arg)
  case inr ih => exact .inr (ih before rfl arg)
  case cases s l r => exact .cases (s before rfl arg) (l before rfl arg) (r before rfl arg)
  case convert ih => exact .convert (ih before rfl arg)

theorem View.supply {ks x u b e} (arg : View ks x u)
    (body : View (.proof::ks) b e) :
    View ks (Eliminators.instantiate [x] 0 b) (e.supply 0 u) :=
  body.supply_under [] rfl (by simpa using arg)

#print axioms View.push
#print axioms View.supply
#print axioms Evidence.checkedView
#print axioms Readback.forget
#print axioms Evidence.view
#print axioms View.subst

end No.EventText.MixedReduct
