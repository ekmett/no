import CaseTrack

namespace No.EventText.CasePrefix
open Index IndexEvents

-- A singleton has no projections, even if the selected type is a pair.
inductive Pick : Nat → Nat → Ty → Ty → Prop
  | single : Pick 0 1 a a
  | first : Pick 0 (m+2) (.both a b) a
  | next : Pick i (m+1) b r → Pick (i+1) (m+2) (.both a b) r

-- Remaining erased arguments before the subject. At saturation
-- the handler chosen by ordinal takes the constructor's exact fields.
inductive Head (i m n : Nat) : Nat → Ty → Ty → Prop
  | done : Pick i m hand handler → Method n c handler subj r →
      Head i m n 0 c (arrow .one subj (arrow .one hand r))
  | ty : Head i m n k (weakenTy c) b → Head i m n (k+1) c (.allTy b)
  | ix : Head i m n k (weaken c) b → Head i m n (k+1) c (.pi .zero b)
  | motive : Head i m n k (weakenMotive c) b → Head i m n (k+1) c (.allMotive arity b)

open CaseFlow (mixedGrades ren_grades)
open Eliminators (telescope)

theorem Pick.map {i m t a} (p : Pick i m t a) (f : Ty → Ty)
    (pair : ∀ a b, f (.both a b) = .both (f a) (f b)) : Pick i m (f t) (f a) := by
  induction p with
  | single => exact .single
  | first => rw [pair]; exact .first
  | next _ ih => rw [pair]; exact .next ih

theorem mixed_arrow (σ τ q x y) :
    normal (mixed σ τ (arrow q x y)) =
      arrow q (normal (mixed σ τ x)) (normal (mixed σ τ y)) := by
  unfold arrow
  split
  · subst x
    simp [mixed,mixed_weaken,normal]
    rw [weaken,normal_ren]
  · rfl

-- The constructor type and its handler track one another through every
-- erased argument, including a substitution which creates a natural arrow.
theorem Head.subst {i m n k c t} (h : Head i m n k c t)
    (le : n ≤ (mixedGrades c).length) (σ τ) :
    Head i m n k (normal (mixed σ τ c)) (normal (mixed σ τ t)) := by
  induction h generalizing σ τ with
  | done pick meth =>
    rw [mixed_arrow,mixed_arrow]
    apply Head.done (pick.map (normal ∘ mixed σ τ) (fun _ _ => rfl))
    cases meth with
    | fixed =>
      simp only [Function.comp_apply,ret_mixed σ τ le,ret_normal]
      exact .fixed
    | dependent method result => exact .dependent (method.subst σ τ) (result.subst σ τ)
  | ty h ih =>
    rw [mixed,normal]
    apply Head.ty
    have bound := le
    rw [← ren_grades _ id Nat.succ id] at bound
    specialize ih bound σ (Core.cons (.tvar 0) (weakenTy ∘ τ))
    rw [mixed_weakenTy,weakenTy,normal_ren] at ih
    exact ih
  | ix h ih =>
    rw [mixed,normal]
    apply Head.ix
    have bound := le
    rw [← ren_grades _ Nat.succ id id] at bound
    specialize ih bound (lift σ) (weaken ∘ τ)
    rw [mixed_weaken,weaken,normal_ren] at ih
    exact ih
  | motive _ ih =>
    apply Head.motive
    have bound := le
    rw [← ren_grades _ id id Nat.succ] at bound
    specialize ih bound σ (weakenMotive ∘ τ)
    rw [mixed_weakenMotive,weakenMotive,normal_renAll] at ih
    exact ih

theorem motives_arrow (π q x y) :
    normal (motives π (arrow q x y)) =
      arrow q (normal (motives π x)) (normal (motives π y)) := by
  unfold arrow
  split
  · subst x
    simp [motives,motives_weaken,normal]
    rw [weaken,normal_ren]
  · rfl

theorem motives_weakenTy (π : MotiveSub) (a : Ty) :
    motives (fun i k => weakenTy (π i k)) (weakenTy a) = weakenTy (motives π a) :=
  motives_square (by intro i k; rw [liftMany_id]; rfl) a

theorem motives_weakenMotive (π : MotiveSub) (a : Ty) :
    motives (Core.cons (motiveId 0) (fun i k => weakenMotive (π i k))) (weakenMotive a) =
      weakenMotive (motives π a) :=
  motives_square (by intro i k; rw [liftMany_id]; rfl) a

theorem Head.substMotive {i m n k c t} (h : Head i m n k c t)
    (le : n ≤ (mixedGrades c).length) (π : MotiveSub) :
    Head i m n k (normal (motives π c)) (normal (motives π t)) := by
  induction h generalizing π with
  | done pick meth =>
    rw [motives_arrow,motives_arrow]
    apply Head.done (pick.map (normal ∘ motives π) (fun _ _ => rfl))
    cases meth with
    | fixed =>
      simp only [Function.comp_apply,ret_motives π le,ret_normal]
      exact .fixed
    | dependent method result => exact .dependent (method.substMotive π) (result.substMotive π)
  | ty _ ih =>
    apply Head.ty
    rw [← ren_grades _ id Nat.succ id] at le
    specialize ih le (fun i k => weakenTy (π i k))
    rw [motives_weakenTy,weakenTy,normal_ren] at ih
    exact ih
  | ix _ ih =>
    apply Head.ix
    rw [← ren_grades _ Nat.succ id id] at le
    specialize ih le (fun i k => liftFree k (π i k))
    rw [motives_weaken,weaken,normal_ren] at ih
    exact ih
  | motive _ ih =>
    apply Head.motive
    rw [← ren_grades _ id id Nat.succ] at le
    specialize ih le (Core.cons (motiveId 0) (fun i k => weakenMotive (π i k)))
    rw [motives_weakenMotive,weakenMotive,normal_renAll] at ih
    exact ih

theorem select_tuple {c cs f i a ks}
    (hit : (c :: cs : List Form)[i]? = some f)
    (read : resolve ks (tupleForm c cs) .nil = some a) :
    ∃ b, resolve ks f .nil = some b ∧ Pick i (cs.length+1) a b := by
  induction cs generalizing c i a with
  | nil =>
    cases i with
    | zero => cases hit; exact ⟨_,read,.single⟩
    | succ => simp at hit
  | cons x xs ih =>
    simp [tupleForm,resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,l,_,r,rfl⟩ := read
    cases i with
    | zero => cases hit; exact ⟨_,l,.first⟩
    | succ i =>
      obtain ⟨b,got,choose⟩ := ih (c:=x) (i:=i) hit r
      exact ⟨b,got,.next choose⟩

theorem select {c cs f i a ks k}
    (hit : (c :: cs : List Form)[i]? = some f)
    (read : resolve ks (tupleForm (branch k c) (cs.map (branch k))) .nil = some a) :
    ∃ b, resolve ks (branch k f) .nil = some b ∧ Pick i (cs.length+1) a b := by
  have entry : ((c::cs).map (branch k))[i]? = some (branch k f) := by rw [List.getElem?_map,hit]; rfl
  simpa using select_tuple (c:=branch k c) (cs:=cs.map (branch k)) entry read

theorem not_nat {h} (ps : List Parameter) (hne : h ≠ Form.atom 0) :
    subject h ps ≠ Form.atom 0 := by
  induction ps generalizing h with
  | nil => exact hne
  | cons p ps ih => cases p <;> exact ih (by simp)

private theorem arrows {ks : Roles} {c cs f i a b j subj}
    (hit : (c :: cs : List Form)[i]? = some f)
    (ctor : readTy [] f = some a) (hne : subj ≠ Form.atom 0)
    (out : ks[j]? = some .typeVar)
    (read : resolve ks (.arr true .one subj (.arr false .one
        (tupleForm (branch (j+1) c) (cs.map (branch (j+1)))) (.bound (j+2)))) .nil = some b) :
    Head i (cs.length+1) (telescope f.dataRaw).1.length 0 (normal a) (normal b) := by
  have tuple : tupleForm (branch (j+1) c) (cs.map (branch (j+1))) ≠ .atom 0 := by
    cases cs with
    | nil => cases c <;> simp [tupleForm,branch]
    | cons => simp [tupleForm]
  simp [resolve,guard,Option.bind_eq_some_iff,out] at read
  obtain ⟨_,_,_,⟨_,hand,rfl⟩,rfl⟩ := read
  obtain ⟨_,branchOK,selected⟩ := select hit hand
  have result : resolve (.proof :: ks) (.bound (j+1)) .nil =
      some (.tvar ((ks.take j).count .typeVar)) := by
    simp [resolve,guard,out]
  simp [readTy,guard,Option.bind_eq_some_iff] at ctor
  have eq := branch_at (ks:=[]) (tail:=.proof :: ks) (i:=j+1) ctor.2.1
    (by simpa using result) (by simpa using branchOK)
  rw [eq] at selected
  rw [normal,normal]
  exact .done (by simpa only [ret_normal,normal] using selected.map normal (fun _ _ => rfl)) .fixed

-- The erased parameters shift only the corresponding variable sort.
-- The constructor resolves in the empty context and is consequently
-- fixed by each shift.
private theorem outer {f i m t a body j} {ks : Roles} (ps : List Parameter)
    (ctor : readTy [] f = some a)
    (out : ks[j]? = some .typeVar)
    (read : resolve ks (implicitParams ps body) .nil = some t)
    (finish : ∀ (ds : Roles) b, ds[j+ps.length]? = some .typeVar →
      resolve ds body .nil = some b →
      Head i m (telescope f.dataRaw).1.length 0 (normal a) (normal b)) :
    Head i m (telescope f.dataRaw).1.length ps.length (normal a) (normal t) := by
  induction ps generalizing t ks j with
  | nil => exact finish _ _ out read
  | cons p ps ih =>
    cases p <;> simp [implicitParams,resolve,Option.bind_eq_some_iff] at read
    all_goals
      obtain ⟨_,read,rfl⟩ := read
      simp only [normal,List.length_cons] at finish ⊢
    · apply Head.ix
      rw [weaken,ren,← normal_renAll,read_fixed ctor]
      refine ih (ks:=.index::ks) (j:=j+1) out read ?_
      intro ds b ref
      apply finish ds b
      rwa [Nat.succ_add] at ref
    · apply Head.ty
      rw [weakenTy,ren,← normal_renAll,read_fixed ctor]
      refine ih (ks:=.typeVar::ks) (j:=j+1) out read ?_
      intro ds b ref
      apply finish ds b
      rwa [Nat.succ_add] at ref

theorem registered {d : DataBlock} {i name f c t} (slot : d.ctors[i]? = some (name,f))
    (ctor : readTy [] f = some c) (elim : readTy [] d.caseType = some t) :
    Head i d.ctors.length (telescope f.dataRaw).1.length (d.params.length+1) (normal c) (normal t) := by
  have hne : d.head ≠ .atom 0 := by
    intro eq
    have key := d.checkedCase.1
    rw [eq] at key
    contradiction
  obtain ⟨x,xs,items,generated⟩ := d.shape
  have hit : (x::xs)[i]? = some f := by rw [← items]; simp [slot]
  have len := congrArg List.length items
  simp only [List.length_map,List.length_cons] at len
  simp [generated,readTy,caseForm,resolve,guard,Option.bind_eq_some_iff] at elim
  obtain ⟨_,⟨_,read,rfl⟩,_⟩ := elim
  rw [len,normal]
  apply Head.ty
  rw [weakenTy,ren,← normal_renAll,read_fixed ctor]
  refine outer (j:=0) d.params ctor rfl read ?_
  intro ds b ref later
  rw [Nat.zero_add] at ref
  exact arrows hit ctor (not_nat d.params hne) ref later

#print axioms Head.substMotive
#print axioms Head.subst
#print axioms registered

end No.EventText.CasePrefix
