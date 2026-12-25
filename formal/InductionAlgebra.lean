import CaseHead

/- Keep the handler's recursive hypotheses after all original fields,
   at each child's original grade and result fiber. Rows retain the
   actual declaration offset of each field. -/
namespace No.EventText.CasePrefix
open Index
open Eliminators (Row direct)
open Kernel (Grade)

abbrev Hypotheses := List (Grade × Ty)

def Hypotheses.act (f : Ty → Ty) (hs : Hypotheses) : Hypotheses := hs.map (Prod.map id f)

def abstractIH (hs : Hypotheses) (t : Ty) := hs.foldr (fun h => arrow h.1 h.2) t

inductive Algebra (key : Nat) : MotiveBody → List Row → Hypotheses → Ty → Ty → Prop
  | done : Track p 0 a b → Algebra key p [] hs a (abstractIH hs b)
  | ix : direct key row.1.2 = none →
      Algebra key (MotiveBody.underIndex p) rows (Hypotheses.act weaken hs) a b →
      Algebra key p (row :: rows) hs (.pi q a) (.pi q b)
  | ty : direct key row.1.2 = none →
      Algebra key (weakenTy ∘ p) rows (Hypotheses.act weakenTy hs) a b →
      Algebra key p (row :: rows) hs (.allTy a) (.allTy b)
  | motive : direct key row.1.2 = none →
      Algebra key (weakenMotive ∘ p) rows (Hypotheses.act weakenMotive hs) a b →
      Algebra key p (row :: rows) hs (.allMotive k a) (.allMotive k b)
  | field : direct key row.1.2 = none → Algebra key p rows hs a b →
      Algebra key p (row :: rows) hs (.arr q d a) (.arr q d b)
  | child : direct key row.1.2 = some xs → row.1.1 = q → Track p 0 d r →
      Algebra key p rows (hs ++ [(q,r)]) a b →
      Algebra key p (row :: rows) hs (.arr q d a) (.arr .zero d b)

variable {key i k : Nat} {p : MotiveBody} {rows : List Eliminators.Row}
  {hs : Hypotheses} {a b c : Ty}

theorem Algebra.unique (left : Algebra key p rows hs a b)
    (right : Algebra key p rows hs a c) : b = c := by
  induction left generalizing c with
  | done first =>
    cases right with
    | done second => rw [first.unique second]
  | ix _ _ ih | ty _ _ ih | motive _ _ ih =>
    cases right
    congr 1
    exact ih (by assumption)
  | field plain _ ih =>
    cases right with
    | field _ other => rw [ih other]
    | child child => simp [plain] at child
  | child child _ first _ ih =>
    cases right with
    | field plain => simp [plain] at child
    | child _ _ second other =>
      obtain rfl := first.unique second
      rw [ih other]

private theorem abstract_arity (pending : ∀ x ∈ hs, x.2.arityOk i k)
    (out : b.arityOk i k) : (abstractIH hs b).arityOk i k := by
  induction hs with
  | nil => exact out
  | cons h hs ih =>
    obtain ⟨dom,tail⟩ := List.forall_mem_cons.mp pending
    change (arrow h.1 h.2 (abstractIH hs b)).arityOk i k
    unfold arrow
    split
    · rw [Ty.arityOk,arity_weaken]; exact ih tail
    · exact Bool.and_eq_true_iff.mpr ⟨dom,ih tail⟩

private theorem act_arity {j : Nat} {f : Ty → Ty}
    (pending : ∀ x ∈ hs, x.2.arityOk i k)
    (lifted : ∀ a : Ty, a.arityOk i k → (f a).arityOk j k) :
    ∀ y ∈ Hypotheses.act f hs, y.2.arityOk j k := by
  intro y hit
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
  exact lifted x.2 (pending x mem)

theorem Algebra.arity (h : Algebra key p rows hs a b) (body : a.arityOk i k)
    (out : ∀ j, (p j).arityOk i k) (pending : ∀ x ∈ hs, x.2.arityOk i k) :
    b.arityOk i k := by
  induction h generalizing i with
  | done track => exact abstract_arity pending (track.arity body out)
  | ix _ _ ih =>
    apply ih (i:=i) body
    · exact fun j => arity_rename (κ:=id) (out j) (fun _ e => e) (liftMany j Nat.succ) id
    · exact act_arity pending fun a ok => by rw [arity_weaken]; exact ok
  | ty _ _ ih =>
    have pass (a : Ty) (ok : a.arityOk i k) : (weakenTy a).arityOk i k :=
      arity_rename (κ:=id) ok (fun _ e => e) id Nat.succ
    exact ih body (fun j => pass _ (out j)) (act_arity pending pass)
  | motive _ _ ih =>
    have pass (a : Ty) (ok : a.arityOk i k) : (weakenMotive a).arityOk (i+1) k :=
      arity_rename (κ:=Nat.succ) ok (fun _ e => Nat.succ.inj e) id id
    exact ih (i:=i+1) body (fun j => pass _ (out j)) (act_arity pending pass)
  | field _ _ ih =>
    obtain ⟨dom,cod⟩ := Bool.and_eq_true_iff.mp body
    exact Bool.and_eq_true_iff.mpr ⟨dom,ih cod out pending⟩
  | child _ _ track _ ih =>
    obtain ⟨dom,cod⟩ := Bool.and_eq_true_iff.mp body
    exact Bool.and_eq_true_iff.mpr ⟨dom,ih cod out
      (List.forall_mem_append.mpr ⟨pending,List.forall_mem_singleton.mpr (track.arity dom out)⟩)⟩

#print axioms Algebra.unique
#print axioms Algebra.arity

-- Applying a substitution can change an arrow into a natural binder.
-- The same change must happen at every pending hypothesis.
theorem Hypotheses.act_comp (f g : Ty → Ty) (hs : Hypotheses) :
    (hs.act f).act g = hs.act (g ∘ f) := by
  simp only [act,List.map_map]
  rfl

theorem abstractIH_map (f : Ty → Ty)
    (step : ∀ q a b, f (arrow q a b) = arrow q (f a) (f b)) (hs : Hypotheses) (t : Ty) :
    f (abstractIH hs t) = abstractIH (hs.act f) (f t) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change f (arrow h.1 h.2 (abstractIH hs t)) = _
    rw [step,ih]
    rfl

theorem Algebra.ren (h : Algebra key p rows hs a b) (ν τ κ) :
    Algebra key (liftRen ν τ κ p) rows (hs.act (renAll ν τ κ))
      (renAll ν τ κ a) (renAll ν τ κ b) := by
  induction h generalizing ν τ κ with
  | done t =>
    rw [abstractIH_map _ (ren_arrow ν τ κ)]
    exact .done (t.ren ..)
  | ix ok _ ih =>
    apply Algebra.ix ok
    specialize ih (Core.liftIndex ν) τ κ
    unfold liftRen MotiveBody.underIndex at *
    simp only [liftFree,Index.ren,renAll_comp,liftMany_comp] at ih ⊢
    simpa only [Hypotheses.act_comp,Function.comp_def,Index.weaken,Index.ren,renAll_comp] using ih
  | ty ok _ ih =>
    apply Algebra.ty ok
    specialize ih ν (Core.liftIndex τ) κ
    unfold liftRen at *
    simpa only [Hypotheses.act_comp,Function.comp_def,weakenTy,Index.ren,renAll_comp] using ih
  | motive ok _ ih =>
    apply Algebra.motive ok
    specialize ih ν τ (Core.liftIndex κ)
    unfold liftRen at *
    simpa only [Hypotheses.act_comp,Function.comp_def,weakenMotive,renAll_comp] using ih
  | field ok _ ih => exact .field ok (ih ..)
  | child hit grade t _ ih =>
    exact .child hit grade (t.ren ..) (by simpa [Hypotheses.act] using ih ν τ κ)

theorem Algebra.weaken (h : Algebra key p rows hs a b) :
    Algebra key p.underIndex rows (hs.act Index.weaken) (Index.weaken a) (Index.weaken b) :=
  h.ren Nat.succ id id

theorem Algebra.arrow {row : Row} (ok : direct key row.1.2 = none)
    (h : Algebra key p rows hs a b) (q d) :
    Algebra key p (row::rows) hs (Index.arrow q d a) (Index.arrow q d b) := by
  unfold Index.arrow
  split
  · exact .ix ok h.weaken
  · exact .field ok h

private theorem Track.nonNat {d r : Ty} (t : Track p 0 d r) : d ≠ .base .nat := by
  cases t <;> simp

-- Specialization of every pending hypothesis commutes with weakening.
private theorem Algebra.shift {f g w : Ty → Ty}
    (h : Algebra key p rows ((hs.act w).act (normal ∘ g)) a b)
    (square : ∀ x, g (w x) = w (f x))
    (norm : ∀ x, normal (w x) = w (normal x)) :
    Algebra key p rows ((hs.act (normal ∘ f)).act w) a b := by
  have eq : (normal ∘ g) ∘ w = w ∘ (normal ∘ f) := by
    funext x
    simp only [Function.comp_apply,square,norm]
  rw [Hypotheses.act_comp,eq] at h
  rwa [Hypotheses.act_comp]

theorem Algebra.subst (h : Algebra key p rows hs a b) (σ τ) :
    Algebra key (liftFamily σ τ p) rows (hs.act (normal ∘ mixed σ τ))
      (normal (mixed σ τ a)) (normal (mixed σ τ b)) := by
  induction h generalizing σ τ with
  | @done p a b hs t =>
    have eq := abstractIH_map (normal ∘ mixed σ τ) (mixed_arrow σ τ) hs b
    rw [Function.comp_apply] at eq
    rw [eq]
    exact .done (t.subst σ τ)
  | ix ok _ ih =>
    apply Algebra.ix ok
    specialize ih (lift σ) (Index.weaken ∘ τ)
    unfold MotiveBody.underIndex at *
    rw [liftFamily_ix] at ih
    exact ih.shift (mixed_weaken σ τ) (normal_ren _ _)
  | ty ok _ ih =>
    apply Algebra.ty ok
    specialize ih σ (Core.cons (.tvar 0) (weakenTy ∘ τ))
    rw [liftFamily_ty] at ih
    exact ih.shift (mixed_weakenTy σ τ) (normal_ren _ _)
  | motive ok _ ih =>
    apply Algebra.motive ok
    specialize ih σ (weakenMotive ∘ τ)
    rw [liftFamily_motive] at ih
    exact ih.shift (mixed_weakenMotive σ τ) (normal_renAll _ _ _)
  | field ok _ ih => exact (ih σ τ).arrow ok _ _
  | child hit grade t _ ih =>
    have moved := t.subst σ τ
    simp only [mixed,normal,Index.arrow,if_neg moved.nonNat]
    exact .child hit grade moved (by simpa [Hypotheses.act] using ih σ τ)

theorem Algebra.substMotive (h : Algebra key p rows hs a b) (π : MotiveSub) :
    Algebra key (liftMotives π p) rows (hs.act (normal ∘ motives π))
      (normal (motives π a)) (normal (motives π b)) := by
  induction h generalizing π with
  | @done p a b hs t =>
    have eq := abstractIH_map (normal ∘ motives π) (motives_arrow π) hs b
    rw [Function.comp_apply] at eq
    rw [eq]
    exact .done (t.substMotive π)
  | ix ok _ ih =>
    apply Algebra.ix ok
    specialize ih (fun i k => liftFree k (π i k))
    unfold MotiveBody.underIndex at *
    rw [liftMotives_ix] at ih
    exact ih.shift (motives_weaken π) (normal_ren _ _)
  | ty ok _ ih =>
    apply Algebra.ty ok
    specialize ih (fun i k => weakenTy (π i k))
    rw [liftMotives_ty] at ih
    exact ih.shift (motives_weakenTy π) (normal_ren _ _)
  | motive ok _ ih =>
    apply Algebra.motive ok
    specialize ih (Core.cons (motiveId 0) (fun i k => weakenMotive (π i k)))
    rw [liftMotives_motive] at ih
    exact ih.shift (motives_weakenMotive π) (normal_renAll _ _ _)
  | field ok _ ih => exact (ih π).arrow ok _ _
  | child hit grade t _ ih =>
    have moved := t.substMotive π
    simp only [motives,normal,Index.arrow,if_neg moved.nonNat]
    exact .child hit grade moved (by simpa [Hypotheses.act] using ih π)

#print axioms Algebra.ren
#print axioms Algebra.arrow
#print axioms Algebra.subst
#print axioms Algebra.substMotive

end No.EventText.CasePrefix
