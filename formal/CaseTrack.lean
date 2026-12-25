import InductionArm

/- Parallel telescopes agree on each field and its grade. At the
   constructor result the method computes a type from the same indices.
   The index arity is fixed by the installed declaration. -/
namespace No.EventText.CasePrefix
open Index IndexPositive

-- As in Index.MotiveSub, lookup takes the arity of the occurrence.
-- A fresh binder uses motiveId. Specialization supplies its actual body.
abbrev MotiveBody := Nat → Ty

def MotiveBody.underIndex (p : MotiveBody) : MotiveBody := fun k => liftFree k (p k)

inductive Track : MotiveBody → Nat → Ty → Ty → Prop
  | atom : Track p 0 (.base (.atom i)) (normal (p 0))
  | family (xs : List Ix) :
      Track p 0 (.family i (natArgs xs)) (normal (instMany (p xs.length) xs))
  | ix : Track (MotiveBody.underIndex p) n a b → Track p (n+1) (.pi q a) (.pi q b)
  | ty : Track (weakenTy ∘ p) n a b → Track p (n+1) (.allTy a) (.allTy b)
  | motive : Track (weakenMotive ∘ p) n a b → Track p (n+1) (.allMotive k a) (.allMotive k b)
  | field : Track p n a b → Track p (n+1) (.arr q d a) (.arr q d b)

-- The chosen handler either returns a fixed result or follows the
-- same family as the subject. Each edge must preserve this agreement.
inductive Method : Nat → Ty → Ty → Ty → Ty → Prop
  | fixed : Method n c (ret n c r) subj r
  | dependent : Track p n c handler → Track p 0 subj r → Method n c handler subj r

variable {p : MotiveBody} {n : Nat} {a b c : Ty}

private theorem args_eq {xs ys} (eq : natArgs xs = natArgs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := Args.nat.inj eq
      rw [ih tail]

theorem Track.unique (h : Track p n a b) (other : Track p n a c) : b = c := by
  induction h generalizing c with
  | atom => cases other; rfl
  | family xs =>
    generalize eq : natArgs xs = args at other
    cases other with
    | family ys => rw [args_eq eq]
  | _ => cases other <;> congr 1 <;> solve_by_elim

private theorem args_ren (ν τ κ xs) :
    (natArgs xs).renAll ν τ κ = natArgs (xs.map (replace (Ix.var ∘ ν))) := by
  induction xs <;> simp [natArgs,Args.renAll] at * <;> assumption

private theorem args_nf (xs) :
    (natArgs xs).normal = natArgs (xs.map Ix.normal) := by
  induction xs <;> simp [natArgs,Args.normal] at * <;> assumption

private def liftRen (ν τ κ : Nat → Nat) (p : MotiveBody) : MotiveBody :=
  fun k => renAll (liftMany k ν) τ κ (p k)

private theorem Track.ren (h : Track p n a b) (ν τ κ) :
    Track (liftRen ν τ κ p) n (renAll ν τ κ a) (renAll ν τ κ b) := by
  induction h generalizing ν τ κ with
  | @atom p i => simpa [liftRen,liftMany,renAll,normal_renAll] using
      (Track.atom (p:=liftRen ν τ κ p) (i:=i))
  | @family p i xs =>
    simp only [renAll,args_ren,← normal_renAll]
    simpa only [liftRen,List.length_map,instMany_rename] using
      (Track.family (i:=i) (p:=liftRen ν τ κ p) (xs.map (replace (Ix.var ∘ ν))))
  | @ix p _ _ _ _ _ ih =>
    apply Track.ix
    have eq : liftRen (Core.liftIndex ν) τ κ (MotiveBody.underIndex p) =
        MotiveBody.underIndex (liftRen ν τ κ p) := by
      funext k
      simp only [liftRen,MotiveBody.underIndex,liftFree,Index.ren,renAll_comp,liftMany_comp]
      rfl
    rw [← eq]
    exact ih ..
  | ty _ ih =>
    apply Track.ty
    specialize ih ν (Core.liftIndex τ) κ
    unfold liftRen at *
    simpa only [Function.comp_def,weakenTy,Index.ren,renAll_comp] using ih
  | motive _ ih =>
    apply Track.motive
    specialize ih ν τ (Core.liftIndex κ)
    unfold liftRen at *
    simpa only [Function.comp_def,weakenMotive,renAll_comp] using ih
  | field _ ih => exact Track.field (ih ..)

theorem Track.weaken (h : Track p n a b) :
    Track p.underIndex n (Index.weaken a) (Index.weaken b) := h.ren Nat.succ id id

theorem Track.arrow (h : Track p n a b) (q d) :
    Track p (n+1) (Index.arrow q d a) (Index.arrow q d b) := by
  unfold Index.arrow
  split
  · exact Track.ix h.weaken
  · exact Track.field h

theorem Track.closed {k t xs} (hit : IndexPositive.At k t (natArgs xs)) (j : Nat) :
    Track (motiveId j) 0 (normal t) (normal (.motive j xs)) := by
  generalize eq : natArgs xs = args at hit
  cases hit with
  | atom =>
    have : xs = [] := args_eq (ys:=[]) eq
    subst xs
    exact Track.atom
  | @family k args _ =>
    subst args
    simp only [normal,args_nf]
    have at_xs : instMany (motiveId j xs.length) xs = .motive j xs := by
      simp [instMany,Index.map,mixed,motiveId,boundIndices_replace]
    simpa only [List.length_map,normal_instMany_args,at_xs,normal] using
      (Track.family (p:=motiveId j) (i:=k) (xs.map Ix.normal))

mutual
  private theorem arity_map (σ : Nat → Ix) (a : Ty) (i k : Nat) :
      (Index.map σ a).arityOk i k = a.arityOk i k := by
    cases a with
    | motive => simp only [Index.map,mixed,Ty.arityOk,List.length_map]
    | family _ xs => exact args_arity_map σ xs i k
    | pi _ b => exact arity_map (lift σ) b i k
    | allTy b =>
      have same : Core.cons (.tvar 0) (weakenTy ∘ Ty.tvar) = Ty.tvar := by
        funext j; cases j <;> rfl
      rw [Index.map,mixed,same]
      exact arity_map σ b i k
    | allMotive _ b => exact arity_map σ b (i+1) k
    | arr _ a b | both a b =>
      have eq := congr (congrArg and (arity_map σ a i k)) (arity_map σ b i k)
      exact eq
    | neg b => exact arity_map σ b i k
    | _ => rfl
  termination_by structural a
  private theorem args_arity_map (σ : Nat → Ix) (xs : Args) (i k : Nat) :
      (xs.mixed σ Ty.tvar).arityOk i k = xs.arityOk i k := by
    cases xs with
    | nil => rfl
    | nat _ xs => exact args_arity_map σ xs i k
    | ty a xs =>
      have eq := congr (congrArg and (arity_map σ a i k)) (args_arity_map σ xs i k)
      exact eq
  termination_by structural xs
end

theorem Track.arity {p : MotiveBody} {n a b i k} (h : Track p n a b)
    (body : a.arityOk i k) (out : ∀ j, (p j).arityOk i k) : b.arityOk i k := by
  induction h generalizing i with
  | atom => rw [arity_normal]; exact out 0
  | family xs => rw [arity_normal,instMany,arity_map]; exact out xs.length
  | ix _ ih =>
    exact ih body fun j => arity_rename (κ:=id) (out j) (fun _ e => e) (liftMany j Nat.succ) id
  | ty _ ih =>
    exact ih body fun j => arity_rename (κ:=id) (out j) (fun _ e => e) id Nat.succ
  | motive _ ih =>
    exact ih (i:=i+1) body fun j =>
      arity_rename (κ:=Nat.succ) (out j) (fun _ e => Nat.succ.inj e) id id
  | field _ ih =>
    obtain ⟨dom,cod⟩ := Bool.and_eq_true_iff.mp body
    exact Bool.and_eq_true_iff.mpr ⟨dom,ih cod out⟩

private theorem args_mixed (σ τ xs) :
    (natArgs xs).mixed σ τ = natArgs (xs.map (replace σ)) := by
  induction xs <;> simp [natArgs,Args.mixed] at * <;> assumption

private theorem args_motives (π xs) :
    (natArgs xs).motives π = natArgs xs := by
  induction xs <;> simp [natArgs,Args.motives] at * <;> assumption

theorem Track.subst (h : Track p n a b) (σ τ) :
    Track (liftFamily σ τ p) n (normal (mixed σ τ a)) (normal (mixed σ τ b)) := by
  induction h generalizing σ τ with
  | @atom p i =>
    rw [normal_mixed (σ':=σ) (fun _ => rfl)]
    have eq : liftFamily σ τ p 0 = mixed σ τ (p 0) := by
      have same : liftTy 0 ∘ τ = τ := funext fun i => renAll_id (τ i)
      simp only [liftFamily,liftSub,same]
    rw [← eq]
    exact Track.atom
  | @family p i xs =>
    rw [normal_mixed (σ':=σ) (fun _ => rfl),instMany_mixed]
    simp only [mixed,normal,args_mixed,args_nf]
    simpa only [liftFamily,List.length_map,normal_instMany_args] using
      (Track.family (i:=i) (p:=liftFamily σ τ p) ((xs.map (replace σ)).map Ix.normal))
  | ix _ ih =>
    apply Track.ix
    unfold MotiveBody.underIndex at *
    simpa only [liftFamily_ix] using ih (lift σ) (Index.weaken ∘ τ)
  | ty _ ih =>
    apply Track.ty
    simpa only [liftFamily_ty] using ih σ (Core.cons (.tvar 0) (weakenTy ∘ τ))
  | motive _ ih =>
    apply Track.motive
    simpa only [liftFamily_motive] using ih σ (weakenMotive ∘ τ)
  | field _ ih => exact (ih σ τ).arrow _ _

theorem Track.substMotive (h : Track p n a b) (π : MotiveSub) :
    Track (liftMotives π p) n (normal (motives π a)) (normal (motives π b)) := by
  induction h generalizing π with
  | @atom p i =>
    rw [normal_motives]
    have eq : liftMotives π p 0 = motives π (p 0) := by
      unfold liftMotives
      have same : (fun i n => renAll (liftMany n (· + 0)) id id (π i n)) = π := by
        funext i n
        change renAll (liftMany n id) id id _ = _
        rw [liftMany_id,renAll_id]
      rw [same]
    rw [← eq]
    exact Track.atom
  | @family p i xs =>
    rw [normal_motives,instMany_motives]
    simp only [motives,normal,args_motives,args_nf]
    simpa only [liftMotives,List.length_map,normal_instMany_args] using
      (Track.family (i:=i) (p:=liftMotives π p) (xs.map Ix.normal))
  | ix _ ih =>
    apply Track.ix
    unfold MotiveBody.underIndex at *
    simpa only [liftMotives_ix] using ih (fun i k => liftFree k (π i k))
  | ty _ ih =>
    apply Track.ty
    simpa only [liftMotives_ty] using ih (fun i k => weakenTy (π i k))
  | motive _ ih =>
    apply Track.motive
    simpa only [liftMotives_motive] using
      ih (Core.cons (motiveId 0) (fun i k => weakenMotive (π i k)))
  | field _ ih => exact (ih π).arrow _ _

theorem Method.result {s r h} (done : Method 0 s h s r) : h = r := by
  cases done with
  | fixed => rfl
  | dependent taken target => exact taken.unique target

#print axioms Track.closed
#print axioms Track.arrow
#print axioms Track.unique
#print axioms Track.arity
#print axioms Track.subst
#print axioms Track.substMotive
end No.EventText.CasePrefix
