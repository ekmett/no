import CaseSpine
import CaseHead

/- Trace a direct recursive field through its enclosing constructor.
   Kinds are in application order. Reading an index reverses them into
   the lexical order used at the field's own declaration. -/
namespace No.EventText.MixedReduct
open Index IndexEvents IndexPositive
open Kernel (Grade)
open Eliminators (telescope direct)

inductive Trace (k : Nat) (q : Grade) : List Kind → Ty → List Ix → Prop
  | here : At k a (natArgs ys) → Trace k q [] (arrow q a b) ys
  | ix : Trace k q ks b ys → Trace k q (.index::ks) (.pi g b) ys
  | ty : Trace k q ks b ys → Trace k q (.typeVar::ks) (.allTy b) ys
  | motive : Trace k q ks b ys → Trace k q (.motive::ks) (.allMotive arity b) ys
  | field : Trace k q ks b ys → Trace k q (.proof::ks) (arrow g a b) ys

-- Index slots are natural at their declaration, even in a telescope
-- mixing objects, types, motives and erased fields.
def NaturalSlots (ks : Roles) (slots : Eliminators.Telescope) : Prop :=
  ∀ {i : Nat}, ks[i]? = some .index → ∃ q, slots[i]? = some (q,.nat)

private def Seen (slots : Eliminators.Telescope) (k : Nat) (q : Grade) (js : List Explicit.Raw) (n : Nat)
    (env : Roles) (a : Ty) : Prop :=
  ∃ (ks : Roles) (xs ys : List Ix), ks.length = n ∧ js = xs.map indexRaw ∧
    xs.mapM (readIx (ks.reverse ++ env)) = some ys ∧ Trace k q ks a (ys.map Ix.normal) ∧
    NaturalSlots ks slots

private theorem Seen.push {k q js n env a b role slots slot}
    (done : Seen slots k q js n (role::env) b)
    (natural : role = .index → Prod.snd slot = Explicit.Raw.nat)
    (step : ∀ {ks ys}, Trace k q ks b ys → Trace k q (role::ks) a ys) :
    Seen (slot::slots) k q js (n+1) env a := by
  obtain ⟨ks,xs,ys,rfl,raw,read,hit,typed⟩ := done
  refine ⟨role::ks,xs,ys,rfl,raw,by simpa [List.reverse_cons,List.append_assoc] using read,
    step hit,?_⟩
  rintro (_|i) found
  · exact ⟨slot.1,congrArg some (Prod.ext rfl (natural (Option.some.inj found)))⟩
  · exact typed found

private theorem normal_at {k a xs} (field : At k a (natArgs xs)) :
    At k (normal a) (natArgs (xs.map Ix.normal)) := by
  rw [← CasePrefix.args_nf]
  generalize natArgs xs = args at *
  cases field with
  | atom key => exact .atom key
  | family key => exact .family key

private theorem kind_nonchild (k n) : direct k (motiveKind n) = none := by
  cases n <;> simp [motiveKind,List.replicate_succ,Eliminators.products,direct,Eliminators.spine]

private theorem through {f c head i form k n q d js env hs}
    (read : resolve env f .nil = some c)
    (proj : projectedArm .induction head i hs f = some form)
    (key : head.dataRaw = .atom k)
    (field : (telescope f.dataRaw).1[n]? = some (q,d))
    (directField : direct k d = some js) :
    Seen (telescope f.dataRaw).1 k q js n env (normal c) := by
  induction f generalizing c i form n env hs with
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    simp [resolve,projectedArm,Option.bind_eq_some_iff] at read proj
    obtain ⟨_,base,rfl⟩ := read
    obtain ⟨_,branch,rfl⟩ := proj
    cases n with
    | zero =>
      simp [Form.dataRaw,telescope] at field
      obtain ⟨rfl,rfl⟩ := field
      first | contradiction | rw [kind_nonchild] at directField; contradiction
    | succ n =>
      simp only [Form.dataRaw,telescope,List.getElem?_cons_succ] at field
      have tail := ih base branch field
      first
      | exact tail.push (by intro; contradiction) .ty
      | exact tail.push (by intro; contradiction) .motive
      | exact tail.push (fun _ => rfl) .ix
  | arr _ g dom _ _ ih =>
    rw [projectedArm] at proj
    obtain ⟨slot,detect,rest⟩ := Option.bind_eq_some_iff.mp proj
    cases n with
    | zero =>
      simp [Form.dataRaw,telescope] at field
      obtain ⟨rfl,rfl⟩ := field
      simp [recursiveIndex,key,directField,Option.map_eq_some_iff] at detect
      obtain ⟨xs,sp,rfl⟩ := detect
      have ne : dom ≠ .atom 0 := by intro h; subst dom; contradiction
      obtain ⟨_,domain,_,_,rfl⟩ := implication ne read
      rw [natSpine_eq sp] at domain
      obtain ⟨ys,ix,atChild⟩ := resolve_nats key domain
      rw [natSpine_raw key sp] at directField
      simp [direct,Eliminators.spine_apps,Eliminators.spine] at directField
      rw [normal]
      exact ⟨[],xs,ys,rfl,directField.symm,ix,.here (normal_at atChild),by simp [NaturalSlots]⟩
    | succ n =>
      simp only [Form.dataRaw,telescope,List.getElem?_cons_succ] at field
      cases slot <;> obtain ⟨_,branch,_⟩ := Option.bind_eq_some_iff.mp rest
      all_goals
        by_cases nat : dom = .atom 0
        · simp [resolve,nat,Option.bind_eq_some_iff] at read
          obtain ⟨_,base,rfl⟩ := read
          subst dom
          exact (ih base branch field).push (fun _ => rfl) .ix
        · obtain ⟨_,_,_,base,rfl⟩ := implication nat read
          rw [normal]
          exact (ih base branch field).push (by intro; contradiction) .field
  | atom atomId => cases atomId <;> simp [Form.dataRaw,telescope] at field
  | head | natArg => simp [Form.dataRaw,telescope] at field
  | _ => simp [projectedArm] at proj

theorem trace_child_slots {f c head i form k n q d js}
    (read : readTy [] f = some c)
    (proj : projectedArm .induction head i [] f = some form)
    (key : head.dataRaw = .atom k)
    (field : (telescope f.dataRaw).1[n]? = some (q,d))
    (directField : direct k d = some js) :
    ∃ (ks : Roles) (xs ys : List Ix), ks.length = n ∧ js = xs.map indexRaw ∧
      xs.mapM (readIx ks.reverse) = some ys ∧ Trace k q ks (normal c) (ys.map Ix.normal) ∧
      NaturalSlots ks (telescope f.dataRaw).1 := by
  simp [readTy,guard,Option.bind_eq_some_iff] at read
  simpa [Seen] using through read.2.1 proj key field directField


theorem trace_child {f c head i form k n q d js}
    (read : readTy [] f = some c)
    (proj : projectedArm .induction head i [] f = some form)
    (key : head.dataRaw = .atom k)
    (field : (telescope f.dataRaw).1[n]? = some (q,d))
    (directField : direct k d = some js) :
    ∃ (ks : Roles) (xs ys : List Ix), ks.length = n ∧ js = xs.map indexRaw ∧
      xs.mapM (readIx ks.reverse) = some ys ∧ Trace k q ks (normal c) (ys.map Ix.normal) := by
  obtain ⟨ks,xs,ys,len,shape,typed,trace,_⟩ := trace_child_slots read proj key field directField
  exact ⟨ks,xs,ys,len,shape,typed,trace⟩

#print axioms trace_child_slots

-- A fixed position has a unique child vector. In particular, if a field
-- type specializes to nat, the arrow representation introduces a binder
-- but that field does not retroactively become an index in the source.
variable {k : Nat} {q : Grade} {ks : Roles} {t : Ty} {ys zs : List Ix}

private theorem args_unique {a xs zs} (first : At k a xs) (other : At k a zs) : xs = zs := by
  cases first <;> cases other <;> rfl

theorem Trace.unique (h : Trace k q ks t ys) (g : Trace k q ks t zs) : ys = zs := by
  induction h with
  | @here a ys b hit =>
    generalize eq : arrow q a b = t' at g
    cases g with
    | here other =>
      obtain ⟨_,rfl,rfl⟩ := arrow_inj eq
      exact CasePrefix.args_eq (args_unique hit other)
  | @field ks b ys grade a _ ih =>
    generalize eq : arrow grade a b = t' at g
    cases g with
    | field other =>
      obtain ⟨_,rfl,rfl⟩ := arrow_inj eq
      exact ih other
  | ix _ ih | ty _ ih | motive _ ih => cases g; exact ih (by assumption)

private theorem ren_at {a xs} (field : At k a (natArgs xs)) (ν : Nat → Nat) :
    At k (renAll ν id id a) (natArgs (xs.map (replace (Ix.var ∘ ν)))) := by
  rw [← CasePrefix.args_ren ν id id]
  generalize natArgs xs = args at *
  cases field with
  | atom key => exact .atom key
  | family key => exact .family key

private theorem ren_lift (n : Nat) (ν : Nat → Nat) :
    liftMany (n+1) ν = liftMany n (Core.liftIndex ν) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Core.liftIndex ih

theorem Trace.ren (h : Trace k q ks t ys) (ν : Nat → Nat) :
    Trace k q ks (renAll ν id id t)
      (ys.map (replace (Ix.var ∘ liftMany (ks.count .index) ν))) := by
  have fixed : Core.liftIndex id = id := by funext i; cases i <;> rfl
  induction h generalizing ν with
  | here hit => rw [ren_arrow]; exact .here (ren_at hit ν)
  | ix _ ih =>
    simp only [List.count_cons_self,ren_lift]
    exact .ix (ih (Core.liftIndex ν))
  | ty _ ih =>
    simp [renAll,fixed]
    exact .ty (ih ν)
  | motive _ ih =>
    simp [renAll,fixed]
    exact .motive (ih ν)
  | field _ ih =>
    simp [ren_arrow]
    exact .field (ih ν)

private theorem mixed_at {a xs} (field : At k a (natArgs xs)) (σ τ) :
    At k (mixed σ τ a) (natArgs (xs.map (replace σ))) := by
  rw [← CasePrefix.args_mixed σ τ]
  generalize natArgs xs = args at *
  cases field with
  | atom key => exact .atom key
  | family key => exact .family key

private theorem sub_lift (n : Nat) (σ : Nat → Ix) :
    liftSub (n+1) σ = liftSub n (lift σ) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg lift ih

theorem Trace.subst (h : Trace k q ks t ys) (σ τ) :
    Trace k q ks (normal (mixed σ τ t))
      (ys.map fun y => (replace (liftSub (ks.count .index) σ) y).normal) := by
  induction h generalizing σ τ with
  | here hit =>
    rw [CasePrefix.mixed_arrow]
    apply Trace.here
    simpa only [List.map_map,Function.comp_def,List.count_nil,liftSub] using
      normal_at (mixed_at hit σ τ)
  | ix _ ih =>
    simp only [List.count_cons_self,sub_lift]
    exact .ix (ih (lift σ) (weaken ∘ τ))
  | ty _ ih =>
    simp
    exact .ty (ih σ (Core.cons (.tvar 0) (weakenTy ∘ τ)))
  | motive _ ih =>
    simp
    exact .motive (ih σ (weakenMotive ∘ τ))
  | field _ ih =>
    simp [CasePrefix.mixed_arrow]
    exact .field (ih σ τ)

private theorem motives_at {a xs} (field : At k a (natArgs xs)) (π : MotiveSub) :
    At k (motives π a) (natArgs xs) := by
  rw [← CasePrefix.args_motives π]
  generalize natArgs xs = args at *
  cases field with
  | atom key => exact .atom key
  | family key => exact .family key

theorem Trace.motiveSubst (h : Trace k q ks t ys) (π : MotiveSub) :
    Trace k q ks (normal (motives π t)) (ys.map Ix.normal) := by
  induction h generalizing π with
  | here hit => rw [CasePrefix.motives_arrow]; exact .here (normal_at (motives_at hit π))
  | ix _ ih => exact .ix (ih fun i n => liftFree n (π i n))
  | ty _ ih => exact .ty (ih fun i n => weakenTy (π i n))
  | motive _ ih =>
    exact .motive (ih (Core.cons (motiveId 0) (fun i n => weakenMotive (π i n))))
  | field _ ih => rw [CasePrefix.motives_arrow]; exact .field (ih π)

#print axioms Trace.unique
#print axioms Trace.ren
#print axioms Trace.subst
#print axioms Trace.motiveSubst
#print axioms trace_child
end No.EventText.MixedReduct
