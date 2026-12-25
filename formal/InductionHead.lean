import CaseProjectedHead
import InductionAlgebra

/- A generated induction algebra is shared by all recursive calls.
   Its type can mention the outer motive but none of the indices at
   which the current subject happens to live. -/
namespace No.EventText.CasePrefix
open Index IndexEvents IndexPositive
open Eliminators (telescope refs refs_step Ref direct)
open Explicit (Raw)

-- In the source all binders share one stack. In the resolved type
-- only the rank within a single sort matters. A renaming need only
-- fix ranks mentioned in the original type.
private abbrev Names := Kind → Nat → Nat
private def liftNames (σ : Names) (j k : Kind) :=
  if j = k then Core.liftIndex (σ k) else σ k

private def FixesRefs (ks : Roles) (σ : Names) (t : Raw) :=
  ∀ {i k}, ks[i]? = some k → Ref.bound i ∈ refs 0 t →
    σ k ((ks.take i).count k) = (ks.take i).count k

private theorem FixesRefs.sub {ks σ t u} (h : FixesRefs ks σ t)
    (smaller : refs 0 u ⊆ refs 0 t) : FixesRefs ks σ u :=
  fun hit ref => h hit (smaller ref)

private theorem FixesRefs.enter {ks σ q a b} (h : FixesRefs ks σ (.pi q a b)) (j : Kind) :
    FixesRefs (j :: ks) (liftNames σ j) b := by
  intro i k hit ref
  cases i with
  | zero =>
    have eq : j = k := Option.some.inj hit
    simp [eq,liftNames,Core.liftIndex]
  | succ i =>
    have same := h (i:=i) (k:=k) hit (List.mem_append_right _ ((refs_step 0 i b).mpr ref))
    by_cases eq : j = k
    · simp [eq,liftNames,Core.liftIndex,same]
    · simp [liftNames,eq,same]

private theorem ix_rename {ks σ x y} (ok : readIx ks x = some y)
    (keep : FixesRefs ks σ (indexRaw x)) : replace (Ix.var ∘ σ .index) y = y := by
  induction x generalizing y with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    exact congrArg Ix.var (keep hit (by simp [indexRaw,refs]))
  | lit => cases ok; rfl
  | add _ _ l r | mul _ _ l r =>
    simp [readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    rw [replace,l left (keep.sub (List.subset_append_left _ _)),
      r right (keep.sub (List.subset_append_right _ _))]

private theorem resolve_rename {ks σ t xs a} (ok : resolve ks t xs = some a)
    (keep : FixesRefs ks σ t.dataRaw)
    (args : xs.renAll (σ .index) (σ .typeVar) (σ .motive) = xs) :
    renAll (σ .index) (σ .typeVar) (σ .motive) a = a := by
  induction t generalizing ks σ xs a with
  | head => cases ok; exact congrArg (Ty.family _) args
  | atom i => cases xs <;> simp [resolve] at ok; subst a; cases i <;> rfl
  | bound i =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    exact congrArg Ty.tvar (keep hit (by simp [Form.dataRaw,refs]))
  | motive i ts =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,ys,read,rfl⟩ := ok
    rw [renAll,keep hit (by simp [Form.dataRaw,refs_apps,refs])]
    congr 1
    conv => rhs; rw [← List.map_id ys]
    apply List.map_congr_left
    intro y hy
    obtain ⟨j,atY⟩ := List.mem_iff_getElem?.mp hy
    have bound : j < ts.length := (map_length read).symm ▸ (List.getElem?_eq_some_iff.mp atY).choose
    obtain ⟨x,atX,hitX⟩ := mapped_slot read (List.getElem?_eq_getElem bound)
    obtain rfl := Option.some.inj (atY.symm.trans hitX)
    apply ix_rename atX
    apply keep.sub
    intro ref h
    rw [Form.dataRaw,refs_apps]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (List.getElem_mem bound),h⟩)
  | natArg f x ih =>
    obtain ⟨_,ix,fn⟩ := Option.bind_eq_some_iff.mp ok
    apply ih fn (keep.sub (List.subset_append_left _ _))
    rw [Args.renAll,ix_rename ix (keep.sub (List.subset_append_right _ _)),args]
  | tyArg _ _ l r =>
    obtain ⟨_,arg,fn⟩ := Option.bind_eq_some_iff.mp ok
    apply l fn (keep.sub (List.subset_append_left _ _))
    rw [Args.renAll,r arg (keep.sub (List.subset_append_right _ _)) rfl,args]
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,read,rfl⟩ := ok
    rw [Form.dataRaw] at keep
    rw [renAll]
    congr 1
    first
    | exact ih (σ:=liftNames σ .typeVar) read (keep.enter .typeVar) rfl
    | exact ih (σ:=liftNames σ .motive) read (keep.enter .motive) rfl
    | exact ih (σ:=liftNames σ .index) read (keep.enter .index) rfl
  | arr _ q f _ l r =>
    cases xs with
    | nil =>
      rw [Form.dataRaw] at keep
      by_cases nat : f = .atom 0
      · simp [resolve,nat,Option.bind_eq_some_iff] at ok
        obtain ⟨_,read,rfl⟩ := ok
        exact congrArg (Ty.pi q) (r read (keep.enter .index) rfl)
      · obtain ⟨_,dom,_,body,rfl⟩ := implication nat ok
        rw [renAll,l dom (keep.sub (List.subset_append_left _ _)) rfl]
        exact congrArg (Ty.arr q _) (r (σ:=liftNames σ .proof) body (keep.enter .proof) rfl)
    | _ => simp [resolve] at ok
  | both _ _ l r =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    rw [renAll,l left (keep.sub (List.subset_append_left _ _)) rfl,
      r right (keep.sub (List.subset_append_right _ _)) rfl]
  | neg _ ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,body,rfl⟩ := ok
    exact congrArg Ty.neg (ih body keep rfl)

theorem handler_rename {d : DataBlock} {m a as h}
    (mode : m ≠ Eliminators.Rule.simple)
    (arms : (d.ctors.map Prod.snd).mapM (projectedArm m d.head (d.params.length+1) []) = some (a::as))
    (read : resolve (methodScope d.params.length) (tupleForm a as) .nil = some h)
    (ν τ κ : Nat → Nat) (fixed : κ 0 = 0) :
    renAll ν τ κ h = h := by
  let σ : Names := fun k => match k with
    | .motive => κ
    | .index => ν
    | .typeVar => τ
    | .proof => id
  apply resolve_rename (σ:=σ) read _ rfl
  intro i k hit ref
  obtain rfl : i = d.params.length+1 := DataBlock.projected_handler_refs mode arms ref
  simp [methodScope] at hit
  subst k
  simpa [methodScope,List.count_replicate,σ] using fixed

theorem handler_fits {d : DataBlock} {m a as h}
    (mode : m ≠ Eliminators.Rule.simple)
    (arms : (d.ctors.map Prod.snd).mapM (projectedArm m d.head (d.params.length+1) []) = some (a::as))
    (read : resolve (methodScope d.params.length) (tupleForm a as) .nil = some h) :
    h.fitsIn 1 0 0 :=
  (Index.Scope.ty_scope ..).mpr (handler_rename mode arms read _ _ _ rfl)

theorem handler_fixed {d : DataBlock} {m a as h}
    (mode : m ≠ Eliminators.Rule.simple)
    (arms : (d.ctors.map Prod.snd).mapM (projectedArm m d.head (d.params.length+1) []) = some (a::as))
    (read : resolve (methodScope d.params.length) (tupleForm a as) .nil = some h)
    (ν : Nat → Nat) : renAll ν id id h = h :=
  handler_rename mode arms read ν id id rfl

-- Relate each pending raw child to the normalized method argument
-- that will be supplied after the remaining constructor fields.
private inductive PendingAt (ks : Roles) : Pending → Hypotheses → Prop where
  | nil : PendingAt ks [] []
  | cons {q : Kernel.Grade} {xs ys hs ts} :
      List.mapM (readIx ks) xs = some ys → PendingAt ks hs ts →
      PendingAt ks ((q,xs)::hs) ((q,normal (.motive (ks.count .motive) ys))::ts)

private def cross : Kind → Ty → Ty
  | .proof => id
  | .typeVar => weakenTy
  | .index => weaken
  | .motive => weakenMotive

private theorem cross_motive (kind : Kind) (ks : Roles) (ys : List Ix) :
    cross kind (normal (.motive (ks.count .motive) ys)) =
    normal (.motive ((kind::ks).count .motive) (if kind = .index then ys.map shift else ys)) := by
  have fixed : ys.map (replace (Ix.var ∘ id)) = ys :=
    (Ty.motive.inj (renAll_id (.motive 0 ys))).2
  cases kind with
  | proof => simp [cross]
  | index => simp [cross,weaken,ren,← normal_renAll,renAll,shift,Function.comp_def]
  | typeVar =>
    rw [cross,weakenTy,ren,← normal_renAll,renAll,fixed]
    simp
  | motive =>
    rw [cross,weakenMotive,← normal_renAll,renAll,fixed]
    simp

variable {ks : Roles} {hs : Pending} {ts : Hypotheses}

private theorem PendingAt.enter (ready : PendingAt ks hs ts) (kind : Kind) :
    PendingAt (kind::ks) (shiftPending hs) (ts.act (cross kind)) := by
  induction ready with
  | nil => exact .nil
  | @cons q xs ys hs ts ix _ ih =>
    change PendingAt (kind::ks) ((q,xs.map shift)::shiftPending hs)
      ((q,cross kind (normal (.motive (ks.count .motive) ys)))::ts.act (cross kind))
    rw [cross_motive]
    exact .cons (ixs_push ix kind) ih

private theorem PendingAt.proof (ready : PendingAt ks hs ts) :
    PendingAt (.proof::ks) (shiftPending hs) ts := by
  simpa [Hypotheses.act,cross,show Prod.map (id : Kernel.Grade → _) (id : Ty → _) = id from rfl]
    using ready.enter .proof

private theorem PendingAt.append (ready : PendingAt ks hs ts) (q : Kernel.Grade)
    {xs ys} (ix : List.mapM (readIx ks) xs = some ys) :
    PendingAt ks (hs ++ [(q,xs)]) (ts ++ [(q,normal (.motive (ks.count .motive) ys))]) := by
  induction ready with
  | nil => exact .cons ix .nil
  | cons read _ ih => exact .cons read ih

private theorem result_type {count xs ys b} (pending : PendingAt ks hs ts)
    (ix : List.mapM (readIx ks) xs = some ys)
    (read : resolve (ks ++ methodScope count)
      (projectedResult (count+1+ks.length) hs xs) .nil = some b) :
    normal b = abstractIH ts (normal (.motive (ks.count .motive) ys)) := by
  induction ts generalizing ks hs xs b with
  | nil =>
    cases pending
    rw [projectedResult,motive_read ix] at read
    cases read
    rfl
  | cons h ts ih =>
    cases pending with
    | @cons q zs ws hs _ arg rest =>
      rw [projectedResult] at read
      obtain ⟨_,field,_,body,rfl⟩ := implication (by simp) read
      obtain rfl := Option.some.inj (field.symm.trans (motive_read arg))
      have next := ih (xs:=xs.map shift) rest.proof (by simpa using ixs_push ix .proof) body
      simp [normal,next,abstractIH]

private theorem not_child {k head a} (key : Form.dataRaw head = .atom k)
    (noneAt : recursiveIndex .induction head a = some none) : direct k a.dataRaw = none := by
  cases hit : direct k a.dataRaw with
  | none => rfl
  | some => simp [recursiveIndex,key,hit,Option.map_eq_some_iff] at noneAt

private theorem child_domain {k d xs} (atChild : IndexPositive.At k d xs) :
    normal d ≠ .base .nat := by
  cases atChild <;> simp [normal]

private theorem algebra_arm {head count f t k a c}
    (key : Form.dataRaw head = .atom k)
    (base : resolve ks f .nil = some c)
    (arm : projectedArm .induction head (count+1+ks.length) hs f = some t)
    (read : resolve (ks ++ methodScope count) t .nil = some a)
    (pending : PendingAt ks hs ts) :
    Algebra k (motiveId (ks.count .motive)) ((telescope f.dataRaw).1.zipIdx ks.length)
      ts (normal c) (normal a) := by
  induction f generalizing ks hs ts c a t with
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    simp [projectedArm,resolve,Option.bind_eq_some_iff] at base arm
    obtain ⟨_,inside,rfl⟩ := base
    obtain ⟨_,projected,rfl⟩ := arm
    simp [resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,body,rfl⟩ := read
    simp only [Form.dataRaw,telescope,List.zipIdx_cons,normal]
    first
    | apply Algebra.ty rfl
      rw [weakenTy,ren,rename_motive]
      simpa [cross,weakenTy,ren] using ih inside projected body (pending.enter .typeVar)
    | apply Algebra.motive
      · have miss (n) : direct k (motiveKind n) = none := by
          cases n <;> simp [motiveKind,List.replicate_succ,Eliminators.products,direct,Eliminators.spine]
        exact miss _
      rw [weakenMotive,rename_motive]
      simpa [cross,weakenMotive] using ih inside projected body (pending.enter .motive)
    | apply Algebra.ix rfl
      rw [under_index]
      simpa [cross] using ih inside projected body (pending.enter .index)
  | arr _ q dom _ _ ih =>
    rw [projectedArm] at arm
    obtain ⟨slot,detect,rest⟩ := Option.bind_eq_some_iff.mp arm
    cases slot with
    | none =>
      obtain ⟨_,projected,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have miss := not_child key detect
      by_cases nat : dom = .atom 0
      · simp [resolve,nat,Option.bind_eq_some_iff] at base read
        obtain ⟨_,inside,rfl⟩ := base
        obtain ⟨_,body,rfl⟩ := read
        simp only [Form.dataRaw,telescope,List.zipIdx_cons,normal]
        apply Algebra.ix miss
        rw [under_index]
        simpa [cross] using ih inside projected body (pending.enter .index)
      · obtain ⟨_,field,_,inside,rfl⟩ := implication nat base
        obtain ⟨_,arg,_,body,rfl⟩ := implication nat read
        obtain rfl := Option.some.inj (arg.symm.trans (resolve_append field (methodScope count)))
        simp only [Form.dataRaw,telescope,List.zipIdx_cons,normal]
        apply Algebra.arrow miss
        simpa using ih inside projected body pending.proof
    | some xs =>
      obtain ⟨_,sp⟩ := recursiveIndex_some detect
      have found : direct k dom.dataRaw = some (xs.map indexRaw) := by
        rw [natSpine_raw key sp]
        simp [direct,Eliminators.spine_apps,Eliminators.spine]
      have ne : dom ≠ Form.atom 0 := by
        intro eq
        simp [direct,eq,Form.dataRaw,Eliminators.spine] at found
      obtain ⟨_,projected,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨d,field,_,inside,rfl⟩ := implication ne base
      obtain ⟨_,arg,_,body,rfl⟩ := implication ne read
      obtain rfl := Option.some.inj (arg.symm.trans (resolve_append field (methodScope count)))
      rw [natSpine_eq sp] at field
      obtain ⟨ys,ix,child⟩ := resolve_nats key field
      simp only [Form.dataRaw,telescope,List.zipIdx_cons,normal,arrow,if_neg (child_domain child)]
      apply Algebra.child found rfl (Track.closed child _)
      simpa using ih inside projected body (pending.append q ix).proof
  | atom | head | natArg =>
    rw [projectedArm] at arm
    obtain ⟨xs,sp,rfl⟩ := Option.map_eq_some_iff.mp arm
    rw [natSpine_raw key sp,telescope_apps (h:=.atom k) rfl]
    rw [natSpine_eq sp] at base
    obtain ⟨ys,ix,found⟩ := resolve_nats key base
    rw [result_type pending ix read]
    exact .done (Track.closed found _)
  | _ => simp [projectedArm] at arm

theorem algebra {d : DataBlock} {f c h i name first rest}
    (chosen : d.ctors[i]? = some (name,f))
    (ctor : readTy [] f = some c)
    (arms : (d.ctors.map Prod.snd).mapM (projectedArm .induction d.head (d.params.length+1) []) =
      some (first::rest))
    (read : resolve (methodScope d.params.length) (tupleForm first rest) .nil = some h) :
    ∃ branch, Pick i d.ctors.length (normal h) branch ∧
      Algebra d.family.id (motiveId 0) (telescope f.dataRaw).1.zipIdx [] (normal c) branch := by
  have length := map_length arms
  simp only [List.length_map,List.length_cons] at length
  have hit : (d.ctors.map Prod.snd)[i]? = some f := by simp [chosen]
  obtain ⟨_,arm,found⟩ := mapped_slot arms hit
  obtain ⟨_,branch,choice⟩ := select_tuple found read
  simp [readTy,guard,Option.bind_eq_some_iff] at ctor
  rw [length]
  exact ⟨_,choice.map normal (fun _ _ => rfl),
    algebra_arm (ks:=[]) (count:=d.params.length) d.checkedCase.1 ctor.2.1 arm branch .nil⟩

#print axioms handler_fits
#print axioms handler_fixed
#print axioms algebra
end No.EventText.CasePrefix
