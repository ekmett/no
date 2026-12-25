import InductionCall
import CaseResource

/- An ordinary field of a recursive constructor leaves the delayed
   hypotheses in place. Specializing the binder cancels the lift on
   each hypothesis, even when an earlier child was unrestricted. -/
namespace No.EventText.MixedReduct
open Index CasePrefix Usage
open Eliminators (Row direct)
open Explicit (Raw)

variable {key : Nat} {row : Row} {rows : List Row} {hs : Hypotheses} {p : MotiveBody}
  {a b h : Ty} {g : Graph} {Γ : Context} {f x : Raw} {v : Flow} {charge : Flow → Flow}

private theorem restore (pending : ∀ z ∈ hs, normal z.2 = z.2) {f g : Ty → Ty}
    (cancel : ∀ t, f (g t) = t) : (hs.act g).act (normal ∘ f) = hs := by
  rw [Hypotheses.act_comp]
  unfold Hypotheses.act
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro z hz
  exact Prod.ext rfl ((congrArg normal (cancel z.2)).trans (pending z hz))

private theorem algebra_nat (pending : ∀ z ∈ hs, normal z.2 = z.2)
    (relation : Algebra key p.underIndex rows (hs.act Index.weaken) a b) (x : Ix) :
    Algebra key p rows hs (normal (inst a x)) (normal (inst b x)) := by
  have moved := relation.subst (Core.cons x Ix.var) Ty.tvar
  have eq : liftFamily (Core.cons x Ix.var) Ty.tvar p.underIndex = p :=
    funext fun k => liftSub_cancel k x (p k)
  rw [eq,restore pending (f:=mixed (Core.cons x Ix.var) Ty.tvar)
    (fun t => inst_weaken t x)] at moved
  exact moved

private theorem algebra_steps (ordinary : direct key row.1.2 = none)
    (pending : ∀ z ∈ hs, normal z.2 = z.2)
    (relation : Algebra key p (row::rows) hs a h) :
    Steps a h (Algebra key p rows hs) := by
  constructor
  · rintro q d b rfl clean
    unfold arrow at relation
    split at relation
    · subst d
      cases relation with
      | ix _ body =>
        have lower := algebra_nat pending body (.lit 0)
        rw [inst_weaken,clean] at lower
        refine ⟨_,?_,lower⟩
        rw [arrow,if_pos rfl]
        exact congrArg (Ty.pi q) (body.unique lower.weaken)
    · rename_i notNat
      cases relation with
      | field _ body => exact ⟨_,by rw [arrow,if_neg notNat],body⟩
      | child hit => simp [ordinary] at hit
  · rintro q b rfl x
    cases relation with
    | ix _ body => exact ⟨_,rfl,algebra_nat pending body x⟩
  · rintro b rfl x
    cases relation with
    | ty _ body =>
      have moved := body.subst Ix.var (Core.cons x Ty.tvar)
      have eq : liftFamily Ix.var (Core.cons x Ty.tvar) (weakenTy ∘ p) = p :=
        funext fun k => liftTy_cancel k x (p k)
      rw [eq,restore pending (fun t => instTy_weakenTy t x)] at moved
      exact ⟨_,rfl,moved⟩
  · rintro k b rfl arity x
    cases relation with
    | motive _ body =>
      have moved := body.substMotive (Core.cons (fun _ => x) motiveId)
      rw [liftMotives_cancel,restore pending (fun t => instMotive_weakenMotive t x)] at moved
      refine ⟨_,rfl,body.arity arity (fun _ => arity_weakenMotive _ _) ?_,moved⟩
      intro z hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      exact arity_weakenMotive _ _

theorem Edge.algebra (edge : Edge g Γ a x b charge) (norm : normal b = b)
    (ordinary : direct key row.1.2 = none) (pending : ∀ q ∈ hs, normal q.2 = q.2)
    (relation : Algebra key p (row::rows) hs a h) (valid : Γ.fits h) (head : Typed g Γ f h v) :
    ∃ t, Algebra key p rows hs b t ∧ Γ.fits t ∧ Typed g Γ (.app f x) t (charge v) :=
  edge.transfer norm (algebra_steps ordinary pending relation) valid head

#print axioms Edge.algebra
end No.EventText.MixedReduct

/- Induction methods receive the original fields before the recursive
   results. Retain the checked calls until the method reaches their
   part of its product. Their charges follow the same order. -/
namespace No.EventText.MixedReduct
open Index Usage CasePrefix
open Explicit (Raw)
open Eliminators (apps)
open Quantitative (arg)

variable {g : Graph} {Γ : Context} {alg w v y : Flow}
  {hs : Hypotheses} {xs : List Raw} {child : Raw} {a b : Ty}

private theorem tail_fits (fit : Γ.fits (abstractIH hs a)) : Γ.fits a := by
  induction hs with
  | nil => exact fit
  | cons _ _ ih => exact ih (arrow_right fit)

structure Ready (g : Graph) (Γ : Context) (alg : Flow) (hs : Hypotheses)
    (xs : List Raw) (w : Flow) : Prop where
  clean : ∀ q ∈ hs, normal q.2 = q.2
  finish : ∀ {f r u}, Typed g Γ f (abstractIH hs r) u → Γ.fits (abstractIH hs r) →
    ∃ v, Typed g Γ (apps f xs) r v ∧ (run alg [] = some [] → run v = run (.seq u w))

theorem Ready.nil : Ready g Γ alg [] [] .skip := by
  refine ⟨by simp,?_⟩
  intro f r u head _
  exact ⟨u,head,by intro _; funext b; simp [run]⟩

theorem Ready.push (old : Ready g Γ alg hs xs w) (q)
    (entry : Typed g Γ child a v) (nf : normal a = a)
    (same : run alg [] = some [] → run v = run y) :
    Ready g Γ alg (hs ++ [(q,a)]) (xs ++ [child]) (.seq w (arg q y)) := by
  constructor
  · intro item mem
    rcases List.mem_append.mp mem with earlier | last
    · exact old.clean item earlier
    · obtain rfl := List.mem_singleton.mp last
      exact nf
  · intro f r u head scope
    have extend : abstractIH (hs ++ [(q,a)]) r = abstractIH hs (arrow q a r) := by
      simp [abstractIH,List.foldr_append]
    rw [extend] at head scope
    obtain ⟨_,⟨e,read,ok,fit,rfl⟩,used⟩ := old.finish head scope
    obtain ⟨x,src,checked,valid,rfl⟩ := entry
    have dom := arrow_left (tail_fits scope)
    refine ⟨.seq (e.flow Γ.grades) (arg q (x.flow Γ.grades)),?_,?_⟩
    · rw [apps,List.foldl_append]
      exact ⟨_,.app read src,Bool.and_eq_true_iff.mpr ⟨ok,checked⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨dom,fit⟩,valid⟩,rfl⟩
    · intro good
      rw [append_call (used good)]
      cases q <;> funext b <;> simp [arg,run,same good]

#print axioms Ready.nil
#print axioms Ready.push
end No.EventText.MixedReduct

/- Replay the fields of an induction method in declaration order.
   Every recursive field keeps its original term as an erased argument
   and appends a checked hypothesis to the end of the pending list. -/
namespace No.EventText.MixedReduct
open CasePrefix Index IndexPositive IndexEvents Usage
open Explicit (Raw)
open Kernel (Grade)
open Quantitative (arg)
open Eliminators (Row direct splitField telescope apps ctorOK recurse serial)

variable {g : Graph} {Γ : Context} {s : Header} {dag : String}
  {a b c t r h : Ty} {p : MotiveBody} {alg w v u : Flow} {q : Grade}
  {key i slot arity : Nat} {xs all : List Raw} {f d x motive handler : Raw}
  {rows : List Row} {hs : Hypotheses} {charge : Flow → Flow}

private theorem Edge.shift (edge : Edge g Γ a x b charge)
    (prior : run (.seq u w) = run v) :
    run (.seq (charge u) w) = run (charge v) := by
  cases edge with
  | app | atNat => exact replay_field prior _
  | atTy | atMotive => exact prior

private theorem nonNat {key a args} (atTy : At key a args) : a ≠ .base .nat := by
  cases atTy <;> simp

private theorem normal_result (atTy : Track p 0 a r) : normal r = r := by
  cases atTy <;> apply normal_idem

private theorem Edge.field (edge : Edge g Γ (.arr q a b) x t charge) :
    b = t ∧ Γ.fits a ∧ ∃ y, Node g Γ x a y ∧ charge = fun z => Flow.seq z (arg q y) := by
  generalize eq : Ty.arr q a b = src at edge
  cases edge with
  | app term fit =>
    unfold arrow at eq
    split at eq <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := Ty.arr.inj eq
    exact ⟨rfl,fit,_,term,rfl⟩
  | _ => contradiction

private def pending (key slot : Nat) (motive handler : Raw) (all : List Raw) (rows : List Row) :=
  ((rows.map (splitField .induction key)).filterMap Prod.snd).map
    (recurse (objectKey slot) motive handler all)

private theorem pending_plain (ok : direct key d = none) :
    pending key slot motive handler all (rows ++ [((q,d),i)]) =
      pending key slot motive handler all rows := by
  simp [pending,splitField,ok]

private theorem pending_child {js} (ok : direct key d = some js) (pref : xs ++ [x] <+: all) :
    pending key slot motive handler all (rows ++ [((q,d),xs.length)]) =
      pending key slot motive handler all rows ++
        [apps (.app (.atom (objectKey slot)) motive)
          (js.map (serial xs.reverse) ++ [x,handler])] := by
  obtain ⟨tail,rfl⟩ := pref
  have taken : (xs ++ [x] ++ tail).take xs.length = xs := by
    rw [List.append_assoc,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  have address : (xs ++ [x] ++ tail)[xs.length]? = some x := by
    simp [List.append_assoc]
  simp only [pending,List.map_append,List.map_cons,List.map_nil,List.filterMap_append,
    List.filterMap_cons,List.filterMap_nil,splitField,ok,recurse,taken,address]
  rfl

private theorem arity_of {ctor : Form} {js} (valid : ctorOK key arity ctor.dataRaw = true)
    (field : (telescope ctor.dataRaw).1[i]? = some (q,d)) (seen : direct key d = some js) :
    (js.map (serial xs.reverse)).length = arity := by
  have atField : (telescope ctor.dataRaw).1.zipIdx[i]? = some ((q,d),i) := by
    simp [List.getElem?_zipIdx,field]
  simp only [ctorOK,Bool.and_eq_true,List.all_eq_true] at valid
  have h := valid.2 _ (List.mem_of_getElem? atField)
  simp [Eliminators.fieldOK,seen,Eliminators.indicesOK] at h
  rw [List.length_map,h.1]


private theorem advance {j head i form} {ctor : Form}
    (graph : readGraph s dag = some g)
    (init : Γ.lookup j = some (normal c)) (read : readTy [] ctor = some c)
    (proj : projectedArm .induction head i [] ctor = some form) (id : head.dataRaw = .atom key)
    (complete : ctorOK key arity ctor.dataRaw)
    (calls : Calls g Γ key arity p (.app (.atom (objectKey slot)) motive) handler alg)
    (sp : Spine g Γ j xs a u) (edge : Edge g Γ a x b charge)
    (pref : xs ++ [x] <+: all) (field : (telescope ctor.dataRaw).1[xs.length]? = some (q,d))
    (relation : Algebra key p (((q,d),xs.length)::rows) hs a h) (valid : Γ.fits h)
    (method : Typed g Γ f h v) {past : List Row}
    (waiting : Ready g Γ alg hs (pending key slot motive handler all past) w)
    (same : run alg [] = some [] → run (.seq v w) = run u) :
    ∃ hs' t' v' w', Algebra key p rows hs' b t' ∧ Γ.fits t' ∧
      Typed g Γ (.app f x) t' v' ∧
      Ready g Γ alg hs' (pending key slot motive handler all (past ++ [((q,d),xs.length)])) w' ∧
      (run alg [] = some [] → run (.seq v' w') = run (charge u)) := by
  cases hit : direct key d with
  | none =>
    obtain ⟨_,after,fit,result⟩ :=
      edge.algebra ((sp.push edge).normalized init) hit waiting.clean relation valid method
    rw [pending_plain hit]
    exact ⟨_,_,_,_,after,fit,result,waiting,fun live => edge.shift (same live)⟩
  | some js =>
    obtain ⟨ys,subj,body,eq,address,quoted⟩ := child_index graph init read proj id sp field hit
    rw [arrow,if_neg (nonNat address)] at eq
    subst a
    obtain ⟨rfl,dom,y,child,rfl⟩ := edge.field
    cases relation with
    | field bad => simp [hit] at bad
    | child _ _ tracked rest =>
      have len := arity_of (xs:=xs) complete field hit
      obtain ⟨_,new,proof⟩ := calls.child quoted len address child tracked
      rw [pending_child hit pref]
      have ready := waiting.push q new (normal_result tracked) proof
      obtain ⟨_,_,argTerm,exp,childSrc,childOK,childFit,rfl⟩ := child
      obtain ⟨e,src,ok,fit,rfl⟩ := method
      refine ⟨_,_,.seq _ (arg .zero _),_,rest,(Bool.and_eq_true_iff.mp valid).2,
        ⟨_,.app (q:=.zero) (a:=subj) src (.source exp childSrc),Bool.and_eq_true_iff.mpr
          ⟨by rwa [arrow,if_neg (nonNat address)],childOK⟩,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨dom,fit⟩,childFit⟩,rfl⟩,ready,?_⟩
      exact fun live => replay_child (same live) rfl q


private theorem process {j head i form} {ctor : Form}
    (graph : readGraph s dag = some g)
    (init : Γ.lookup j = some (normal c)) (read : readTy [] ctor = some c)
    (proj : projectedArm .induction head i [] ctor = some form) (id : head.dataRaw = .atom key)
    (complete : ctorOK key arity ctor.dataRaw)
    (calls : Calls g Γ key arity p (.app (.atom (objectKey slot)) motive) handler alg)
    (shape : Algebra key p (telescope ctor.dataRaw).1.zipIdx [] (normal c) h)
    (valid : Γ.fits h) (method : Typed g Γ f h alg)
    (sp : Spine g Γ j xs a u) (pref : xs <+: all)
    (bound : xs.length ≤ (telescope ctor.dataRaw).1.length) :
    let rows := (telescope ctor.dataRaw).1.zipIdx
    ∃ hs t v w, Algebra key p (rows.drop xs.length) hs a t ∧ Γ.fits t ∧
      Typed g Γ (apps f xs) t v ∧ Ready g Γ alg hs
        (pending key slot motive handler all (rows.take xs.length)) w ∧
      (run alg [] = some [] → run (.seq v w) = run u) := by
  dsimp only
  induction sp with
  | start lookup =>
    obtain rfl := Option.some.inj (lookup.symm.trans init)
    refine ⟨[],_,alg,.skip,shape,valid,method,.nil,?_⟩
    intro live
    funext budget
    simp [run,reusable live]
  | @push ys before pre x _ charge prev edge ih =>
    have old : ys <+: all := by
      obtain ⟨rest,rfl⟩ := pref
      exact ⟨[x] ++ rest,by simp⟩
    simp only [List.length_append,List.length_singleton] at bound ⊢
    obtain ⟨hs,t,v,w,tracked,fit,result,waiting,same⟩ := ih old (by omega)
    have inside : ys.length < (telescope ctor.dataRaw).1.zipIdx.length := by
      simpa using bound
    rw [List.drop_eq_getElem_cons inside,List.getElem_zipIdx,Nat.zero_add] at tracked
    rw [List.take_succ_eq_append_getElem inside,List.getElem_zipIdx,Nat.zero_add]
    rw [apps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨q,d,field⟩ : ∃ q d, (telescope ctor.dataRaw).1[ys.length] = (q,d) :=
      ⟨_,_,rfl⟩
    rw [field] at tracked ⊢
    exact advance graph init read proj id complete calls prev edge pref
      (List.getElem?_eq_some_iff.mpr ⟨bound,field⟩) tracked fit result waiting same

theorem replay_induction {j head i form} {ctor : Form}
    (graph : readGraph s dag = some g)
    (init : Γ.lookup j = some (normal c)) (read : readTy [] ctor = some c)
    (proj : projectedArm .induction head i [] ctor = some form) (id : head.dataRaw = .atom key)
    (complete : ctorOK key arity ctor.dataRaw)
    (calls : Calls g Γ key arity p (.app (.atom (objectKey slot)) motive) handler alg)
    (shape : Algebra key p (telescope ctor.dataRaw).1.zipIdx [] (normal c) h)
    (valid : Γ.fits h) (method : Typed g Γ f h alg)
    (sp : Spine g Γ j xs a u) (len : xs.length = (telescope ctor.dataRaw).1.length)
    (final : Track p 0 a r)
    (used : run v = run (.seq u (.many alg))) :
    ∃ w, Typed g Γ (apps f (Eliminators.arguments .induction key (objectKey slot)
      (objectKey j,ctor.dataRaw) motive handler xs)) r w ∧ Simulates v w := by
  obtain ⟨_,_,_,_,tracked,fit,result,waiting,same⟩ :=
    process graph init read proj id complete calls shape valid method sp (List.prefix_refl xs)
      (Nat.le_of_eq len)
  have count : xs.length = (telescope ctor.dataRaw).1.zipIdx.length := by simpa
  rw [count,List.drop_length] at tracked
  rw [count,List.take_length] at waiting
  cases tracked with
  | done endTy =>
    obtain rfl := endTy.unique final
    obtain ⟨w,term,paid⟩ := waiting.finish result fit
    refine ⟨w,?_,Simulates.algebra used ?_⟩
    · rw [Eliminators.arguments,apps,List.foldl_append]
      exact term
    · intro live
      rw [paid live,same live,used]
      funext budget
      simp [run,live]

#print axioms replay_induction
end No.EventText.MixedReduct
