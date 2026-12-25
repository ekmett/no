import InductionHead
import RecursiveCall

/- Open the checked induction operator once at the original motive.
   Instantiating it at any child retains precisely the same algebra. -/
namespace No.EventText.MixedReduct
open CasePrefix Index IndexPositive IndexEvents Usage
open Explicit (Raw)
open Eliminators (apps telescope)

private theorem read_parameters {ks : Roles} {n t b}
    (read : resolve ks (implicitParams (List.replicate n .nat) t) .nil = some b) :
    ∃ a, resolve (List.replicate n .index ++ ks) t .nil = some a ∧ b = parameters n a := by
  induction n generalizing ks b with
  | zero => exact ⟨b,read,rfl⟩
  | succ n ih =>
    simp [List.replicate_succ,implicitParams,resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,read,rfl⟩ := read
    obtain ⟨_,term,rfl⟩ := ih read
    exact ⟨_,by simpa [List.replicate_succ',List.append_assoc] using term,rfl⟩

private theorem formal_indices (n : Nat) :
    (boundIndices n).mapM (readIx (List.replicate n .index ++ [.motive])) =
      some (boundIndices n) := by
  suffices ∀ xs : List Nat, (∀ i ∈ xs, i < n) →
      (xs.map Ix.var).mapM (readIx (List.replicate n .index ++ [.motive])) = some (xs.map Ix.var)
    from this _ (by simp)
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons i xs ih =>
    intro bound
    have lt : i < n := bound i (by simp)
    have atI : readIx (List.replicate n .index ++ [.motive]) (.var i) = some (.var i) := by
      have mem : i < (List.replicate n Kind.index).length := by simpa
      simp [readIx,List.getElem?_append_left mem,List.take_append_of_le_length (Nat.le_of_lt mem),lt,
        List.take_replicate,Nat.min_eq_left (Nat.le_of_lt lt),guard]
    rw [List.map_cons,List.mapM_cons,atI,ih (fun j h => bound j (by simp [h]))]
    rfl

theorem induction_decl {d : DataBlock} {f c a t i name}
    (chosen : d.ctors[i]? = some (name,f)) (product : d.projected .induction = some t)
    (ctor : readTy [] f = some c) (elim : readTy [] t = some a) :
    ∃ body, normal a = .allMotive d.params.length (normal body) ∧
       ∀ x, ∃ p h b, Callable d.family.id d.params.length p h (normal (instMotive (normal body) x)) ∧
         Pick i d.ctors.length h b ∧
         Algebra d.family.id p (telescope f.dataRaw).1.zipIdx [] (normal c) b := by
  obtain ⟨_,first,rest,arms,rfl⟩ := DataBlock.projected_shape product
  have head := d.checkedCase.1
  have ne : d.head ≠ .atom 0 := by intro eq; rw [eq] at head; contradiction
  simp [readTy,projectedCase,resolve,guard,Option.bind_eq_some_iff,-List.map_reverse] at elim
  obtain ⟨_,⟨_,body,rfl⟩,_⟩ := elim
  obtain ⟨_,bind,rfl⟩ := read_parameters body
  obtain ⟨_,subj,_,arrows,rfl⟩ := implication (not_nat _ ne) bind
  obtain ⟨h,table,_,last,rfl⟩ := implication (table_not_nat arms) arrows
  rw [subject_nats] at subj
  obtain ⟨ys,indices,atSubj⟩ := resolve_nats head subj
  obtain rfl := Option.some.inj (last.symm.trans (projected_target _ indices))
  obtain rfl := Option.some.inj (indices.symm.trans (formal_indices d.params.length))
  obtain ⟨branch,pick,shape⟩ := algebra chosen ctor arms table
  refine ⟨_,rfl,?_⟩
  intro x
  rw [normal_instMotive]
  let π := Core.cons (fun _ : Nat => x) motiveId
  have available := callable_of atSubj (handler_fixed (by decide) arms table) π
  have selection := pick.map (normal ∘ motives π) (fun _ _ => rfl)
  simp only [Function.comp_apply,normal_motives] at selection
  have aligned := shape.substMotive π
  have stable : motives π c = c := by
    change instMotive c x = c
    have closed : weakenMotive c = c := read_fixed ctor ..
    have same := instMotive_weakenMotive c x
    rwa [closed] at same
  simp only [normal_motives,stable] at aligned
  exact ⟨_,_,_,available,selection,aligned⟩

variable {g : Graph} {Γ : Context} {k i m n slot : Nat}
  {a b c t r : Ty} {xs : List Raw} {f x : Raw} {u v : Flow} {charge : Flow → Flow}

-- Nat arguments may be quoted indices or ordinary proofs when the
-- codomain is independent. Either way the actual node is recoverable.
theorem edge_arrow {q : Kernel.Grade} (edge : Edge g Γ (arrow q a b) x t charge)
    (norm : normal (arrow q a b) = arrow q a b) :
    t = b ∧ Γ.fits a ∧ ∃ y, Node g Γ x a y ∧ charge = fun z => Flow.seq z (Quantitative.arg q y) := by
  generalize h : arrow q a b = u at edge
  cases edge with
  | app term fit =>
    obtain ⟨rfl,rfl,rfl⟩ := arrow_inj h
    exact ⟨rfl,fit,_,term,rfl⟩
  | atNat exp ix _ scope =>
    rw [normal_arrow] at norm
    have result := (arrow_inj norm).2.2
    unfold arrow at h
    split at h <;> simp at h
    obtain ⟨rfl,rfl⟩ := h
    subst a
    exact ⟨by rw [inst_weaken,result],rfl,_,
      ⟨_,_,_,exp,.natural ix,by simp [Index.check],scope,rfl⟩,rfl⟩
  | atTy | atMotive =>
    unfold arrow at h
    split at h <;> contradiction

theorem chosen_fits (picked : Pick i m a b) (fit : Γ.fits a) : Γ.fits b := by
  induction picked with
  | single => exact fit
  | first => exact (Bool.and_eq_true_iff.mp fit).1
  | next _ ih => exact ih (Bool.and_eq_true_iff.mp fit).2

theorem choose {handler : Raw} (picked : Pick i m a b) (fit : Γ.fits a)
    (typed : Typed g Γ handler a v) : Typed g Γ (CaseFlow.choose handler i m) b v := by
  induction picked generalizing handler with
  | single => exact typed
  | @first m a b =>
    obtain ⟨e,src,ok,scope,used⟩ := typed
    have right := (Bool.and_eq_true_iff.mp fit).2
    simp [CaseFlow.choose,CaseFlow.route]
    exact ⟨.fst b e,.fst src,ok,Bool.and_eq_true_iff.mpr ⟨right,scope⟩,used⟩
  | @next i m t r d _ ih =>
    obtain ⟨e,src,ok,scope,used⟩ := typed
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp fit
    have taken : Typed g Γ (.proj false handler) t v :=
      ⟨_,.snd src,ok,Bool.and_eq_true_iff.mpr ⟨left,scope⟩,used⟩
    simpa only [CaseFlow.choose,CaseFlow.route,Nat.succ_lt_succ_iff,List.replicate_succ,
      List.cons_append,List.foldl_cons] using ih right taken


theorem motive_head {op}
    (code : g.code op = some (.global slot))
    (init : Γ.lookup slot = some (.allMotive n b)) (idle : Γ.free slot)
    (sp : Spine g Γ slot [x] t u) :
    ∃ p, t = normal (instMotive b p) ∧ u = .skip ∧ Γ.fits t ∧
      Typed g Γ (.app (.atom (objectKey slot)) x) t .skip := by
  obtain ⟨_,_,_,prev,edge,rfl⟩ := Spine.pop (xs:=[]) sp
  generalize nil : ([] : List Raw) = steps at prev
  cases prev with
  | push => simp at nil
  | start hit =>
    obtain rfl := Option.some.inj (hit.symm.trans init)
    generalize eq : Ty.allMotive n b = ty at edge
    cases edge with
    | app => unfold arrow at eq; split at eq <;> contradiction
    | atNat | atTy => contradiction
    | atMotive link exp motive arity body scope =>
      obtain ⟨rfl,rfl⟩ := Ty.allMotive.inj eq
      have global : Evidence g Γ.roles (.atom (objectKey slot))
          (.localVar (Γ.roles.count .proof+slot)) :=
        .source (n:=1) (i:=op) (by simp [Graph.expand,code]) (.global code)
      exact ⟨_,rfl,rfl,Index.Scope.normal_fits (Index.Scope.instMotive_fits arity body scope),
        _,.atMotive global link exp motive,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,arity⟩,
          by simpa [Index.check,Context.lookup] using init⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,scope⟩,rfl⟩,idle _⟩

-- The checked scrutinee fixes the result address, and the same handler
-- supplies both the selected method and every pending recursive call.
theorem induction_call {d : DataBlock} {op i name f t is subject hnd motive}
    (chosen : d.ctors[i]? = some (name,f))
    (product : d.projected .induction = some t)
    (ctor : readTy [] f = some c) (elim : readTy [] t = some a)
    (code : g.code op = some (.global slot))
    (init : Γ.lookup slot = some (normal a)) (idle : Γ.free slot)
    (call : Spine g Γ slot ([motive] ++ is ++ [subject,hnd]) r u)
    (len : is.length = d.params.length) :
    ∃ p alg subj fields branch, Node g Γ subject subj fields ∧
      Calls g Γ d.family.id d.params.length p (.app (.atom (objectKey slot)) motive) hnd alg ∧
      Track p 0 subj r ∧
      Algebra d.family.id p (telescope f.dataRaw).1.zipIdx [] (normal c) branch ∧
      Typed g Γ (CaseFlow.choose hnd i d.ctors.length) branch alg ∧ Γ.fits branch ∧
      run u = run (.seq fields (.many alg)) := by
  obtain ⟨body,decl,family⟩ := induction_decl chosen product ctor elim
  rw [show [subject,hnd] = [subject] ++ [hnd] from rfl,← List.append_assoc] at call
  obtain ⟨_,_,_,prev,last,rfl⟩ := call.pop
  obtain ⟨_,_,_,pre,arg,rfl⟩ := prev.pop
  have preNorm := pre.normalized init
  have prevNorm := prev.normalized init
  rw [decl] at init
  obtain ⟨_,_,motiveSp,indices⟩ := pre.split
  obtain ⟨x,rfl,rfl,fit,opened⟩ := motive_head code init idle motiveSp
  obtain ⟨p,h,b,ready,selection,arm⟩ := family x
  have view := ready
  obtain ⟨codeBody,start,nf,spec⟩ := view
  rw [← len] at start
  rw [start] at indices
  obtain ⟨ys,count,rfl,silent⟩ := indices.indices nf
  obtain ⟨s,target,_,typed,eq⟩ := spec ys (count.trans len)
  rw [eq] at arg preNorm
  obtain ⟨rfl,_,fields,read,rfl⟩ := edge_arrow arg preNorm
  obtain ⟨rfl,scope,alg,entry,rfl⟩ := edge_arrow last prevNorm
  refine ⟨p,alg,s,fields,b,read,⟨_,h,ready,fit,opened,entry⟩,typed,arm,?_,chosen_fits selection scope,?_⟩
  · obtain ⟨_,_,_,exp,src,ok,valid,rfl⟩ := entry
    exact choose selection scope ⟨_,.source exp src,ok,valid,rfl⟩
  · funext budget
    simp [Quantitative.arg,run,silent]

#print axioms induction_decl
#print axioms induction_call
end No.EventText.MixedReduct
