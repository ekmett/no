import ChildIndex
import InductionAlgebra

/- The same motive-specialized induction operator can be applied to
   every actual child of the constructor. Substitute the child's own
   indices into the complete product, leaving the algebra unchanged. -/
namespace No.EventText.MixedReduct
open CasePrefix Index IndexPositive IndexEvents Usage
open Explicit (Raw)
open Eliminators (apps)

def parameters : Nat → Ty → Ty
  | 0,b => b
  | n+1,b => .pi .zero (parameters n b)

theorem parameters_normal (n b) : normal (parameters n b) = parameters n (normal b) := by
  induction n <;> simp_all [parameters,normal]

private theorem parameters_map (n σ b) :
    Index.map σ (parameters n b) = parameters n (Index.map (liftSub n σ) b) := by
  have go (n σ) : liftSub n (lift σ) = liftSub (n+1) σ := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg lift ih
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [parameters,parameters]
    exact congrArg (Ty.pi .zero) ((ih (lift σ)).trans (by rw [go]))

private def underIndices (n : Nat) (π : MotiveSub) :=
  fun i m => renAll (liftMany m (· + n)) id id (π i m)

private theorem parameters_motives (n π b) :
    motives π (parameters n b) = parameters n (motives (underIndices n π) b) := by
  induction n generalizing π with
  | zero =>
    have eq : underIndices 0 π = π := by
      funext i k
      change renAll (liftMany k id) id id (π i k) = _
      rw [liftMany_id,renAll_id]
    rw [eq]; rfl
  | succ n ih =>
    have eq : underIndices n (fun i m => liftFree m (π i m)) = underIndices (n+1) π := by
      funext i m
      simp only [underIndices,liftFree,ren,renAll_comp,liftMany_comp]
      rw [show (· + n) ∘ Nat.succ = (· + (n+1)) from by funext i; simp; omega]
      rfl
    rw [parameters,motives,ih,eq]
    rfl

private theorem instantiate_cons (x : Ix) (xs : List Ix) (b : Ty) :
    instMany (Index.map (liftSub xs.length (Core.cons x Ix.var)) b) xs =
      instMany b (x::xs) := by
  unfold instMany Index.map
  rw [mixed_comp,replace_liftSub]
  rfl

def Callable (key n : Nat) (p : MotiveBody) (h t : Ty) : Prop :=
  ∃ b, t = parameters n b ∧ normal b = b ∧ ∀ xs : List Ix, xs.length = n →
    ∃ a r, At key a (natArgs (xs.map Ix.normal)) ∧ Track p 0 a r ∧
      normal (instMany b xs) = arrow .one a (arrow .many h r)

private theorem map_at {key a xs} (head : At key a (natArgs (boundIndices xs.length))) :
    At key (instMany a xs) (natArgs xs) := by
  have eq : (natArgs (boundIndices xs.length)).mixed (Index.extend xs Ix.var) Ty.tvar =
      natArgs xs := by rw [CasePrefix.args_mixed,boundIndices_replace]
  generalize natArgs (boundIndices xs.length) = as at head eq
  cases head
  · rw [← eq]; exact .atom (by assumption)
  · rw [← eq]; exact .family (by assumption)

theorem callable_of {key n t h} (head : At key t (natArgs (boundIndices n)))
    (fixed : ∀ ν, renAll ν id id h = h) (π : MotiveSub) :
    Callable key n (liftMotives π (motiveId 0)) (normal (motives π h))
      (normal (motives π (parameters n (.arr .one t (.arr .many h (.motive 0 (boundIndices n))))))) := by
  rw [parameters_motives,parameters_normal]
  refine ⟨_,rfl,normal_idem _,?_⟩
  intro xs len
  subst n
  unfold underIndices
  rw [normal_instMany,← instMany_motives]
  have independent : instMany h xs = h := by
    simpa only [ren,fixed] using instMany_weaken h xs
  have motive : instMany (.motive 0 (boundIndices xs.length)) xs = .motive 0 xs := by
    simp [instMany,Index.map,mixed,boundIndices_replace]
  have atSubj := map_at (xs:=xs) head
  have addr : At key (normal (motives π (instMany t xs))) (natArgs (xs.map Ix.normal)) := by
    generalize instMany t xs = a at atSubj ⊢
    generalize eq : natArgs xs = as at atSubj
    cases atSubj with
    | atom =>
      have same : xs = [] := args_eq (ys:=[]) eq
      subst xs
      exact .atom (by assumption)
    | family =>
      rw [← eq,motives,CasePrefix.args_motives,normal,args_nf]
      exact .family (by assumption)
  have follows := (Track.closed atSubj 0).substMotive π
  rw [normal_motives,normal_motives] at follows
  refine ⟨_,_,addr,follows,?_⟩
  change normal (motives π (.arr .one (instMany t xs) (.arr .many (instMany h xs)
    (instMany (.motive 0 (boundIndices xs.length)) xs)))) = _
  rw [independent,motive]
  rfl


inductive SpineSuffix (g : Graph) (Γ : Context) : List Raw → Ty → Flow → Ty → Flow → Prop
  | nil : SpineSuffix g Γ [] a v a v
  | cons : Edge g Γ a x b charge → SpineSuffix g Γ xs b (charge v) d w →
      SpineSuffix g Γ (x::xs) a v d w

variable {g : Graph} {Γ : Context} {i key n : Nat}
  {a b c t r h : Ty} {u v w : Flow} {xs ys : List Raw} {x f : Raw} {charge : Flow → Flow}

private theorem SpineSuffix.snoc (l : SpineSuffix g Γ xs a u b v) (e : Edge g Γ b x c charge) :
    SpineSuffix g Γ (xs ++ [x]) a u c (charge v) := by
  induction l with
  | nil => exact .cons e .nil
  | cons edge _ ih => exact .cons edge (ih e)

theorem Spine.split (sp : Spine g Γ i (xs ++ ys) a u) :
    ∃ b v, Spine g Γ i xs b v ∧ SpineSuffix g Γ ys b v a u := by
  rw [← List.reverse_reverse ys] at sp ⊢
  generalize ys.reverse = rev at sp ⊢
  induction rev generalizing a u with
  | nil => exact ⟨_,_,by simpa using sp,.nil⟩
  | cons y ys ih =>
    rw [List.reverse_cons] at sp ⊢
    rw [← List.append_assoc] at sp
    obtain ⟨_,_,_,pref,last,rfl⟩ := sp.pop
    obtain ⟨_,_,head,suffix⟩ := ih pref
    exact ⟨_,_,head,suffix.snoc last⟩

private theorem parameter_step (n b x) :
    normal (inst (parameters n b) x) =
      parameters n (normal (Index.map (liftSub n (Core.cons x Ix.var)) b)) := by
  rw [inst,parameters_map,parameters_normal]

private theorem erase_index
    (edge : Edge g Γ (.pi .zero a) x b charge) (norm : normal a = a) :
    ∃ y, b = normal (inst a y) ∧ ∀ u, run (charge u) = run u := by
  generalize eq : Ty.pi .zero a = src at edge
  cases edge with
  | atTy | atMotive => contradiction
  | atNat =>
    obtain ⟨_,rfl⟩ := Ty.pi.inj eq
    subst_vars
    exact ⟨_,rfl,by intro u; funext r; simp [Quantitative.arg,run]⟩
  | app =>
    unfold arrow at eq
    split at eq <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Ty.pi.inj eq
    rw [weaken,normal_ren] at norm
    have same := congrArg (fun t => inst t (.lit 0)) norm
    change inst (weaken _) _ = inst (weaken _) _ at same
    simp only [inst_weaken] at same
    exact ⟨.lit 0,by rw [inst_weaken,same],by intro u; funext r; simp [Quantitative.arg,run]⟩

theorem SpineSuffix.indices (sp : SpineSuffix g Γ xs (parameters xs.length b) u t v)
    (nf : normal b = b) :
    ∃ ys : List Ix, ys.length = xs.length ∧ t = normal (instMany b ys) ∧ run v = run u := by
  induction xs generalizing b u with
  | nil =>
    cases sp
    exact ⟨[],rfl,by rw [instMany_nil,nf]; rfl,rfl⟩
  | cons x xs ih =>
    cases sp with
    | cons edge rest =>
      obtain ⟨_,rfl,free⟩ := erase_index edge (by rw [parameters_normal,nf])
      rw [parameter_step] at rest
      obtain ⟨ys,len,same,flow⟩ := ih rest (normal_idem _)
      rw [normal_instMany,← len,instantiate_cons] at same
      exact ⟨_::ys,by simp [len],same,flow.trans (free _)⟩

private theorem Quotes.normal {ys} (quoted : Quotes Γ.roles xs ys) : ys.map Ix.normal = ys := by
  induction quoted with
  | nil => rfl
  | cons q _ ih =>
    obtain ⟨_,_,_,_,rfl⟩ := q
    simp [ih,Ix.normal_idem]

private theorem injective_at {xs} (x : At key a xs) (y : At key b xs) : a = b := by
  cases x <;> cases y <;> grind

private theorem apply_indices {ys}
    (quoted : Quotes Γ.roles xs ys) (head : Typed g Γ f (parameters ys.length b) u)
    (fit : Γ.fits (parameters ys.length b)) (nf : normal b = b) :
    ∃ v, Typed g Γ (apps f xs) (normal (instMany b ys)) v ∧
      Γ.fits (normal (instMany b ys)) ∧ run v = run u := by
  induction quoted generalizing b u f with
  | nil =>
    rw [instMany_nil,nf]
    exact ⟨u,head,fit,rfl⟩
  | @cons x u' xs ys quote _ ih =>
    have inside : u'.fits Γ.indices := quote.fits
    obtain ⟨x,y,rfl,read,rfl⟩ := quote
    obtain ⟨e,src,ok,scope,rfl⟩ := head
    let a := parameters ys.length b
    change a.fitsIn Γ.motives Γ.types (Γ.indices+1) at fit
    have next : Typed g Γ (.app f (indexRaw x)) (normal (inst a y.normal))
        (.seq (e.flow Γ.grades) (.erased (y.normal.flow Γ.grades))) :=
      ⟨_,.derived src read,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit,scope⟩,inside⟩,rfl⟩
    have lower := Index.Scope.normal_fits (Index.Scope.inst_fits fit inside)
    unfold a at next lower
    rw [parameter_step] at next lower
    obtain ⟨v,result,valid,same⟩ := ih next lower (normal_idem _)
    rw [normal_instMany,instantiate_cons] at result valid
    refine ⟨_,result,valid,same.trans ?_⟩
    funext budget
    simp [run]


-- Keep the actual partially applied operator and handler. Their proof
-- evidence is reused verbatim for every recursive occurrence.
def Calls (g : Graph) (Γ : Context) (key arity : Nat) (p : MotiveBody)
    (op handler : Raw) (alg : Flow) : Prop :=
  ∃ t h, Callable key arity p h t ∧ Γ.fits t ∧ Typed g Γ op t .skip ∧ Node g Γ handler h alg

theorem Calls.child {p : MotiveBody} {op handler alg child ys}
    (calls : Calls g Γ key n p op handler alg)
    (quoted : Quotes Γ.roles xs ys) (len : xs.length = n)
    (address : At key a (natArgs ys))
    (node : Node g Γ child a u) (target : Track p 0 a r) :
    ∃ v, Typed g Γ (apps op (xs ++ [child,handler])) r v ∧
      (run alg [] = some [] → run v = run u) := by
  obtain ⟨_,h,⟨body,rfl,nf,spec⟩,scope,head,entry⟩ := calls
  have eq := quoted.length.symm.trans len
  clear len
  subst n
  obtain ⟨subj,output,hit,result,goal⟩ := spec ys rfl
  rw [quoted.normal] at hit
  obtain rfl := injective_at hit address
  obtain rfl := result.unique target
  obtain ⟨v,typed,valid,used⟩ := apply_indices quoted head scope nf
  rw [goal] at typed valid
  obtain ⟨e,src,ok,fit,rfl⟩ := typed
  obtain ⟨_,_,x,exp,read,checked,closed,rfl⟩ := node
  obtain ⟨_,_,y,algExp,algRead,algChecked,algClosed,rfl⟩ := entry
  have call : Evidence g Γ.roles _ _ := .app (q:=.one) (a:=subj) src (.source exp read)
  refine ⟨.seq (.seq (e.flow Γ.grades) (x.flow Γ.grades)) (.many (y.flow Γ.grades)),?_,?_⟩
  · rw [apps,List.foldl_append]
    exact ⟨_,.app (q:=.many) (a:=h) call (.source algExp algRead),Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨ok,checked⟩,algChecked⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨arrow_left (arrow_right valid),Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨arrow_left valid,fit⟩,closed⟩⟩,algClosed⟩,rfl⟩
  · intro usable
    funext budget
    simp [run,used,usable]

#print axioms callable_of
#print axioms SpineSuffix.indices
#print axioms Calls.child
end No.EventText.MixedReduct
