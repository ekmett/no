import PlanAbstract
import PlanMarkers
import IndexApply

/- A motive over a natural telescope can be sampled at any ordered list
   of ambient indices. Each marker reads its own source-order slot from
   that list. Existing ambient variables stay outside the telescope. -/
namespace No.Pattern.Tower
open Index

def close : Nat → Ty → Ty
  | 0, b => b
  | k+1, b => .pi .zero (close k b)

-- Keep each family observation with its own ordered argument slots.
-- The occurrences are separate operands even when their types agree.
inductive Field where
  | marker (key slot : Nat)
  | sample (selection : List Nat)

def Field.reference : Field → Option (Nat × Nat)
  | .marker key j => some (key,j)
  | .sample _ => none

def refs (ds : List Field) := ds.filterMap Field.reference

def samples : List Field → List (List Nat)
  | [] => []
  | .sample sel :: ds => sel :: samples ds
  | .marker .. :: ds => samples ds

def mapped (ds : List Field) (xs : List Ix) (p : List Nat → Ty) : List Ty :=
  ds.filterMap fun
    | .marker key j => xs[j]?.map (Ty.pred key)
    | .sample sel => some (p sel)

def domains (ds : List Field) (xs : List Ix) (p : Ty) :=
  mapped ds xs (fun _ => p)

def chain (link : Ty → Ty → Ty) (ds : List Field) (xs : List Ix) (p : List Nat → Ty) (t : Ty) :=
  (mapped ds xs p).foldr link t

-- The declaration chooses the order and arity of the family
-- application. Only these positions are abstracted at readback.
def arguments (order : List Nat) (xs : List α) := order.filterMap (xs[·]?)

theorem arguments_map (order : List Nat) (xs : List α) (f : α → β) :
    arguments order (xs.map f) = (arguments order xs).map f := by
  induction order with
  | nil => rfl
  | cons i is ih =>
    unfold arguments at *
    simp only [List.filterMap_cons,ih]
    rw [List.getElem?_map]
    cases xs[i]? <;> rfl

theorem arguments_subset (order : List Nat) (xs : List α) : arguments order xs ⊆ xs := by
  intro x h
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hit

theorem arguments_length {order : List Nat} {xs : List α}
    (valid : ∀ i ∈ order, i < xs.length) : (arguments order xs).length = order.length := by
  induction order with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    simpa [arguments,List.getElem?_eq_getElem head] using ih tail

theorem arguments_nodup {order : List Nat} {xs : List α}
    (injective : order.Nodup) (distinct : xs.Nodup) :
    (arguments order xs).Nodup := by
  induction order with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp injective
    unfold arguments at *
    rw [List.filterMap_cons]
    cases found : xs[i]? with
    | none => exact ih more
    | some a =>
      refine List.nodup_cons.mpr ⟨?_,ih more⟩
      intro h
      obtain ⟨j,mem,hit⟩ := List.mem_filterMap.mp h
      have eq := List.getElem?_inj (List.getElem?_eq_some_iff.mp found).choose distinct (found.trans hit.symm)
      exact fresh (eq ▸ mem)

def body (ds : List Field) (k : Nat) (goal : Ty) :=
  let xs := boundIndices k
  close k (chain (.arr .one) ds xs (fun sel => .motive 0 (arguments sel xs)) (ren (· + k) id (weakenMotive goal)))

-- Only marker positions participate in the lexical permutation.
-- Every sample, including a repeated one, remains a full operand.
theorem arranged (ds : List Field) (xs : List Nat) (p : List Nat → Ty) :
    (mapped ds (xs.map Ix.var) p).Perm
      ((samples ds).map p ++ (Markers.project (refs ds) xs).map Markers.render) := by
  induction ds with
  | nil => exact .refl _
  | cons d ds ih =>
    cases d with
    | sample sel =>
      simp only [mapped,List.filterMap_cons,refs,Field.reference,samples,List.map_cons,List.cons_append]
      exact ih.cons (p sel)
    | marker key j =>
      simp only [mapped,List.filterMap_cons,refs,Field.reference,samples,Markers.project]
      rw [List.getElem?_map]
      cases h : xs[j]? with
      | none => exact ih
      | some i => exact (ih.cons (Ty.pred key (.var i))).trans List.perm_middle.symm

theorem arranged_const (ds : List Field) (xs : List Nat) (p : Ty) :
    (domains ds (xs.map Ix.var) p).Perm
      (List.replicate (ds.countP (fun f => f.reference.isNone)) p ++
        (Markers.project (refs ds) xs).map Markers.render) := by
  have count : (samples ds).length = ds.countP (fun f => f.reference.isNone) := by
    induction ds with
    | nil => rfl
    | cons d ds ih => cases d <;> simp [samples,Field.reference,ih]
  simpa only [domains,List.map_const',count] using arranged ds xs (fun _ => p)

def apply : List Ix → Ty → Option Ty
  | [], t => some t
  | x::xs, .pi .zero b => apply xs (normal (inst b x))
  | _, _ => none

-- Keep the ambient substitution explicit. Each application consumes
-- one outer binder and extends the environment for every later index.
private theorem consume (xs : List Ix) (π : MotiveSub) (σ : Nat → Ix) (b : Ty) :
    apply xs (normal (motives π (Index.map σ (close xs.length b)))) =
      some (normal (motives π (Index.map (extend xs σ) b))) := by
  induction xs generalizing σ with
  | nil => rfl
  | cons x xs ih =>
    let t := close xs.length b
    have step : inst (Index.map (lift σ) t) x = Index.map (Core.cons x σ) t := by
      unfold inst Index.map
      rw [mixed_comp]
      have eq : replace (Core.cons x Ix.var) ∘ lift σ = Core.cons x σ :=
        replace_liftSub [x] σ
      rw [eq]; rfl
    have commute : motives π (inst (Index.map (lift σ) t) x) =
        inst (motives (fun i k => liftFree k (π i k)) (Index.map (lift σ) t)) x :=
      instMany_motives π _ [x]
    change apply xs (normal (inst (normal (motives (fun i k => liftFree k (π i k))
      (Index.map (lift σ) t))) x)) = _
    rw [normal_inst,← commute,step]
    exact ih (Core.cons x σ)

theorem apply_close (xs : List Ix) (p b : Ty) :
    apply xs (normal (instMotive (close xs.length b) p)) =
      some (normal (instMotive (instMany b xs) p)) := by
  have eq : Index.map Ix.var (close xs.length b) = close xs.length b :=
    instMany_nil _
  unfold instMotive instMany
  rw [← eq,consume]

-- Transport the telescope in declaration order. Specializing a sample
-- to nat turns its arrow into a binder over the entire remaining chain.
private theorem through (f : Ty → Ty) (g : Ix → Ix) (link : Ty → Ty → Ty)
    (arr : ∀ a b, f (.arr .one a b) = link (f a) (f b))
    (pred : ∀ k i, f (Ty.pred k i) = Ty.pred k (g i)) (ds xs p t) :
    f (chain (.arr .one) ds xs p t) = chain link ds (xs.map g) (fun sel => f (p sel)) (f t) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | sample sel => exact (arr (p sel) _).trans (congrArg (link (f (p sel))) ih)
    | marker key j =>
      unfold chain mapped at *
      simp only [List.filterMap_cons]
      rw [List.getElem?_map]
      cases hit : xs[j]? with
      | none => exact ih
      | some i =>
        simp only [Option.map_some,List.foldr_cons]
        rw [arr,pred,ih]

private theorem chain_congr (link ds xs t) {p q : List Nat → Ty}
    (same : ∀ sel ∈ samples ds, p sel = q sel) :
    chain link ds xs p t = chain link ds xs q t := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | sample sel =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
      change link (p sel) (chain link ds xs p t) = link (q sel) (chain link ds xs q t)
      rw [head,ih tail]
    | marker key j =>
      have tail := ih same
      unfold chain mapped at tail ⊢
      simp only [List.filterMap_cons]
      cases xs[j]? with
      | none => exact tail
      | some x => exact congrArg (link (Ty.pred key x)) tail

theorem specialized (ds) (order xs : List Nat) {p goal : Ty}
    (q : List Nat → Ty) (hp : ∀ sel ∈ samples ds, normal (q sel) = q sel) (hg : normal goal = goal)
    (same : ∀ sel ∈ samples ds, abstractMotive (arguments order xs) p =
      abstractMotive (arguments sel xs) (q sel)) :
    let ys := xs.map Ix.var
    apply ys (normal (instMotive (body ds xs.length goal) (abstractMotive (arguments order xs) p))) =
      some (chain (arrow .one) ds ys q goal) := by
  let ys := xs.map Ix.var
  let slots := boundIndices ys.length
  have atSlots :
      instMany (chain (.arr .one) ds slots (fun sel => .motive 0 (arguments sel slots))
        (ren (· + ys.length) id (weakenMotive goal))) ys =
        chain (.arr .one) ds ys (fun sel => .motive 0 (arguments sel ys)) (weakenMotive goal) := by
    rw [instMany,through (Index.map (extend ys Ix.var)) (replace (extend ys Ix.var)) (.arr .one)
      (fun _ _ => rfl) (fun _ _ => rfl)]
    change chain (.arr .one) ds (slots.map (replace (extend ys Ix.var)))
      (fun sel => .motive 0 ((arguments sel slots).map (replace (extend ys Ix.var))))
      (instMany (ren (· + ys.length) id (weakenMotive goal)) ys) = _
    simp only [← arguments_map,slots,boundIndices_replace,instMany_weaken]
  dsimp only [body]
  rw [← show ys.length = xs.length from List.length_map _,apply_close,atSlots]
  let motive := abstractMotive (arguments order xs) p
  refine congrArg some ((through (fun t => normal (instMotive t motive))
    Ix.normal (arrow .one) (fun _ _ => rfl) (fun _ _ => rfl) ds ys
    (fun sel => .motive 0 (arguments sel ys)) (weakenMotive goal)).trans ?_)
  change chain (arrow .one) ds (ys.map Ix.normal)
    (fun sel => normal (instMany motive (arguments sel ys)))
    (normal (instMotive (weakenMotive goal) motive)) = _
  have vars : ys.map Ix.normal = ys := by simp [ys,List.map_map,Function.comp_def,Ix.normal]
  rw [instMotive_weakenMotive,hg,vars]
  apply chain_congr
  intro sel hit
  unfold motive ys
  rw [same sel hit,arguments_map,inst_abstractMotive,hp sel hit]

-- The first marker crosses one new index binder, the second marker
-- and the ambient motive cross two.
example :
    let t := body [.sample [0,1],.marker 4 0,.sample [1,0],.marker 7 1] 2 (.motive 0 [.var 1])
    apply [.var 2,.var 0] (normal (instMotive t (.base .nat))) =
      some (.pi .one (.arr .one (Ty.pred 4 (.var 3)) (.pi .one
        (.arr .one (Ty.pred 7 (.var 2)) (.motive 0 [.var 3]))))) := rfl

-- The middle name is not a formal. It remains an ambient reference.
example :
    let selected := arguments [2,0] [4,3,1]
    abstractMotive selected (.motive 0 [.var 4,.var 3,.var 1]) =
      .motive 0 [.var 0,.var 5,.var 1] := rfl

#print axioms arguments_subset
#print axioms arguments_length
#print axioms arguments_nodup
#print axioms arranged
#print axioms arranged_const
#print axioms apply_close
#print axioms specialized

end No.Pattern.Tower
