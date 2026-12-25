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

def spine (refs : List (Nat × Nat)) (xs : List Ix) (tail : Ty) :=
  (Markers.project refs xs).foldr (fun r b => Ty.arr .one (Ty.pred r.1 r.2) b) tail

def body (refs : List (Nat × Nat)) (k : Nat) (goal : Ty) :=
  close k (spine refs (boundIndices k)
    (.arr .one (.motive 0 (boundIndices k)) (ren (· + k) id (weakenMotive goal))))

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

private theorem map_spine (σ : Nat → Ix) (refs xs t) :
    Index.map σ (spine refs xs t) =
      spine refs (xs.map (replace σ)) (Index.map σ t) := by
  unfold spine
  rw [Markers.project_map]
  induction Markers.project refs xs with
  | nil => rfl
  | cons r _ ih =>
    exact congrArg (Ty.arr .one (Ty.pred r.1 (replace σ r.2))) ih

private theorem normal_spine (π : MotiveSub) (refs xs t) :
    normal (motives π (spine refs xs t)) =
      spine refs (xs.map Ix.normal) (normal (motives π t)) := by
  unfold spine
  rw [Markers.project_map]
  induction Markers.project refs xs with
  | nil => rfl
  | cons r _ ih => exact congrArg (Ty.arr .one (Ty.pred r.1 r.2.normal)) ih

theorem specialized (refs) (xs : List Nat) {p goal : Ty}
    (hp : normal p = p) (hg : normal goal = goal) :
    apply (xs.map Ix.var) (normal (instMotive (body refs xs.length goal) (abstractMotive xs p))) =
      some (spine refs (xs.map Ix.var) (arrow .one p goal)) := by
  let ys := xs.map Ix.var
  have atSlots :
      instMany (spine refs (boundIndices ys.length) (.arr .one
        (.motive 0 (boundIndices ys.length)) (ren (· + ys.length) id (weakenMotive goal)))) ys =
        spine refs ys (.arr .one (.motive 0 ys) (weakenMotive goal)) := by
    rw [instMany,map_spine,boundIndices_replace]
    change spine refs ys (.arr .one (.motive 0
      ((boundIndices ys.length).map (replace (extend ys Ix.var))))
      (instMany (ren (· + ys.length) id (weakenMotive goal)) ys)) = _
    rw [boundIndices_replace,instMany_weaken]
  have finish : instMotive (.arr .one (.motive 0 ys) (weakenMotive goal)) (abstractMotive xs p) =
      .arr .one p goal := by
    change Ty.arr .one (instMany (abstractMotive xs p) (xs.map Ix.var))
      (instMotive (weakenMotive goal) (abstractMotive xs p)) = _
    rw [inst_abstractMotive,instMotive_weakenMotive]
  rw [body,← show ys.length = xs.length from List.length_map _,apply_close,atSlots]
  unfold instMotive at finish ⊢
  rw [normal_spine,finish,normal,hp,hg]
  simp [ys,List.map_map,Function.comp_def,Ix.normal]

-- The second slot is used twice, on either side of another family.
-- The ambient motive survives the final natural-domain specialization.
example :
    let t := body [(7,1),(4,0),(7,1)] 2 (.motive 0 [.var 1])
    apply [.var 2,.var 0] (normal (instMotive t (.base .nat))) =
      some (.arr .one (Ty.pred 7 (.var 0)) (.arr .one (Ty.pred 4 (.var 2))
        (.arr .one (Ty.pred 7 (.var 0)) (.pi .one (.motive 0 [.var 2]))))) := rfl

#print axioms apply_close
#print axioms specialized

end No.Pattern.Tower
