import CaseConversion
import IndexBounds

/- Structural operations shared by the LF graph readers and by
   substitution under checked algebra applications. -/
namespace No.EventText
open Explicit (Raw)

-- The chosen binder prefix must be visible before substitution.
-- A function supplied as a field cannot introduce the next binder.
def strip : Nat → Raw → Option Raw
  | 0,t => some t
  | n+1,.lam t => strip n t
  | _,_ => none

theorem strip_exact {n t b} (ok : strip n t = some b) : t = closeLams n b := by
  induction n generalizing t with
  | zero => exact Option.some.inj ok
  | succ n ih =>
    cases t <;> try contradiction
    exact congrArg Raw.lam (ih ok)

#print axioms strip_exact

namespace CoreReduct
open Eliminators (apps instantiate lift)

-- Compute the size of the open result before copying any argument.
-- A local under the handler body still occupies one variable node.
open Index.Dimensions (Dim next join)

private def extent (weights : List Dim) (d : Nat) : Raw → Dim
  | .var i => if i < d then (1,1) else weights[i-d]?.getD (1,1)
  | .pi _ a b => join (extent weights d a) (extent weights (d+1) b)
  | .lam b => next (extent weights (d+1) b)
  | .proj _ x | .inj _ x | .neg x => next (extent weights d x)
  | .app x y | .ann x y | .both x y | .pair x y | .cut x y | .counter x y | .unpack x y =>
    join (extent weights d x) (extent weights d y)
  | .cases x y z =>
    let a := extent weights d x
    let b := extent weights d y
    let c := extent weights d z
    (a.1+b.1+c.1+1,max a.2 (max b.2 c.2)+1)
  | _ => (1,1)

def dimensions := extent [] 0

private theorem lift_size (x : Raw) (n d k) : extent [] k (lift n d x) = dimensions x := by
  suffices ∀ j, extent [] (j+k) (lift n d x) = extent [] j x by simpa [dimensions] using this 0
  intro j
  induction x generalizing d j with
  | var i => by_cases low : i < d <;> simp [lift,low,extent]
  | _ => simp_all [extent,lift,show ∀ i, i+k+1=i+1+k by omega]

private theorem size_exact (env : List Raw) (b : Raw) (d k) :
    extent [] k (instantiate env d b) = extent (env.map dimensions) d b := by
  induction b generalizing d k with
  | var i =>
    by_cases low : i < d
    · simp [instantiate,extent,low]
    · rw [instantiate,if_neg low,lift_size,extent,if_neg low,List.getElem?_map,Eliminators.read]
      cases env[i-d]? <;> simp [dimensions,extent]
  | _ => simp_all [extent,instantiate]

-- Later fields stay pending when only a prefix is consumed.
-- Count their complete applications before expanding any copies.
private def pending (initial : Dim) (xs : List Raw) :=
  xs.foldl (fun acc t => join acc (dimensions t)) initial

private theorem pending_apps (t : Raw) (xs) :
    dimensions (apps t xs) = pending (dimensions t) xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x _ ih => exact ih (.app t x)

def fitsFields (b : Raw) (xs : List Raw) (rest : List Raw := []) : Bool :=
  let (size,depth) := pending (extent (xs.reverse.map dimensions) 0 b) rest
  size ≤ 32768 && depth ≤ 256

theorem fitsFields_iff (b xs) (rest : List Raw := []) : fitsFields b xs rest ↔
    let out := dimensions (apps (instantiate xs.reverse 0 b) rest)
    out.1 ≤ 32768 ∧ out.2 ≤ 256 := by
  rw [pending_apps]
  simp [fitsFields,dimensions,size_exact]

-- Charge the enclosing lambdas as well as every use of each argument.
-- Dimensions count the full tree even for a heavily shared input DAG.
def fitsClosed (binders : Nat) (body : Raw) (xs : List Raw) : Bool :=
  let (size,depth) := extent (xs.reverse.map dimensions) 0 body
  size + binders ≤ 32768 && depth + binders ≤ 256

theorem fitsClosed_iff (n body xs) : fitsClosed n body xs ↔
    let out := dimensions (closeLams n (instantiate xs.reverse 0 body))
    out.1 ≤ 32768 ∧ out.2 ≤ 256 := by
  let raw := extent (xs.reverse.map dimensions) 0 body
  have size (k : Nat) : ∀ j,
      extent [] j (closeLams k (instantiate xs.reverse 0 body)) = (raw.1+k,raw.2+k) := by
    induction k with
    | zero => intro j; exact size_exact _ _ _ _
    | succ k ih =>
      intro j
      rw [closeLams,extent,ih]; rfl
  simp only [dimensions,size]
  simp [fitsClosed,raw,dimensions]

theorem fitsClosed.fits {n body xs} (hit : fitsClosed n body xs) : fitsFields body xs := by
  simp [fitsClosed,fitsFields,pending] at *
  omega

#print axioms fitsClosed_iff
#print axioms fitsFields_iff
end CoreReduct
end No.EventText
