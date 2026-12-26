import GoldExtend

/- Count the array operations of a single transform. A plan is shared
   between the two children of every stage. Each child computes its
   own butterflies but the twiddle vector is built just once. -/
namespace No.SimulationTransform
set_option autoImplicit false

structure Work where
  leaves : Nat
  scaled : Nat
  outputs : Nat
  twiddles : Nat
  deriving DecidableEq, Repr

instance : Zero Work := ⟨⟨0,0,0,0⟩⟩
instance : Add Work := ⟨fun a b =>
  ⟨a.leaves+b.leaves,a.scaled+b.scaled,a.outputs+b.outputs,a.twiddles+b.twiddles⟩⟩

def Work.times (w : Work) (n : Nat) : Work :=
  ⟨n*w.leaves,n*w.scaled,n*w.outputs,n*w.twiddles⟩

def profile (k : Nat) : Work := ⟨2^k,k*2^k/2,k*2^k,2^k-1⟩
def tableProfile (k : Nat) := profile k + profile (k+2)

variable {F : Type} [Lean.Grind.Field F] {E : Type} [Lean.Grind.Field E]

-- Read each leaf once. Each stage builds its scaled odd terms before
-- the output array. Charge the lengths of the two arrays actually built.
@[specialize scale plus minus]
def run (scale : E → F → E) (plus minus : E → E → E) (v : Nat → E) :
    FastExtend.Plan F → Nat → Nat → Array E × Work
  | .leaf,i,_ => (#[v i],⟨1,0,0,0⟩)
  | .stage n weights child,i,d =>
    let (even,a) := run scale plus minus v child i (2*d)
    let (odd,b) := run scale plus minus v child (i+d) (2*d)
    let terms := Array.ofFn fun j : Fin n =>
      scale (odd[j.val]?.getD 0) (weights[j.val]?.getD 0)
    let out := Array.ofFn fun r : Fin (n*2) =>
      let j := r.val % n
      let x := even[j]?.getD 0
      let y := terms[j]?.getD 0
      if r.val < n then plus x y else minus x y
    (out,⟨a.leaves+b.leaves,a.scaled+b.scaled+terms.size,
      a.outputs+b.outputs+out.size,a.twiddles+weights.size⟩)

def transform (k : Nat) (g : F) (v : Nat → F) :=
  run (fun x z => z*x) (·+·) (·-·) v (FastExtend.plan k g) 0 1

attribute [local instance] Lean.Grind.Semiring.natCast

def table (k : Nat) (h G s : F) (v : Nat → F) :=
  let n : Nat := 2^k
  let (inverse,a) := transform k h v
  let scale := (n : F)⁻¹
  let twist := FastExtend.powers s n 1 #[]
  let (out,b) := transform (k+2) G fun i =>
    if i < n then inverse[i]?.getD 0 * scale * twist[i]?.getD 0 else 0
  (out,a+b)

open EarlyGeometry (depth h shift outer)
open Goldilocks (encoding)

def goldTable (P : Nat) (v : Nat → GoldCubic.E) :=
  let k := depth P
  let n : Nat := 2^k
  let apply := run GoldExtend.scale GoldExtend.plusE GoldExtend.minusE
  let (inverse,a) := apply v (GoldExtend.plan k (h encoding P)) 0 1
  let twist := FastExtend.powers (shift encoding) n 1 #[]
  let factor := (encoding.cast n)⁻¹
  let twisted := fun i =>
    if i < n then GoldExtend.scale (inverse[i]?.getD 0) (factor * twist[i]?.getD 0) else 0
  let (out,b) := apply twisted (GoldExtend.plan (k+2) (outer encoding P)) 0 1
  (out,a+b)

private theorem pairs (k : Nat) : 2*(k*2^k/2) = k*2^k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem size (g : F) (n : Nat) (x : F) (a : Array F) :
    (FastExtend.powers g n x a).size = a.size+n := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih => rw [FastExtend.powers,ih,Array.size_push]; omega

theorem run_eq (scale : E → F → E) (plus minus : E → E → E) (v : Nat → E)
    (k : Nat) (g : F) (i d : Nat) :
    run scale plus minus v (FastExtend.plan k g) i d =
    (FastExtend.run scale plus minus v (FastExtend.plan k g) i d,profile k) := by
  induction k generalizing g i d with
  | zero => rfl
  | succ k ih =>
    unfold FastExtend.run at ih ⊢
    rw [FastExtend.plan,run,ih,ih,FastExtend.runWith]
    simp only [Prod.mk.injEq,true_and,profile,Work.mk.injEq,Array.size_ofFn]
    have tw : (FastExtend.powers g (2^k) 1 #[]).size = 2^k := by
      simp [size]
    rw [tw,Nat.pow_succ,← Nat.mul_assoc,Nat.succ_mul]
    have := Nat.two_pow_pos k
    have := pairs k
    omega

theorem transform_eq (k : Nat) (g : F) (v : Nat → F) :
    transform k g v = (FastExtend.transform k g v,profile k) :=
  run_eq ..

theorem table_eq (k : Nat) (h G s : F) (v : Nat → F) :
    table k h G s v = (FastExtend.table k h G s v,tableProfile k) := by
  simp only [table,transform_eq]
  rfl

theorem goldTable_eq (P : Nat) (v : Nat → GoldCubic.E) :
    goldTable P v = (GoldExtend.table P v,tableProfile (depth P)) := by
  simp only [goldTable,GoldExtend.plan,run_eq,GoldExtend.table,GoldExtend.transform_eq]
  rfl

#print axioms size
#print axioms run_eq
#print axioms transform_eq
#print axioms table_eq
#print axioms goldTable_eq
end No.SimulationTransform
