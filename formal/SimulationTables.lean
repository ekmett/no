import GoldSelectors
import GoldCompress
import SimulationTransform

/- Public preparation of the early mixture. For selectors count scan
   pushes and entries produced by the two indexed maps per phase. The
   four stored closures are used later, outside this count. -/
namespace No.SimulationTables
open Goldilocks (F encoding)
open GoldCubic (E embed)
open GoldMix (Spec)
open GoldWindows (Table)
open EarlyGeometry (depth)
set_option autoImplicit false

private theorem fill_size {A : Type} (step : Nat → A → A) (n i : Nat) (x : A) (a : Array A) :
    (GoldWindows.fill step n i x a).size = a.size + n := by
  induction n generalizing i x a with
  | zero => rfl
  | succ n ih => rw [GoldWindows.fill,ih,Array.size_push]; omega

private def scan (n : Nat) (x : F) (step : Nat → F → F) :=
  GoldWindows.fill step n 0 x #[]

private theorem scan_size (n : Nat) (x : F) (step : Nat → F → F) :
    (scan n x step).size = n := by simp [scan,fill_size]

private def inverses (n : Nat) (d : Nat → F) : Array F × Nat :=
  let p := scan (n+1) 1 fun i x => x * d i
  let rev := scan n (p[n]?.getD 0)⁻¹ fun i x => x * d (n-(i+1))
  let inv := Array.ofFn fun i : Fin n => (p[i.val]?.getD 0) * (rev[n-(i.val+1)]?.getD 0)
  (inv,p.size + rev.size + inv.size)

private theorem inv_entries (n : Nat) (d : Nat → F) :
    (inverses n d).2 = 3*n+1 := by simp only [inverses,scan_size,Array.size_ofFn]; omega

attribute [local instance] Lean.Grind.Semiring.natCast

def windows (n : Nat) (g x : F) : Table F × Nat :=
  let a := scan n 1 fun _ z => z*g
  let c := (x^n-1)/(n:F)
  let inv := inverses n fun i => x - a[i]?.getD 0
  let b := Array.ofFn (fun j : Fin n => c * (a[j.val]?.getD 0 * inv.1[j.val]?.getD 0))
  let w := fun i => b[i%n]?.getD 0
  let sums := scan (2*n+1) 0 (fun i t => t + w i)
  let cap := (2:F)^28
  let q := scan (2*n+1) (GoldWindows.block w (2*n) 28) fun i t =>
    let j := 2*n-(i+1)
    w j + 2*t - w (j+28)*cap
  (⟨w, fun i m => (sums[i+m]?.getD 0) - (sums[i]?.getD 0),
    fun i => q[2*n-i]?.getD 0⟩,a.size + inv.2 + b.size + sums.size + q.size)

theorem windows_eq (n : Nat) (g x : F) :
    windows n g x = (GoldWindows.build n g x,9*n+3) := by
  apply Prod.ext
  · rfl
  · simp only [windows,scan_size,inv_entries,Array.size_ofFn]
    omega

private def lift (t : Table F) : Table E :=
  ⟨fun i => embed (t.lagrange i),fun i m => embed (t.select i m),fun i => embed (t.q i)⟩

private def phase (P : Nat) (a : Fin 4) :=
  windows (2^depth P) (EarlyGeometry.g encoding P)
    (EarlyGeometry.shift encoding * EarlyGeometry.outer encoding P ^ a.val)

def selectorEntries (P : Nat) := 4*(9*2^depth P + 3)

def selectors (P : Nat) (s : Spec) : GoldSelectors.Cache × Nat :=
  let tables := Vector.ofFn (phase P)
  (⟨2^depth P,s.bytes,s.q,tables.map (fun t => lift t.1)⟩,
    tables[0].2 + tables[1].2 + tables[2].2 + tables[3].2)

theorem selectors_eq (P : Nat) (s : Spec) :
    selectors P s = (GoldSelectors.cache P s, selectorEntries P) := by
  apply Prod.ext
  · rfl
  · simp only [selectors,Vector.getElem_ofFn,phase,windows_eq,selectorEntries]
    omega

#print axioms windows_eq
#print axioms selectors_eq

open SimulationTransform (Work goldTable tableProfile)
open GoldCompress (collect keys Key)

def compressionProfile (P : Nat) :=
  tableProfile (depth P) + tableProfile (depth P)

def row (s : Spec) (ws : List E) (i : Nat) :=
  collect keys ws (fun d => EarlyRows.weight GoldMerkle.enc s d.1 d.2 i)

def compress (P : Nat) (s : Spec) (ws : List E) : GoldCompress.Tables × Work :=
  let read := row s (ws.drop 129)
  let (plain,a) := goldTable P (fun i => (read i).1)
  let (shifted,b) := goldTable P (fun i => (read i).2)
  (⟨plain,shifted⟩,a+b)

theorem compress_eq (P : Nat) (s : Spec) (ws : List E) :
    compress P s ws = (GoldCompress.build P s ws,compressionProfile P) := by
  simp only [compress,SimulationTransform.goldTable_eq]
  rfl

#print axioms compress_eq

/- The row callback is applied once at each leaf of the first transform
   in each table. Count the weight calls in collect, including its odd
   final scalar. A weight may skip the digit when the row is padding. -/
def measuredCollect : List Key → List E → (Key → E) → (E × E) × Nat
  | [],_,_ | _,[],_ => ((0,0),0)
  | d::_,[a],f => ((a*f d,0),1)
  | d::ds,a::b::ws,f =>
    let (rest,n) := measuredCollect ds ws f
    ((a*f d+rest.1,b*f d+rest.2),2+n)

theorem measuredCollect_eq (ds : List Key) (ws : List E) (f : Key → E) :
    measuredCollect ds ws f = (collect ds ws f,min (2*ds.length) ws.length) := by
  induction ds generalizing ws with
  | nil => simp [measuredCollect,collect]
  | cons d ds ih =>
    match ws with
    | [] => simp [measuredCollect,collect]
    | [a] =>
      simp only [measuredCollect,collect,List.length_cons,List.length_nil,Prod.mk.injEq,true_and]
      omega
    | a::b::ws =>
      simp only [measuredCollect,collect,ih,List.length_cons,Prod.mk.injEq,true_and]
      omega

def weightCalls (ws : List E) := min 48 (ws.drop 129).length

def inputLeaves (P : Nat) (v : Nat → E) :=
  (SimulationTransform.run GoldExtend.scale GoldExtend.plusE GoldExtend.minusE v
    (GoldExtend.plan (depth P) (EarlyGeometry.h encoding P)) 0 1).2.leaves

/-- Each inverse-transform leaf pays the same number of weight calls.
    Count both visits to each row, one per projection of collect. -/
theorem weight_bound (P : Nat) (s : Spec) (ws : List E) :
    let read := row s (ws.drop 129)
    (∀ i, measuredCollect keys (ws.drop 129)
      (fun d => EarlyRows.weight GoldMerkle.enc s d.1 d.2 i) = (read i,weightCalls ws)) ∧
    weightCalls ws * (inputLeaves P (fun i => (read i).1) +
      inputLeaves P (fun i => (read i).2)) ≤ 96 * 2^depth P := by
  constructor
  · intro i
    rw [measuredCollect_eq]
    rfl
  · simp only [inputLeaves,GoldExtend.plan,SimulationTransform.run_eq,SimulationTransform.profile]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show weightCalls ws ≤ 48 from Nat.min_le_left ..))
      (by omega)

#print axioms measuredCollect_eq
#print axioms weight_bound
end No.SimulationTables
