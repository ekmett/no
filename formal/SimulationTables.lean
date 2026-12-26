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
open GoldCompress (keys Key Total addDigit totals paired rows readRow)

def compressionProfile (P : Nat) :=
  tableProfile (depth P) + tableProfile (depth P)

/- Count one coefficient digit for a pair of scalars. The last key
   may supply just the first contribution on a short scalar list. -/
def measuredTotals (f : Key → Nat) : List Key → List E → (Total × Total) × Nat
  | [],_ | _,[] => (((0,0,0),(0,0,0)),0)
  | d::_,[a] => ((addDigit a (f d) (0,0,0),(0,0,0)),1)
  | d::ds,a::b::ws =>
    let (rest,n) := measuredTotals f ds ws
    let x := f d
    ((addDigit a x rest.1,addDigit b x rest.2),n+1)

theorem measuredTotals_eq (f : Key → Nat) (ds : List Key) (ws : List E) :
    measuredTotals f ds ws = (totals f ds ws,min ds.length ((ws.length+1)/2)) := by
  induction ds generalizing ws with
  | nil => simp [measuredTotals,totals]
  | cons d ds ih =>
    match ws with
    | [] => simp [measuredTotals,totals]
    | [a] =>
      simp only [measuredTotals,totals,List.length_cons,List.length_nil,Prod.mk.injEq,true_and]
      omega
    | a::b::ws =>
      simp only [measuredTotals,totals,ih,List.length_cons,Prod.mk.injEq,true_and]
      omega

def measuredRow (s : Spec) (ws : List E) (i : Nat) : (E × E) × Nat :=
  if i < s.bytes then
    let (ab,n) := measuredTotals
      (fun d => DigitAgreement.digit DigitAgreement.B (s.coeff d.1 i) d.2) keys ws
    ((GoldCubic.ofTriple ab.1,GoldCubic.ofTriple ab.2),n)
  else ((0,0),0)

def weightCalls (ws : List E) := min 24 ((ws.length+1)/2)

theorem measuredRow_eq (s : Spec) (ws : List E) (i : Nat) :
    measuredRow s ws i = (paired s ws i,if i < s.bytes then weightCalls ws else 0) := by
  unfold measuredRow paired
  split <;> simp only [measuredTotals_eq] <;> rfl

def measuredRead (s : Spec) (ws : List E) (xs : Array (E × E)) (i : Nat) :=
  if h : i < xs.size then (xs[i],0) else measuredRow s ws i

theorem measuredRead_eq (P : Nat) (s : Spec) (ws : List E) {i : Nat} (hi : i < 2^depth P) :
    let xs := rows P s ws
    measuredRead s ws xs i = (readRow s ws xs i,0) := by
  simp only [measuredRead,readRow]
  split
  · rfl
  · rename_i miss
    simp only [rows,Array.size_ofFn] at miss
    rw [measuredRow_eq,if_neg (by omega)]

/-- Charge the supplied input function at the leaves visited by
    SimulationTransform.run, with its even and odd starting indices. -/
def leafCalls (cost : Nat → Nat) : FastExtend.Plan F → Nat → Nat → Nat
  | .leaf,i,_ => cost i
  | .stage _ _ child,i,d => leafCalls cost child i (2*d) + leafCalls cost child (i+d) (2*d)

private theorem freeLeaves {cost : Nat → Nat} {k : Nat} {i d : Nat} (g : F)
    (free : ∀ j < 2^k, cost (i + d*j) = 0) :
    leafCalls cost (FastExtend.plan k g) i d = 0 := by
  induction k generalizing g i d with
  | zero => simpa [FastExtend.plan,leafCalls] using free 0 (by decide)
  | succ k ih =>
    rw [FastExtend.plan,leafCalls,Nat.add_eq_zero_iff]
    rw [Nat.pow_succ] at free
    constructor
    · apply ih
      intro j hj
      simpa only [Nat.mul_left_comm d 2,Nat.mul_assoc] using free (2*j) (by omega)
    · apply ih
      intro j hj
      simpa only [Nat.mul_add,Nat.mul_left_comm d 2,Nat.mul_assoc,Nat.mul_one,
        Nat.add_assoc,Nat.add_comm d] using free (2*j+1) (by omega)

def fallbackCalls (P : Nat) (s : Spec) (ws : List E) (xs : Array (E × E)) :=
  leafCalls (fun i => (measuredRead s ws xs i).2)
    (GoldExtend.plan (depth P) (EarlyGeometry.h encoding P)) 0 1

theorem fallback_free (P : Nat) (s : Spec) (ws : List E) :
    fallbackCalls P s ws (rows P s ws) = 0 := by
  apply freeLeaves
  intro i hi
  simp only [Nat.zero_add,Nat.one_mul,measuredRead_eq P s ws hi]

/-- Both inverse transforms share the same array of active rows.
    Only cache construction can request coefficient digits. -/
theorem weight_bound (P : Nat) (s : Spec) (ws : List E) :
    let coeff := ws.drop 129
    let xs := rows P s coeff
    (∀ i, (h : i < xs.size) → measuredRow s coeff i = (xs[i]'h,weightCalls coeff)) ∧
    xs.size * weightCalls coeff + 2*fallbackCalls P s coeff xs ≤
      min s.bytes (2^depth P) * 24 := by
  simp only [fallback_free,Nat.mul_zero,Nat.add_zero]
  simp only [rows,Array.size_ofFn,Array.getElem_ofFn]
  constructor
  · intro i hi
    rw [measuredRow_eq,if_pos (Nat.lt_of_lt_of_le hi (Nat.min_le_left ..))]
  · exact Nat.mul_le_mul_left _ (Nat.min_le_left ..)

def compress (P : Nat) (s : Spec) (ws : List E) : GoldCompress.Tables × Work :=
  let coeff := ws.drop 129
  let table := rows P s coeff
  let read := readRow s coeff table
  let (plain,a) := goldTable P (fun i => (read i).1)
  let (shifted,b) := goldTable P (fun i => (read i).2)
  (⟨plain,shifted⟩,a+b)

theorem compress_eq (P : Nat) (s : Spec) (ws : List E) :
    compress P s ws = (GoldCompress.build P s ws,compressionProfile P) := by
  simp only [compress,SimulationTransform.goldTable_eq]
  rfl

#print axioms compress_eq
#print axioms measuredTotals_eq
#print axioms measuredRow_eq
#print axioms measuredRead_eq
#print axioms fallback_free
#print axioms weight_bound
end No.SimulationTables
