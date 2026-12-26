import GoldPlainLate
import FastExtend

/- The five native columns are computed from the expanded integer
   witness. They share the ordered source rows, including idle padding.
   The outside evaluation uses the same inverse transform as extension. -/
namespace No.GoldPlainTrace
open GoldPlain (Data rows height gen shift)
open GoldRequest (active)
open LinkedComplete (Field)
open NativeProjection (Selection)
open Extraction (Slot column)
open Encoding (Bytes)

section Evaluation
variable {K : Type} [Lean.Grind.Field K]
attribute [local instance] Lean.Grind.Semiring.natCast

private def backward (v : Nat → K) (z : K) : Nat → K → K
  | 0, acc => acc
  | n+1, acc => backward v z n (v n + z*acc)

def evaluate (k : Nat) (h : K) (v : Nat → K) (u : K) :=
  let n : Nat := 2^k
  let inv := FastExtend.transform k h v
  let scale := (n : K)⁻¹
  backward (fun i => inv[i]?.getD 0 * scale) u n 0

end Evaluation

def source (P : Record.Plan) (words : List Nat) (sel : Selection) :=
  let values := Record.values words
  let live := Residual.active (MaskedSound.layout P).residuals
  let rows' := live.map (Wiring.gather ((PrimeField.encoding sel.field).cast ∘ values))
  (rows' ++ List.replicate (rows P - active P) (Air.idle 0 0 0)).toArray

def value {sel : Selection} (a : Array (Air.Row (Field sel))) (j : Slot) (i : Nat) :=
  let r := a[i]?.getD (Air.idle 0 0 0)
  match j with
  | .x => r.x
  | .y => r.y
  | .z => r.z
  | .add => r.add
  | .mul => r.mul

def inverse (P : Record.Plan) (sel : Selection) :=
  (PrimeField.radix sel.passed (NativeProjection.depth (active P + 0)))⁻¹

def table (P : Record.Plan) (words : List Nat) (sel : Selection) : Array (Air.Row (Field sel)) :=
  let a := source P words sel
  let h := inverse P sel
  let g := gen sel P
  let z := shift P sel
  let extend := fun j => FastExtend.table (height P) h g z (value a j)
  let x := extend .x
  let y := extend .y
  let c := extend .z
  let add := extend .add
  let mul := extend .mul
  Array.ofFn fun i : Fin (4*rows P) =>
    ⟨x[i.val]?.getD 0,y[i.val]?.getD 0,c[i.val]?.getD 0,add[i.val]?.getD 0,mul[i.val]?.getD 0⟩

def claim (P : Record.Plan) (words : List Nat) (sel : Selection) (u : Field sel) :
    Air.Row (Field sel) :=
  let a := source P words sel
  let h := inverse P sel
  let atSlot := fun j => evaluate (height P) h (value a j) u
  ⟨atSlot .x,atSlot .y,atSlot .z,atSlot .add,atSlot .mul⟩

def initial (hash : NativeFri.Suite) (pin : Bytes) (P : Record.Plan) (sel : Selection)
    (t : Array (Air.Row (Field sel))) : GoldLate.Packet :=
  let h := GoldLateHonest.scheme hash sel.field pin [] (height P)
  let k := height P + 2
  ⟨HonestFri.root h.trace (fun i => t[i]?.getD (Air.idle 0 0 0)) k,
    HonestFri.root (h.scalar k) (fun _ => 0) k,[],[]⟩

theorem size (P : Record.Plan) (words : List Nat) (sel : Selection) :
    (table P words sel).size = 4*rows P := Array.size_ofFn

section EvaluationProof
variable {K : Type} [Lean.Grind.Field K]
attribute [local instance] Lean.Grind.Semiring.natCast

private theorem step (v : Nat → K) (z : K) (n : Nat) (acc : K) :
    backward v z (n+1) acc = v 0 + z * backward (fun i => v (i+1)) z n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [backward,ih]; rfl

private theorem backward_eq {v w : Nat → K} (z : K) {n : Nat}
    (same : ∀ i < n, v i = w i) : backward v z n 0 = horner n w z := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    rw [step,horner,same 0 (by omega),ih (v:=fun i => v (i+1)) (w:=fun i => w (i+1))
      (fun i hi => same (i+1) (by omega))]

theorem evaluate_eq (k : Nat) (h : K) (v : Nat → K) (u : K) :
    evaluate k h v u = FFT.polynomial k h v u := by
  unfold evaluate FFT.polynomial
  apply backward_eq
  intro i hi
  rw [FastExtend.transform_eq _ _ _ hi,FastExtend.count,FFT.coefficients,
    Lean.Grind.Field.div_eq_mul_inv]

end EvaluationProof

variable {P : Record.Plan} (d : Data P) (sel : Selection)

include d in
theorem powers :
    height P = NativeProjection.depth (active P + 0) + 1 ∧
    2^height P = rows P ∧ 2^(height P + 2) = 4*rows P := by
  have lo : 2 ≤ rows P := Nat.le_max_left ..
  have min : 1 ≤ height P := (Nat.le_log2 (by omega : rows P ≠ 0)).mpr lo
  have start : height P = NativeProjection.depth (active P + 0) + 1 := by
    change height P = height P - 1 + 1
    omega
  have rowsEq := (LinkedComplete.dimensions _ d.cap).1
  have size : 2^height P = rows P := by
    rw [start,Nat.pow_succ']
    exact rowsEq.symm
  exact ⟨start,size,by rw [Nat.pow_succ,Nat.pow_succ,size]; omega⟩

include d in
theorem extension_root : FFT.root (height P+2) (gen sel P) := by
  change gen sel P ^ (2^(height P+1) : Nat) = -1
  rw [(powers d).1]
  exact PrimeField.checked_radix sel.passed (LinkedComplete.dimensions _ d.cap).2.1

include d in
theorem trace_root :
    let g := PrimeField.radix sel.passed (NativeProjection.depth (active P + 0))
    FFT.root (height P) g ∧ g * inverse P sel = 1 := by
  intro g
  have small := (LinkedComplete.dimensions _ d.cap).2.1
  have cert : FFT.root (height P) g := by
    rw [(powers d).1]
    exact PrimeField.checked_radix sel.passed (by unfold LinkedComplete.rounds at small; omega)
  refine ⟨cert,Lean.Grind.Field.mul_inv_cancel ?_⟩
  have full := FFT.root_cycle cert
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos (height P)))
  rw [eq,Lean.Grind.Semiring.pow_succ] at full
  grind

theorem root_value (j : Slot) {i : Nat} (hi : i < 2^height P) :
    value (source P d.x.record.words sel) j i =
      column (d.trace sel) j
        (PrimeField.radix sel.passed (NativeProjection.depth (active P + 0)) ^ i) := by
  have small : i < NativeProjection.size (active P) := by
    rw [(powers d).2.1] at hi; exact hi
  have row :
      (source P d.x.record.words sel)[i]?.getD (Air.idle 0 0 0) =
        d.trace sel (PrimeField.radix sel.passed (NativeProjection.depth (active P + 0)) ^ i) := by
    dsimp only [source]
    rw [← d.trace_rows]
    simp [NativeProjection.roots,Coset.points,small,Lean.Grind.Semiring.one_mul]
  unfold value
  rw [row]
  cases j <;> rfl

theorem polynomial (j : Slot) :
    FFT.polynomial (height P) (inverse P sel) (value (source P d.x.record.words sel) j) =
      column (d.trace sel) j := by
  have roots : Extraction.Roots (rows P) (NativeProjection.roots sel (active P + 0)) := by
    rw [← (d.layout sel).2.2.2,← d.sized sel]
    exact (d.layout sel).1.domain
  have degree : Polynomial.Degree (rows P-1) (column (d.trace sel) j) := by
    have h := d.trace_degree sel
    cases j
    · exact h.x
    · exact h.y
    · exact h.z
    · exact h.add
    · exact h.mul
  have low := FFT.polynomial_degree (height P) (inverse P sel)
    (value (source P d.x.record.words sel) j)
  rw [(powers d).2.1] at low
  have many : rows P - 1 < (NativeProjection.roots sel (active P + 0)).length := by
    have := Nat.two_pow_pos (height P)
    rw [roots.length,← (powers d).2.1]; omega
  apply funext
  intro z
  have eq := (low.sub degree).zeros _ roots.distinct many (by
    intro y hy
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hy
    have hi : i < 2^height P := by rw [(powers d).2.1]; exact List.mem_range.mp mem
    rw [Lean.Grind.Semiring.one_mul,
      FFT.original (trace_root d sel).1 (trace_root d sel).2
        (PrimeField.checked_odd sel.passed) _ hi,root_value d sel j hi]
    grind) z
  grind

private theorem extended (j : Slot) {i : Nat} (hi : i < 4 * rows P) :
    (FastExtend.table (height P) (inverse P sel) (gen sel P) (shift P sel)
      (value (source P d.x.record.words sel) j))[i]?.getD 0 =
      column (d.trace sel) j (shift P sel * gen sel P ^ i) := by
  have bound : i < 2^(height P+2) := by rw [(powers d).2.2]; exact hi
  rw [FastExtend.lookup _ _ _ _ _ bound,FFT.extended _ _ _ _ (extension_root d sel) bound,
    polynomial d sel j]

theorem lookup {i : Nat} (hi : i < 4 * rows P) :
    (table P d.x.record.words sel)[i]?.getD (Air.idle 0 0 0) =
      d.trace sel (shift P sel * gen sel P ^ i) := by
  simp only [table,Array.getElem?_ofFn,dif_pos hi,Option.getD_some,extended d sel _ hi]
  rfl

theorem tabulated :
    table P d.x.record.words sel = Array.ofFn (fun i : Fin (4 * rows P) =>
      d.trace sel (shift P sel * gen sel P ^ i.val)) := by
  apply Array.ext
  · rw [size,Array.size_ofFn]
  intro i hi _
  have bound : i < 4 * rows P := by rwa [size] at hi
  have eq := lookup d sel bound
  rw [Array.getElem?_eq_getElem hi,Option.getD_some] at eq
  rw [Array.getElem_ofFn]
  exact eq

theorem claim_eq (u : Field sel) :
    claim P d.x.record.words sel u = d.trace sel u := by
  simp only [claim,evaluate_eq,polynomial]
  rfl

theorem initial_eq (hash : NativeFri.Suite) (pin : Bytes) {P : Record.Plan}
    (d : Data P) (sel : Selection) :
    initial hash pin P sel (table P d.x.record.words sel) = GoldPlainLate.initial hash pin d sel := by
  have seg : Merkle.Batch.segment
      (fun i => (table P d.x.record.words sel)[i]?.getD (Air.idle 0 0 0)) 0 (height P+2) =
      Merkle.Batch.segment (HonestFri.atIndex (gen sel P) (shift P sel) (d.trace sel)) 0
        (height P+2) := by
    apply GoldLateHonest.segment_eq
    intro i _ hi
    rw [Nat.zero_add,(powers d).2.2] at hi
    exact lookup d sel hi
  simp only [initial,GoldPlainLate.initial,HonestFri.root,seg]

#print axioms evaluate_eq
#print axioms polynomial
#print axioms lookup
#print axioms tabulated
#print axioms claim_eq
#print axioms initial_eq

end No.GoldPlainTrace
