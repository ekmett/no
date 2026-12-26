import GoldPaddedBasis
import SimulationLate

/- The padded native writer uses the same 5-column extension as the
   plain writer. The three reserve polynomials also supply the rotated
   auxiliary columns and their unrotated evaluations at the outside point. -/
namespace No.GoldPaddedTrace
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open PrimeField (radix)
open Extraction (Slot column)
open GoldPaddedBasis (g)
open PaddingMask (Column)
open GoldRequest (active spares)
open ProtectedPrefix (Prefix rows height layout)
open ProtectedSetup (Limits Chosen script shift)
open GoldPadded (input data)
open OrdinaryPrivacy (RecordInput)

structure Trace (sel : Selection) where
  trace : Nat → Air.Row (Field sel)
  aux : Nat → GoldRotatedLate.Aux sel.field
  claim : Field sel → AdaptiveScaled.Head (Field sel)

section Transform
variable {A : Type} [Lean.Grind.Field A]

private def transform (k : Nat) (w s : A) (cs : List A) :=
  let a := cs.toArray
  let t := FastExtend.powers s (2^k) 1 #[]
  FastExtend.transform k w fun i => a[i]?.getD 0 * t[i]?.getD 0

-- Cache the vanishing factor at each spare row once for all three columns.
private def factors (w : A) (a n : Nat) : Array A :=
  let first := Streaming.factors (Coset.points a w 1) (w^a)
  let step := fun (i : Nat) (x : A) => x * ((w^(a+i+1)-1) * (w^(i+1)-1)⁻¹)
  (n.fold (fun i _ (z : Array A × A) => (z.1.push z.2,step i z.2)) (#[],first)).1

end Transform

variable {P : Record.Plan} {sel : Selection} {u : Field sel}

def block (P : Record.Plan) (sel : Selection) (cs : List (Field sel)) (j : Column) :=
  (cs.drop (2*rows P + PublicMatrix.start (spares P) j)).take (spares P)

@[macro_inline] private def three {B : Type} (f : Column → B) : Column → B :=
  let x := f .x
  let y := f .y
  let z := f .z
  fun j => match j with | .x => x | .y => y | .z => z

@[macro_inline] def noise (P : Record.Plan) (sel : Selection) (cs : List (Field sel)) :
    Column → Nat → Field sel :=
  let w := g P sel
  let z := factors w (active P) (spares P)
  let t := three fun j => transform (height P) w 1 (block P sel cs j)
  fun j i => z[i-active P]?.getD 0 * (t j)[i]?.getD 0

def build (P : Record.Plan) (words : List Nat) (sel : Selection)
    (keys : List LateMask.Coin) (native : List (Field sel)) : Trace sel :=
  let l := height P
  let w := generator sel (active P+2049)
  let s := shift P sel
  let addNoise := noise P sel native
  let v := GoldPaddedBasis.values P words sel keys addNoise
  let coeff := fun j => SimulationLate.coefficients l (g P sel) (v j)
  let cols : Air.Row (Array (Field sel)) :=
    ⟨coeff .x,coeff .y,coeff .z,coeff .add,coeff .mul⟩
  let extend := SimulationLate.grow l w s
  let x := extend cols.x
  let y := extend cols.y
  let z := extend cols.z
  let add := extend cols.add
  let mul := extend cols.mul
  let m := transform (l+2) w s (native.take (2*rows P))
  let r := three (block P sel native)
  let rotated := three fun j => transform (l+2) w (GoldRotatedLate.rotation sel (4*rows P) s * s) (r j)
  ⟨fun i => ⟨x[i]?.getD 0,y[i]?.getD 0,z[i]?.getD 0,add[i]?.getD 0,mul[i]?.getD 0⟩,
   fun i => (m[i]?.getD 0,fun j => (rotated j)[i]?.getD 0),
   fun t =>
     let c := fun v => SimulationLate.evaluate v t
     (⟨c cols.x,c cols.y,c cols.z,c cols.add,c cols.mul⟩,three fun j => MaskSampler.eval (r j) t)⟩

section TransformProof
variable {A : Type} [Lean.Grind.Field A]

private theorem transformed {k i : Nat} {w : A} (s : A) (cs : List A)
    (cert : FFT.root k w) (fit : cs.length ≤ 2^k) (hi : i < 2^k) :
    (transform k w s cs)[i]?.getD 0 = MaskSampler.eval cs (s*w^i) := by
  rw [← GoldLateCoins.transformed s cs cert fit hi]
  unfold transform GoldLateCoins.transform
  rw [FastExtend.transform_eq _ _ _ hi,FFT.forward cert _ hi,InPlace.forward cert _ hi,
    FFT.evaluation,FFT.evaluation]
  apply FFT.sum_congr
  intro j hj
  rw [FastExtend.power _ hj,List.getElem?_toArray]

private theorem factors_eq (w : A) (a n : Nat) :
    factors w a n = Array.ofFn (fun i : Fin n => GoldLateCoins.scan w a i.val) := by
  let first := Streaming.factors (Coset.points a w 1) (w^a)
  let step := fun (i : Nat) (x : A) => x * ((w^(a+i+1)-1) * (w^(i+1)-1)⁻¹)
  suffices n.fold (fun i _ (z : Array A × A) => (z.1.push z.2,step i z.2)) (#[],first) =
      (Array.ofFn (fun i : Fin n => GoldLateCoins.scan w a i.val),GoldLateCoins.scan w a n)
    from congrArg Prod.fst this
  induction n with
  | zero => simp [first,GoldLateCoins.scan]
  | succ n ih =>
    rw [Nat.fold_succ,ih,Array.ofFn_succ]
    rfl
end TransformProof

private theorem three_eq {B : Type} (f : Column → B) (j : Column) : three f j = f j := by
  cases j <;> rfl

private theorem depth (P : Record.Plan) :
    height P = NativeProjection.depth (active P+2049)+1 := by
  have min : 2 ≤ rows P := Nat.le_max_left _ _
  have pos : 1 ≤ height P := (Nat.le_log2 (by omega : rows P ≠ 0)).mpr min
  change height P = height P - 1 + 1
  omega

private theorem grid (lim : Limits P) (sel : Selection) :
    FFT.root (height P) (g P sel) ∧ g P sel * (g P sel)⁻¹ = 1 := by
  have cert : FFT.root (height P) (g P sel) := by
    rw [depth]
    have bound := (LinkedComplete.dimensions _ lim.native).2.1
    exact PrimeField.checked_radix sel.passed (by unfold LinkedComplete.rounds at bound; omega)
  refine ⟨cert,Lean.Grind.Field.mul_inv_cancel ?_⟩
  have cycle := FFT.root_cycle cert
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos (height P)))
  rw [eq,Lean.Grind.Semiring.pow_succ] at cycle
  grind

variable (p : Prefix) (lim : Limits P) (ok : Chosen P sel u) (w : RecordInput P)
  (keys : List LateMask.Coin) (native : List (Field sel)) (pads : List Goldilocks.F)
  (hn : native.length = 2*rows P + 3*spares P)

private theorem count :
    GoldLateCoins.count (script lim ok) = 2*rows P + 3*spares P := by
  change 2*((layout P).late sel).n + 3*((layout P).late sel).reserve.length = _
  rw [ProtectedSetup.count,(ProtectedDraws.Profile.sizes P sel).2]

private theorem block_eq (j : Column) :
    block P sel native j = GoldLateCoins.block (script lim ok) native j := by
  let n := ((layout P).late sel).n
  let h := ((layout P).late sel).reserve.length
  change _ = (native.drop (2*n + PublicMatrix.start h j)).take h
  rw [show n = rows P from ProtectedSetup.count P sel,
    show h = spares P from (ProtectedDraws.Profile.sizes P sel).2]
  rfl

include hn in
private theorem block_size (j : Column) : (block P sel native j).length = spares P := by
  cases j <;> simp only [block,PublicMatrix.start,List.length_take,List.length_drop,hn] <;> omega

include hn in
private theorem noise_eq (j : Column) (i : Nat) (hi : i < spares P) :
    noise P sel native j (active P+i) =
      GoldLateCoins.scan (g P sel) (active P) i *
        GoldLateCoins.polynomial (script lim ok) native j (g P sel^(active P+i)) := by
  have length : native.length = GoldLateCoins.count (script lim ok) := by rwa [count]
  have n := GoldLateAccept.rows_eq lim.native
  have add := ProtectedSetup.size_eq P
  have inRange : active P+i < 2^height P := by omega
  have small : (block P sel native j).length ≤ 2^height P := by rw [block_size native hn]; omega
  simp only [noise]
  rw [three_eq,Nat.add_sub_cancel_left,factors_eq,Array.getElem?_ofFn,
    dif_pos hi,Option.getD_some,
    transformed _ _ (grid lim sel).1 small inRange,Lean.Grind.Semiring.one_mul,
    block_eq lim ok,← GoldLateCoins.auxiliary_block _ length,GoldLateCoins.auxiliary]

include hn in
private theorem polynomial (j : Slot) :
    FFT.polynomial (height P) (g P sel)⁻¹
      (GoldPaddedBasis.values P w.r.words sel keys (noise P sel native) j) =
    column (GoldLateActual.trace lim ok (data p lim ok w) (input lim ok keys native pads)) j := by
  let trace := GoldLateActual.trace lim ok (data p lim ok w) (input lim ok keys native pads)
  let v := GoldPaddedBasis.values P w.r.words sel keys (noise P sel native) j
  have size := GoldLateAccept.rows_eq lim.native
  have low : Polynomial.Degree (2^height P-1) (column trace j) := by
    rw [size]
    have h := GoldPaddedBasis.degree p lim ok w keys native pads
    cases j
    · exact h.x
    · exact h.y
    · exact h.z
    · exact h.add
    · exact h.mul
  obtain ⟨root,inv⟩ := grid lim sel
  have odd := PrimeField.checked_odd sel.passed
  have distinct : (Coset.points (2^height P) (g P sel) 1).Nodup := by
    rw [depth,Nat.pow_succ']
    rw [depth] at root
    exact Coset.distinct root odd (by grind)
  have eq := ((FFT.polynomial_degree (height P) (g P sel)⁻¹ v).sub low).zeros _
    distinct (by rw [Coset.length]; have := Nat.two_pow_pos (height P);omega)
  have zero := eq (by
    intro x hx
    obtain ⟨i,live,rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp live
    have atRoot : v i = column trace j (g P sel^i) :=
      GoldPaddedBasis.value p lim ok w keys native pads _
        (noise_eq lim ok native hn) j (by rwa [← size])
    rw [Lean.Grind.Semiring.one_mul,FFT.original root inv odd v hi,atRoot]
    grind)
  funext x
  have := zero x
  change FFT.polynomial (height P) (g P sel)⁻¹ v x = column trace j x
  grind

include hn in
theorem lookup (i : Nat) (hi : i < 2^(height P+2)) :
    let t := build P w.r.words sel keys native
    let x := input lim ok keys native pads
    let y := (layout P).latePoint sel i
    t.trace i = GoldLateActual.trace lim ok (data p lim ok w) x y ∧
      t.aux i = GoldRotatedLate.aux x.2.2.1.val (GoldLateActual.auxiliary lim ok x) y := by
  intro t x y
  let a := script lim ok
  have length : native.length = GoldLateCoins.count a := by rw [count,hn]
  have size : 2^(height P+2) = 4*rows P := by
    rw [Nat.pow_succ,Nat.pow_succ,GoldLateAccept.rows_eq lim.native]; omega
  have root : FFT.root (height P+2) (generator sel (active P+2049)) :=
    ProtectedDraws.Profile.cert P sel lim.native
  constructor
  · simp only [t,build,SimulationLate.grow_eq _ _ _ _ _ root hi,
      polynomial p lim ok w keys native pads hn]
    rfl
  apply Prod.ext
  · have atPoint : y ∈ a.late.domain := by
      have domain : a.late.domain = Coset.points (2^(height P+2))
          (generator sel (active P+2049)) ((layout P).shift sel) :=
        ProtectedDraws.Profile.domain (ProtectedPrivacy.run p lim ok) lim.native
      rw [domain]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have live : (native.take (2*rows P)).length ≤ 2^(height P+2) := by
      rw [List.length_take,size]; omega
    have eq := GoldLateCoins.mask_value a length atPoint
    conv at eq => rhs; rw [show a.late.s.n = rows P from ProtectedSetup.count P sel]
    exact (transformed (shift P sel) _ root live hi).trans eq.symm
  · funext j
    have live : (block P sel native j).length ≤ 2^(height P+2) := by
      rw [block_size native hn,size]
      have := ProtectedSetup.size_eq P
      omega
    simp only [t,build,three_eq,GoldRotatedLate.aux,GoldLateActual.auxiliary]
    rw [transformed _ _ root live hi,block_eq lim ok,
      ← GoldLateCoins.auxiliary_block _ length,ProtectedSetup.rotation,
      Lean.Grind.Semiring.mul_assoc]
    rfl

include hn in
theorem claim_eq (valid : RetainedRecord.Valid P) (rs : SaltedBatch.Schedule.Roots) :
    (build P w.r.words sel keys native).claim u =
      AdaptiveScaled.head (GoldPadded.view p lim ok w keys native pads valid rs).1.1 := by
  let a := script lim ok
  let x := input lim ok keys native pads
  have length : native.length = GoldLateCoins.count a := by rw [count,hn]
  apply Prod.ext
  · simp only [build,SimulationLate.evaluate_eq,polynomial p lim ok w keys native pads hn]
    rfl
  · have observed : (GoldPadded.view p lim ok w keys native pads valid rs).1.1.atOutside =
        fun j => a.late.aux x.1 j u := congrArg SplitReserve.View.atOutside
      (a.late.observations (data p lim ok w) (ScalarView.secret sel keys) x.1)
    funext j
    simp only [build,three_eq,AdaptiveScaled.head,observed]
    rw [block_eq lim ok]
    exact (GoldLateCoins.auxiliary_block a length j u).symm

#print axioms lookup
#print axioms claim_eq
end No.GoldPaddedTrace
