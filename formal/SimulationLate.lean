import FastExtend
import GoldLateAccept
import ProtectedSetup

/- Compile the three reserve columns, the three wires and both selectors
   once, before sampling the two late cosets. The reference semantics is
   interpolation on the actual ordered roots of the public schedule. -/
namespace No.SimulationLate
open PaddingMask ScalarReserve SplitReserve
open ProtectedPrefix ProtectedSetup
open NativeProjection (Selection)
open LinkedComplete (Field generator)

section
variable {F : Type} [Lean.Grind.Field F]

attribute [local instance] Lean.Grind.Semiring.natCast

def coefficients (k : Nat) (w : F) (read : Nat → F) : Array F :=
  let scale := ((2^k : Nat) : F)⁻¹
  (FastExtend.transform k w⁻¹ read).map (· * scale)

def evaluate (cs : Array F) (z : F) := MaskSampler.eval cs.toList z

def grow (k : Nat) (g s : F) (cs : Array F) : Array F :=
  let n := 2^k
  let powers := FastExtend.powers s n 1 #[]
  FastExtend.transform (k+2) g fun i =>
    if i < n then cs[i]?.getD 0 * powers[i]?.getD 0 else 0

private theorem eval_eq (xs : List F) (z : F) :
    MaskSampler.eval xs z = horner xs.length (fun i => xs[i]?.getD 0) z := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a + z * MaskSampler.eval xs z = a + z * horner xs.length (fun i => xs[i]?.getD 0) z
    rw [ih]

private theorem coefficient (k : Nat) (w : F) (v : Nat → F) {i : Nat} (hi : i < 2^k) :
    (coefficients k w v)[i]?.getD 0 = FFT.coefficients k w⁻¹ v i := by
  have length : (FastExtend.transform k w⁻¹ v).size = 2^k := by
    cases k <;> simp [FastExtend.transform]
  rw [coefficients,Array.getElem?_map,FFT.coefficients,← FastExtend.transform_eq _ _ _ hi,
    FastExtend.count,Lean.Grind.Field.div_eq_mul_inv]
  simp [hi,length]

theorem evaluate_eq (k : Nat) (w : F) (v : Nat → F) (z : F) :
    evaluate (coefficients k w v) z = FFT.polynomial k w⁻¹ v z := by
  have length : (coefficients k w v).toList.length = 2^k := by
    cases k <;> simp [coefficients,FastExtend.transform]
  rw [evaluate,eval_eq,length,FFT.polynomial,FFT.evaluation,FFT.evaluation]
  apply FFT.sum_congr
  intro i hi
  rw [Array.getElem?_toList,coefficient _ _ _ hi]

theorem grow_eq (k : Nat) (w g s : F) (v : Nat → F) (root : FFT.root (k+2) g)
    {i : Nat} (hi : i < 2^(k+2)) :
    (grow k g s (coefficients k w v))[i]?.getD 0 = FFT.polynomial k w⁻¹ v (s*g^i) := by
  rw [grow,FastExtend.transform_eq _ _ _ hi,← FFT.extended _ _ _ _ root hi,FFT.extend]
  congr 1
  funext j
  unfold FFT.padded
  by_cases h : j < 2^k
  · rw [if_pos h,if_pos h,coefficient _ _ _ h,FastExtend.power _ h]
  · rw [if_neg h,if_neg h]

theorem polynomial {k : Nat} {w : F} {xs : List F}
    (domain : Extraction.Roots (2^k) xs) (root : FFT.root k w) (odd : (2:F) ≠ 0)
    (ordered : xs = Coset.points (2^k) w 1)
    (v : Nat → F) (t : F → F) (same : ∀ i < 2^k, v i = t (w^i)) (x : F) :
    FFT.polynomial k w⁻¹ v x = Opening.interpolate (2^k) t xs x := by
  have pos := Nat.two_pow_pos k
  have nz : w ≠ 0 := by
    have h := FFT.root_cycle root
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [e,Lean.Grind.Semiring.pow_succ] at h
    grind
  have all := ((FFT.polynomial_degree k w⁻¹ v).sub (Opening.degree (2^k) t xs)).zeros xs
    domain.distinct (by have := domain.length; omega) (by
      intro a ha
      rw [(Opening.hits t domain.invertible domain.distinct domain.roots a (domain.roots a ha)).1 ha]
      rw [ordered,Coset.points] at ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have bound := List.mem_range.mp hi
      rw [Lean.Grind.Semiring.one_mul,
        FFT.original root (Lean.Grind.Field.mul_inv_cancel nz) odd _ bound,same i bound]
      grind) x
  grind

end

-- Keep eight scalar values together until the matrix is transposed.
abbrev Cell (A : Type) := Air.Row A × A × A × A

abbrev Slot := Extraction.Slot ⊕ Column

def pick {A : Type} (v : Cell A) : Slot → A
  | .inl .x => v.1.x
  | .inl .y => v.1.y
  | .inl .z => v.1.z
  | .inl .add => v.1.add
  | .inl .mul => v.1.mul
  | .inr .x => v.2.1
  | .inr .y => v.2.2.1
  | .inr .z => v.2.2.2

def pack {A : Type} (f : Slot → A) : Cell A :=
  (⟨f (.inl .x),f (.inl .y),f (.inl .z),f (.inl .add),f (.inl .mul)⟩,
    f (.inr .x),f (.inr .y),f (.inr .z))

theorem pick_pack {A : Type} (f : Slot → A) (j : Slot) : pick (pack f) j = f j := by
  cases j <;> rename_i i <;> cases i <;> rfl

section
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    (s : Schedule F) (b : F) (k : Seed F) (d : s.Coins)

def reference (t : F) : Cell F :=
  (s.table (fun _ _ => 0) (total s b k d) t,
    s.noise d .x t,s.noise d .y t,s.noise d .z t)

def activeCell (sel : F × F) : Cell F := (⟨0,0,0,sel.1,sel.2⟩,0,0,0)

def reserveCell (x : {x // x ∈ s.reserve}) : Cell F :=
  let a := d (.x,x)
  let y := d (.y,x)
  let z := d (.z,x)
  let first := x.val = b
  (Air.idle ((if first then k .x else 0)+a) ((if first then k .y else 0)+y)
    ((if first then k .z else 0)+z),a,y,z)

theorem values (valid : s.Valid) (align : s.alignment = []) :
    (s.active.map s.selectors).map activeCell ++ s.reserve.attach.map (reserveCell s b k d) =
    s.roots.map (reference s b k d) := by
  rw [Schedule.roots,align,List.append_nil,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have sep := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).2.2
    have miss : i ∉ s.reserve := fun h => sep i hi i h rfl
    simp only [Function.comp_apply,activeCell,reference,s.real_row valid _ _ hi,
      Schedule.noise,dif_neg miss]
  · rw [← List.attach_map_val (l:=s.reserve)]
    apply List.map_congr_left
    intro x _
    rw [reference,s.reserved_row valid _ _ x.property]
    simp only [Schedule.noise,dif_pos x.property]
    rfl
end

variable {P : Record.Plan} {sel : Selection} {u : Field sel}
    (lim : Limits P) (ok : Chosen P sel u)

abbrev original (P : Record.Plan) (sel : Selection) :=
  PrimeField.radix sel.passed (NativeProjection.depth (GoldRequest.active P + GoldRequest.spares P))

abbrev outer (P : Record.Plan) (sel : Selection) := generator sel (GoldRequest.active P + 2049)

include lim in
private theorem geometry (sel : Selection) :
    FFT.root (height P) (original P sel) ∧
    ((layout P).late sel).roots = Coset.points (2^height P) (original P sel) 1 := by
  let r := GoldRequest.active P + GoldRequest.spares P
  have room := Nat.le_of_eq (GoldRequest.spares_spec P).2.symm
  have size : NativeProjection.size r = rows P := by
    unfold r
    rw [size_eq,padded]
  have small := (LinkedComplete.dimensions r (by rw [size]; exact lim.native)).2.1
  unfold LinkedComplete.rounds at small
  have d : NativeProjection.depth r ≤ 127 := by omega
  have lo : 2 ≤ rows P := Nat.le_max_left _ _
  have pos : 1 ≤ height P := (Nat.le_log2 (by omega : rows P ≠ 0)).mpr lo
  have level : height P = NativeProjection.depth r + 1 := by
    unfold NativeProjection.depth
    rw [size]
    unfold height at *
    omega
  constructor
  · rw [level]
    exact PrimeField.checked_radix sel.passed d
  · have h := (GoldRequest.schedule_spec P _ sel room d).2.2.2
    rw [GoldLateAccept.rows_eq lim.native,← size]
    exact h

variable (k : Seed (Field sel)) (d : (script lim ok).late.s.Coins)

def cells : Array (Cell (Field sel)) :=
  let t := (script lim ok).late
  let active := MaskedWire.selectors (F:=Field sel) (MaskedSound.layout P)
  (active.map activeCell ++ t.s.reserve.attach.map (reserveCell t.s t.b k d)).toArray

theorem cells_eq :
    let t := (script lim ok).late
    cells lim ok k d = (t.s.roots.map (reference t.s t.b k d)).toArray := by
  intro t
  unfold cells
  rw [← (script lim ok).order]
  exact congrArg List.toArray (values t.s t.b k d t.layout.valid
    (GoldRequest.scalar_layout P sel).1)

def get {F : Type} [Lean.Grind.Field F] (table : Array (Cell F)) (j : Slot) (i : Nat) : F :=
  ((table[i]?).map fun row => pick row j).getD 0

def compile : Cell (Array (Field sel)) :=
  let table := cells lim ok k d
  pack fun j => coefficients (height P) (original P sel) (get table j)

theorem polynomial_eq (j : Slot) (z : Field sel) :
    let t := (script lim ok).late
    FFT.polynomial (height P) (original P sel)⁻¹ (get (cells lim ok k d) j) z =
    Opening.interpolate t.s.n (fun x => pick (reference t.s t.b k d x) j) t.s.roots z := by
  intro t
  have bound : t.s.n = 2^height P := (count P sel).trans (GoldLateAccept.rows_eq lim.native).symm
  have domain := t.layout.valid.domain
  rw [bound] at domain ⊢
  obtain ⟨root,ordered⟩ := geometry lim sel
  apply polynomial domain root (PrimeField.checked_odd sel.passed) ordered
  intro i hi
  rw [get,cells_eq]
  change (((((layout P).late sel).roots.map _).toArray[i]?).map _).getD 0 = _
  rw [ordered]
  simp [Coset.points,hi,Lean.Grind.Semiring.one_mul,t]

section
variable {F : Type} [Lean.Grind.Field F]

def columnShift (s a : F) : Slot → F
  | .inl _ => s
  | .inr _ => a*s

def outside (cs : Cell (Array F)) (u : F) : Cell F :=
  pack fun j => evaluate (pick cs j) u

def grid (cs : Cell (Array F)) (level : Nat) (g s a : F) : Cell (Array F) :=
  pack fun j => grow level g (columnShift s a j) (pick cs j)

def lookup (table : Cell (Array F)) (i : Nat) : Cell F :=
  pack fun j => ((pick table j)[i]?).getD 0

private theorem vanish (xs : List F) (u a : F) :
    xs.foldl (fun acc x => acc * (u-x)) a = a * Streaming.factors xs u := by
  induction xs generalizing a with
  | nil => simp [Streaming.factors]; grind
  | cons x xs ih => rw [List.foldl_cons,ih,Streaming.factors]; grind

-- Share the public denominator among all three auxiliary coordinates
-- and across subsequent reads of this row.
def send (s : Schedule F) (u : F) (c : Cell F) : Air.Row F × (Column → F) :=
  let m := (GoldRequest.vanishing (s.active ++ s.alignment) u)⁻¹
  let x := c.2.1*m
  let y := c.2.2.1*m
  let z := c.2.2.2*m
  (c.1,fun j => match j with | .x => x | .y => y | .z => z)

private theorem ext {A : Type} {x y : Cell A} (h : ∀ j, pick x j = pick y j) : x = y := by
  have id (z : Cell A) : pack (pick z) = z := rfl
  rw [← id x,funext h,id]

variable [DecidableEq F]

def direct (s : Schedule F) (b : F) (k : Seed F) (d : s.Coins) (x y : F) : Cell F :=
  (wires s (fun _ _ => 0) b k d x,noise s d .x y,noise s d .y y,noise s d .z y)

theorem direct_eq (s : Schedule F) (b : F) (k : Seed F) (d : s.Coins) (x y : F)
    (j : Slot) :
    pick (direct s b k d x y) j =
      Opening.interpolate s.n (fun r => pick (reference s b k d r) j) s.roots
        (match j with | .inl _ => x | .inr _ => y) := by
  cases j <;> rename_i c <;> cases c <;> rfl

theorem send_eq (s : Schedule F) (b : F) (k : Seed F) (d : s.Coins) (a x : F) :
    send s a (direct s b k d x a) =
      (wires s (fun _ _ => 0) b k d x,fun j =>
        noise s d j a / ReserveFactor.Z s a) := by
  apply Prod.ext
  · rfl
  · funext j
    cases j <;> simp only [send,direct,GoldRequest.vanishing,vanish,
      Lean.Grind.Semiring.one_mul,Lean.Grind.Field.div_eq_mul_inv,ReserveFactor.Z]
end

theorem outside_eq :
    let t := (script lim ok).late
    outside (compile lim ok k d) u = direct t.s t.b k d u u := by
  intro t
  apply ext
  intro j
  rw [outside,pick_pack,compile,pick_pack,evaluate_eq,polynomial_eq,direct_eq]
  cases j <;> rfl

theorem lookup_eq {i : Nat} (hi : i < 2^(height P+2)) :
    let t := (script lim ok).late
    let x := shift P sel * outer P sel ^ i
    lookup (grid (compile lim ok k d) (height P) (outer P sel) (shift P sel) t.scale) i =
      direct t.s t.b k d x (t.scale*x) := by
  intro t x
  apply ext
  intro j
  have root : FFT.root (height P+2) (outer P sel) := ProtectedDraws.Profile.cert P sel lim.native
  rw [lookup,pick_pack,grid,pick_pack,compile,pick_pack,
    grow_eq _ _ _ _ _ root hi,polynomial_eq,direct_eq]
  cases j
  · rfl
  · simp only [columnShift,Lean.Grind.Semiring.mul_assoc,x,t]

def claims : View (Field sel) :=
  let t := (script lim ok).late
  let pair := send t.s u (outside (compile lim ok k d) u)
  ⟨pair.1,pair.2,[]⟩

theorem claims_eq :
    claims lim ok k d = (script lim ok).late.observed (fun _ _ => 0) k d := by
  rw [claims,outside_eq]
  simp only [send_eq]
  rfl

def observe (ids : List Nat) : View (Field sel) :=
  let t := (script lim ok).late
  let cs := compile lim ok k d
  let pair := send t.s u (outside cs u)
  let table := grid cs (height P) (outer P sel) (shift P sel) t.scale
  let points := (Merkle.Batch.paired (height P+1) ids).map fun i =>
    let x := shift P sel * outer P sel ^ i
    (x,send t.s (t.scale*x) (lookup table i))
  ⟨pair.1,pair.2,points⟩

theorem observe_eq (ids : List Nat) :
    let t := (script lim ok).late
    let xs := MaskedView.samples (outer P sel) (shift P sel) (height P+1) ids
    observe lim ok k d ids = ReserveView.observe t.s t.b t.u t.scale xs (fun _ _ => 0) k d := by
  intro t xs
  have points := MaskedView.paired_eq (ProtectedDraws.Profile.cert P sel lim.native)
    (shift P sel) ids
  change (Merkle.Batch.paired (height P+1) ids).map (fun i => shift P sel * outer P sel^i) = xs at points
  rw [observe,outside_eq,← points]
  simp only [send_eq,ReserveView.observe,ReserveView.expose,view,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [lookup_eq lim ok k d (Merkle.Batch.paired_range _ _ i hi)]
  simp only [send_eq]
  rfl

#print axioms claims_eq
#print axioms observe_eq
end No.SimulationLate
