import Goldilocks

/- A fourfold evaluation domain for the fixed early characteristic.
   The encoding may also live in a larger field. No distribution of
   challenges or field cardinality follows from these hypotheses. -/
namespace No.EarlyGeometry
variable {F : Type} [Lean.Grind.Field F]

def depth (P : Nat) := (max P 231).log2 + 1

theorem padded (P : Nat) : max P 231 < 2^depth P := Nat.lt_log2_self

theorem fits (P : Nat) : depth P ≤ 30 ↔ P < 2^30 := by
  rw [depth,Nat.succ_le_iff,Nat.log2_lt (by omega)]
  omega

-- There are exactly 2^k roots, including in an extension field.
theorem locate_root {k : Nat} {g : F} (cert : FFT.root k g) (nz : (2:F) ≠ 0)
    (x : F) (hx : x^(2^k) = 1) : ∃ i < 2^k, x = g^i := by
  let xs := (List.range (2^k)).map fun i => g^i
  have distinct : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp [xs] at hi hj eq
    exact (Nat.ne_of_lt lt) (FFT.root_injective cert nz hi hj eq)
  by_cases hit : x ∈ xs
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp hit
    exact ⟨i,List.mem_range.mp hi,eq.symm⟩
  have vanish : ∀ z ∈ x::xs, z^(2^k)-1 = 0 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inside
    · grind
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
    rw [Coset.power_power,Nat.mul_comm i,← Coset.power_power g (2^k) i,FFT.root_cycle cert]
    have one : ∀ j : Nat, (1:F)^j = 1 := by
      intro i
      induction i with
      | zero => grind
      | succ i ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind
    rw [one]
    grind
  have deg := (Polynomial.power (F:=F) (2^k)).sub (Polynomial.const _ 1)
  have absurd := deg.zeros (x::xs) (List.nodup_cons.mpr ⟨hit,distinct⟩)
    (by simp [xs]) vanish 0
  have pos := Nat.two_pow_pos k
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [eq,Lean.Grind.Semiring.pow_succ] at absurd
  grind

variable (e : Air.Encoding F Goldilocks.p) (P : Nat)

private theorem zero : e.cast 0 = 0 := by
  have := e.add 0 0
  simp at this
  grind

private theorem one : e.cast 1 = 1 := by
  have nz : e.cast 1 ≠ 0 := by
    rw [← zero e,Ne,e.eq]
    decide
  have sq := e.mul 1 1
  simp at sq
  grind

include e in
theorem odd : (2:F) ≠ 0 := by
  have two : e.cast 2 = 2 := by
    rw [show 2 = 1+1 from rfl,e.add,one]
    grind
  rw [← two,← zero e,Ne,e.eq]
  decide

def outer := e.cast Goldilocks.w ^ (2^(30-depth P) : Nat)
def g := outer e P ^ (4 : Nat)
def h := (g e P)⁻¹

theorem outer_ok (fit : depth P ≤ 30) : FFT.root (depth P + 2) (outer e P) := by
  change outer e P ^ (2^(depth P + 1) : Nat) = -1
  rw [outer,Coset.power_power,← Nat.pow_add,show 30-depth P+(depth P+1)=31 by omega]
  exact PrimeCheck.half_root Goldilocks.size Goldilocks.half e

theorem root (fit : depth P ≤ 30) : FFT.root (depth P) (g e P) := by
  have base := FFT.down (FFT.down (outer_ok e P fit))
  rw [g,show outer e P ^ (4 : Nat) = outer e P * outer e P * (outer e P * outer e P) by grind]
  exact base

theorem inv (fit : depth P ≤ 30) : g e P * h e P = 1 := by
  apply Lean.Grind.Field.mul_inv_cancel
  have cert := FFT.root_cycle (root e P fit)
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos (depth P)))
  rw [eq,Lean.Grind.Semiring.pow_succ] at cert
  grind

theorem locate (fit : depth P ≤ 30) (x : F) (hx : x^(2^depth P) = 1) :
    ∃ i < 2^depth P, x = g e P ^ i := locate_root (root e P fit) (odd e) x hx

-- The shift has order three, since 2^32 - 1 is a nontrivial cube
-- root of unity. Thus even a fourfold domain of size 2^32 fits.
def shift := e.cast (2^32-1)

theorem shift_nonzero : shift e ≠ 0 := by
  rw [shift,← zero e,Ne,e.eq]
  decide

theorem disjoint (j : Nat) : shift e ^ (2^j : Nat) ≠ 1 := by
  have cube : shift e * shift e * shift e = 1 := by
    rw [shift,← e.mul,← e.mul,← one e,e.eq]
    decide
  have ne : shift e ≠ 1 := by
    rw [shift,← one e,Ne,e.eq]
    decide
  have orbit : shift e ^ (2^j : Nat) = shift e ∨
      shift e ^ (2^j : Nat) = shift e * shift e := by
    induction j with
    | zero => left; rw [Nat.pow_zero]; grind
    | succ j ih =>
      rw [Nat.pow_succ,← Coset.power_power]
      rcases ih with ih | ih
      · right; rw [ih]; grind
      · left; rw [ih]; grind
  rcases orbit with h | h <;> rw [h] <;> grind

def pairs := Coset.points (2*2^depth P) (outer e P) (shift e)
theorem arity : (pairs e P).length = 2*2^depth P := Coset.length ..

theorem half (fit : depth P ≤ 30) : outer e P ^ (2*2^depth P : Nat) = -1 := by
  rw [← Nat.pow_succ']
  exact outer_ok e P fit

theorem domain (fit : depth P ≤ 30) :
    Extraction.Domain (2^depth P) (Combined.domain (pairs e P)) := by
  have cert := half e P fit
  have off := disjoint e (depth P + 2)
  let k := (max P 231).log2
  have rows : 2^depth P = 2*2^k := Nat.pow_succ'
  have width : 2^(k+2) = 2*2^depth P := Nat.pow_succ'
  have out := Coset.extension (odd e) (k:=k) (g:=outer e P)
    (by rw [width]; exact cert) (shift_nonzero e) (by rw [← Nat.pow_succ']; exact off)
  rw [width,← rows] at out
  exact out

theorem roots (fit : depth P ≤ 30) :
    Extraction.Roots (2^depth P) (Coset.points (2^depth P) (g e P) 1) := by
  let k := (max P 231).log2
  have cert : g e P ^ (2^k : Nat) = -1 := root e P fit
  rw [show 2^depth P = 2*2^k from Nat.pow_succ']
  exact Coset.trace_roots (odd e) cert

include e in
theorem count_nonzero : (Opening.count (2^depth P) : F) ≠ 0 :=
  Coset.count_nonzero (odd e) _

private theorem rotate {m : Nat} {G : F} (s : F) (cycle : G^m = 1)
    (a : Nat) (le : a ≤ m) :
    ((Coset.points m G s).map (G^a * ·)).Perm (Coset.points m G s) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold Coset.points
  conv => lhs; rw [Nat.add_comm,List.range_add,List.map_append,List.map_append]
  conv => rhs; rw [List.range_add,List.map_append]
  apply List.Perm.trans _ List.perm_append_comm
  simp only [List.map_map,Function.comp_def]
  apply List.Perm.append
  · apply List.Perm.of_eq
    apply List.map_inj_left.mpr
    intro i _
    rw [Lean.Grind.Semiring.pow_add]; grind
  · apply List.Perm.of_eq
    apply List.map_inj_left.mpr
    intro i _
    rw [Lean.Grind.Semiring.pow_add]
    rw [Lean.Grind.Semiring.pow_add] at cycle
    grind

theorem perm (fit : depth P ≤ 30) :
    ((Combined.domain (pairs e P)).map (g e P * ·)).Perm (Combined.domain (pairs e P)) := by
  have total : 2* (2*2^depth P) = 2^(depth P + 2) := by rw [Nat.pow_succ',Nat.pow_succ']
  rw [pairs,← Coset.opposite _ (half e P fit),total]
  exact rotate _ (FFT.root_cycle (outer_ok e P fit)) 4
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ depth P+2))

theorem row_next (fit : depth P ≤ 30) (i : Nat) :
    g e P * g e P ^ i = g e P ^ ((i+1) % (2^depth P)) := by
  let n := 2^depth P
  have cycle : (g e P)^n = 1 := FFT.root_cycle (root e P fit)
  have period (j : Nat) : g e P ^ (n*j) = 1 := by
    induction j with
    | zero => simp; grind
    | succ j ih => rw [Nat.mul_succ,Lean.Grind.Semiring.pow_add,cycle,ih]; grind
  calc
    _ = g e P ^ (i+1) := by rw [Lean.Grind.Semiring.pow_succ]; grind
    _ = g e P ^ ((i+1)%n + n*((i+1)/n)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [Lean.Grind.Semiring.pow_add,period]; grind

-- Public row values pass through the same inverse FFT as private
-- columns. These equalities concern the mathematical transforms.
def column (v : Nat → F) := FFT.polynomial (depth P) (h e P) v

theorem degree (v : Nat → F) : Polynomial.Degree (2^depth P-1) (column e P v) :=
  FFT.polynomial_degree _ _ _

theorem original (fit : depth P ≤ 30) (v : Nat → F) {i : Nat} (hi : i < 2^depth P) :
    column e P v (g e P ^ i) = v i :=
  FFT.original (root e P fit) (inv e P fit) (odd e) v hi

theorem rotated (fit : depth P ≤ 30) (v : Nat → F) (i : Nat) :
    column e P v (g e P * g e P ^ i) = v ((i+1) % (2^depth P)) := by
  rw [row_next e P fit]
  exact original e P fit v (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem extended (fit : depth P ≤ 30) (v : Nat → F) :
    (List.range (2^(depth P+2))).map (FFT.extend (depth P) (h e P) (outer e P) (shift e) v) =
      (Combined.domain (pairs e P)).map (column e P v) := by
  have total : 2* (2*2^depth P) = 2^(depth P + 2) := by rw [Nat.pow_succ',Nat.pow_succ']
  rw [pairs,← Coset.opposite _ (half e P fit),total,Coset.points,List.map_map]
  apply List.map_inj_left.mpr
  intro i hi
  exact FFT.extended _ _ _ _ (outer_ok e P fit) (List.mem_range.mp hi)

theorem concrete (P : Nat) (room : P < 2^30) :
    let e := Goldilocks.encoding
    let n := 2^depth P
    let xs := Combined.domain (pairs e P)
    max P 231 < n ∧ FFT.root (depth P) (g e P) ∧ g e P * h e P = 1 ∧
    (Opening.count n : Goldilocks.F) ≠ 0 ∧ (pairs e P).length = 2*n ∧
    Extraction.Domain n xs ∧ (xs.map (g e P * ·)).Perm xs := by
  intro e n xs
  have fit := (fits P).mpr room
  exact ⟨padded P,root e P fit,inv e P fit,count_nonzero e P,arity e P,
    domain e P fit,perm e P fit⟩

-- First width transition and wraparound from the last outer point.
#guard Id.run do
  let e := Goldilocks.encoding
  let P := 231
  let n := 2^depth P
  let a := outer e P
  let x := shift e
  return n == 256 && depth 255 == 8 && depth 256 == 9 &&
    (pairs e P).length == 512 && g e P * h e P == 1 &&
    x ^ (4*n) != 1 && g e P * (x*a^(4*n-1)) == x * a^3 &&
    depth (2^30-1) == 30 && depth (2^30) == 31

#print axioms locate_root
#print axioms disjoint
#print axioms domain
#print axioms perm
#print axioms original
#print axioms rotated
#print axioms extended
#print axioms concrete
end No.EarlyGeometry
