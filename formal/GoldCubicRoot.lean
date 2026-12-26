import Goldilocks

/- The reduction polynomial X³ − X − 1 has no root in the base field.
   A short multiplication certificate makes X^p − X a unit modulo it. -/
namespace No.GoldCubic
open Goldilocks

-- Multiplying the list of all nonzero residues by a nonzero x permutes
-- the list. Cancelling its product gives Fermat without enumerating it.
section
variable {K : Type} [Lean.Grind.Field K]

private def prod : List K → K
  | [] => 1
  | a::xs => a * prod xs

private theorem perm_prod {xs ys : List K} (h : xs.Perm ys) : prod xs = prod ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [prod,prod,ih]
  | swap => simp only [prod]; grind
  | trans _ _ ih jh => exact ih.trans jh

private theorem scale_prod (x : K) (xs : List K) :
    prod (xs.map (x * ·)) = x^xs.length * prod xs := by
  induction xs with
  | nil => simp only [List.map_nil,prod,List.length_nil,Lean.Grind.Semiring.pow_zero]; grind
  | cons a xs ih =>
    rw [List.map_cons,prod,prod,ih,List.length_cons,Lean.Grind.Semiring.pow_succ]
    grind

private theorem nonzero_prod {xs : List K} (h : ∀ a ∈ xs, a ≠ 0) : prod xs ≠ 0 := by
  induction xs with
  | nil => rw [prod]; grind
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (fun b hb => h b (by simp [hb]))
    rw [prod]
    grind

omit [Lean.Grind.Field K] in
private theorem perm [DecidableEq K] {xs ys : List K} (nd : xs.Nodup)
    (len : xs.length = ys.length) (cover : xs ⊆ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simp [List.length_eq_zero_iff.mp len.symm]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h : x ∈ ys := cover (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨h,ih tail (by simp [List.length_erase_of_mem h,← len]) ?_⟩
    intro y hy
    have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (cover (by simp [hy]))

private theorem fermat [DecidableEq K] (x : K) (hx : x ≠ 0) (xs : List K)
    (nd : xs.Nodup) (members : ∀ a, a ∈ xs ↔ a ≠ 0) : x^(xs.length+1) = x := by
  have shuffle : (xs.map (x * ·)).Perm xs := by
    apply perm _ (List.length_map ..)
    · intro a ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      have := (members y).mp hy
      exact (members _).mpr (by grind)
    · apply List.pairwise_map.mpr
      exact nd.imp fun ne => by grind
  have hold := perm_prod shuffle
  rw [scale_prod] at hold
  have nz := nonzero_prod (xs:=xs) fun a ha => (members a).mp ha
  rw [Lean.Grind.Semiring.pow_succ]
  grind
end

open PrimeField in
private theorem fixed (m : Modulus) (x : Residue m) (hx : x ≠ 0) : x^m.q = x := by
  let f := fun i => (PrimeField.encoding m).cast (i+1)
  let xs := (List.range (m.q-1)).map f
  have pos := m.prime.1
  have get (i : Nat) (hi : i < m.q-1) : val m (f i) = i+1 :=
    (val_cast ..).trans (Nat.mod_eq_of_lt (by omega))
  have nd : xs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro a b ha hb lt eq
    have same := congrArg (val m) eq
    rw [get a (List.mem_range.mp ha),get b (List.mem_range.mp hb)] at same
    omega
  have mem (a : Residue m) : a ∈ xs ↔ a ≠ 0 := by
    have zero : val m 0 = 0 := rfl
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      intro bad
      have eq := get i (List.mem_range.mp hi)
      rw [bad,zero] at eq; omega
    · intro nz
      have small := val_lt m a
      have ne : val m a ≠ 0 := fun h => nz (Fin.ext h)
      refine List.mem_map.mpr ⟨val m a - 1,List.mem_range.mpr (by omega),?_⟩
      show (PrimeField.encoding m).cast (val m a - 1 + 1) = a
      rw [Nat.sub_add_cancel (by omega),cast_val]
  have eq := fermat x hx xs nd mem
  rwa [show xs.length + 1 = m.q by simp only [xs,List.length_map,List.length_range]; omega] at eq

-- The field implementation uses these same ordered coefficients.
structure E where
  c0 : F
  c1 : F
  c2 : F
  deriving DecidableEq

-- At a root, X³ = t + 1 and X⁴ = X² + t. Reduce after every product.
def mul (u v : E) : E :=
  let high := u.c1*v.c2 + u.c2*v.c1
  let top := u.c2*v.c2
  ⟨u.c0*v.c0 + high,
   u.c0*v.c1 + u.c1*v.c0 + high + top,
   u.c0*v.c2 + u.c1*v.c1 + u.c2*v.c0 + top⟩

private def eval (u : E) (x : F) := u.c0 + u.c1*x + u.c2*x*x

private theorem mul_ok (u v : E) {x : F} (root : x*x*x = x+1) :
    eval (mul u v) x = eval u x * eval v x := by
  unfold eval mul
  calc
    _ = u.c0*v.c0 + (u.c0*v.c1 + u.c1*v.c0)*x +
        (u.c0*v.c2 + u.c1*v.c1 + u.c2*v.c0)*x*x +
        (u.c1*v.c2 + u.c2*v.c1 + u.c2*v.c2*x)*(x*x*x) := by rw [root]; grind
    _ = _ := by grind

def t : E := ⟨0,1,0⟩
private def one : E := ⟨1,0,0⟩

private def chain (a b : E) : Nat → E
  | 0 => a
  | n+1 =>
    let y := chain a b n
    mul (mul y y) b

-- The two runs of squarings use p = (2^32 − 1)·2^32 + 1.
private def power : E := mul (chain (chain one t 32) one 32) t

-- Coefficients in increasing degree of the inverse of t^p − t.
-- The kernel verifies their product directly in the three coordinates.
private def witness : E :=
  ⟨encoding.cast 991315191999139912,encoding.cast 15238614666038134874,
   encoding.cast 11086490780951302402⟩

private def diff : E := {power with c1 := power.c1 - 1}

set_option maxRecDepth 4096 in
private theorem certificate : mul diff witness = one := by decide

private theorem exp (a b : E) (n : Nat) {x : F} (root : x*x*x = x+1) :
    eval (chain a b n) x = (eval a x)^(2^n : Nat) * (eval b x)^(2^n-1 : Nat) := by
  induction n with
  | zero =>
    simp only [chain,Nat.sub_self,Lean.Grind.Semiring.pow_zero]
    rw [show (1:Nat) = 0+1 from rfl,Lean.Grind.Semiring.pow_succ,
      Lean.Grind.Semiring.pow_zero]
    grind
  | succ n ih =>
    have e : 2^(n+1)-1 = (2^n-1)*2+1 := by
      have := Nat.two_pow_pos n
      rw [Nat.pow_succ]; omega
    rw [chain,mul_ok _ _ root,mul_ok _ _ root,ih,e,Nat.pow_succ 2 n,
      ← Coset.power_power,Lean.Grind.Semiring.pow_succ (eval b x),← Coset.power_power]
    grind

private theorem identity (x : F) : eval one x = 1 := by
  unfold eval one
  grind

private theorem unit_power (n : Nat) : (1:F)^n = 1 := by
  induction n with
  | zero => exact Lean.Grind.Semiring.pow_zero _
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ,ih,Lean.Grind.Semiring.one_mul]

private theorem reduce {x : F} (root : x*x*x = x+1) : eval power x = x^p := by
  have val : eval t x = x := by unfold eval t; grind
  rw [power,mul_ok _ _ root,exp _ _ _ root,exp _ _ _ root,identity,val,
    unit_power,unit_power,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.mul_one,
    Coset.power_power,← Lean.Grind.Semiring.pow_succ]
  rfl

theorem no_root (x : F) : x*x*x ≠ x+1 := by
  intro root
  have nz : x ≠ 0 := by grind
  have same := (reduce root).trans (fixed modulus x nz)
  have vanishes : eval diff x = 0 := by
    unfold eval at same
    unfold eval diff
    grind
  have eq := mul_ok diff witness root
  rw [certificate,identity,vanishes,Lean.Grind.Semiring.zero_mul] at eq
  exact Lean.Grind.Field.zero_ne_one eq.symm

#print axioms no_root
end No.GoldCubic
