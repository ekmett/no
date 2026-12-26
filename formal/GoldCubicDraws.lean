import GoldCubic
import FreshDraw

/- Index ordered triples with the constant coefficient varying
   fastest. Freshness here concerns an explicit uniform finite index.
   No distribution on a source of random bytes is assumed or proved. -/
namespace No.GoldCubic
open Goldilocks (p modulus)

private theorem pair_lt {a b n : Nat} (ha : a < p) (hb : b < n) :
    a + p*b < p*n := by
  have le := Nat.mul_le_mul_left p hb
  rw [Nat.mul_succ] at le
  omega

def index (x : E) : Fin (p^3) :=
  let a := (val x).1
  let b := (val x).2.1
  let c := (val x).2.2
  ⟨a+p*(b+p*c),by
    rw [Nat.pow_succ',Nat.pow_two]
    exact pair_lt (PrimeField.val_lt modulus x.c0)
      (pair_lt (PrimeField.val_lt modulus x.c1) (PrimeField.val_lt modulus x.c2))⟩

def read (i : Fin (p^3)) : E :=
  ofTriple (i.val,i.val/p,i.val/p/p)

theorem index_read (i : Fin (p^3)) : index (read i) = i := by
  have pos : 0 < p := Nat.lt_trans (by decide) Goldilocks.size
  have hi : i.val/p/p < p := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.div_lt_iff_lt_mul pos]
    exact i.isLt
  apply Fin.ext
  change i.val%p + p*(i.val/p%p + p*(i.val/p/p%p)) = i.val
  rw [Nat.mod_eq_of_lt hi,Nat.mod_add_div,Nat.mod_add_div]

theorem read_index (x : E) : read (index x) = x := by
  have pos : 0 < p := Nat.lt_trans (by decide) Goldilocks.size
  have cut (a b : Nat) (lt : a < p) : (a + p*b)/p = b := by
    rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add]
  have lo : PrimeField.val modulus x.c0 < p := PrimeField.val_lt modulus x.c0
  have mid : PrimeField.val modulus x.c1 < p := PrimeField.val_lt modulus x.c1
  have hi : PrimeField.val modulus x.c2 < p := PrimeField.val_lt modulus x.c2
  apply val_injective
  simp only [read,index,val,ofTriple,Goldilocks.encoding,PrimeField.val_cast,show modulus.q = p by rfl,
    cut _ _ lo,cut _ _ mid,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,
    Nat.mod_eq_of_lt mid,Nat.mod_eq_of_lt hi]

theorem read_injective {i j : Fin (p^3)} (h : read i = read j) : i = j := by
  rw [← index_read i,← index_read j,h]

private theorem indices (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have same := congrArg Fin.val eq
  simp at same
  omega

theorem uniform : FreshDraw.Fresh (List.finRange (p^3)) read (p^3) := by
  intro a
  have rare : Distance.count (List.finRange (p^3)) (fun i => read i = a) ≤ 1 :=
    Distance.unique (indices _) (fun _ _ _ _ l r => read_injective (l.trans r.symm))
  rw [List.length_finRange]
  simpa using Nat.mul_le_mul_left (p^3) rare

theorem fresh {Ω : Type} {s : List Ω} {draw : Ω → Fin (p^3)}
    (h : FreshDraw.Fresh s draw (p^3)) : FreshDraw.Fresh s (read ∘ draw) (p^3) := by
  intro a
  have same : (fun x => read (draw x) = a) = (fun x => draw x = index a) := by
    funext x
    exact propext ⟨fun eq => by rw [← eq,index_read],fun eq => by rw [eq,read_index]⟩
  unfold Function.comp
  rw [same]
  exact h _

#print axioms index_read
#print axioms read_index
#print axioms uniform
#print axioms fresh
end No.GoldCubic
