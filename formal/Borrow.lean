import Limbs

/- Model the two overflowing subtractions and OR of the borrow flags for
   each word. A borrow or carry is represented by a natural below two. -/
namespace No.Borrow
open Montgomery Limbs
variable (base : Nat)

def diff (x y : Nat) := if y ≤ x then x-y else base+x-y

def flag (x y : Nat) := if x < y then 1 else 0

def minusWord (a b c : Nat) :=
  let z := diff base a b
  (diff base z c, max (flag a b) (flag z c))

theorem minus_correct {x y c : Nat} (baseOK : 1 < base)
    (hx : x < base) (hy : y < base) (hc : c ≤ 1) :
    let out := minusWord base x y c
    out.1 < base ∧ out.2 ≤ 1 ∧ out.1 + y+c = x+out.2*base := by
  simp only [minusWord, diff, flag]
  split <;> split <;> split <;> split <;> simp <;> omega

def minus : List Nat → List Nat → Nat → List Nat × Nat
  | a::xs, b::ys, c =>
    let step := minusWord base a b c
    let next := minus xs ys step.2
    (step.1 :: next.1,next.2)
  | _, _, c => ([], c)

theorem exact {xs ys : List Nat} {c : Nat} (baseOK : 1 < base)
    (hx : Valid base xs) (hy : Valid base ys) (same : ys.length = xs.length) (hc : c ≤ 1) :
    let out := minus base xs ys c
    Valid base out.1 ∧ out.1.length = xs.length ∧ out.2 ≤ 1 ∧
    value base out.1 + value base ys + c = value base xs + out.2 * base^xs.length := by
  induction xs generalizing ys c with
  | nil =>
    cases ys with
    | nil => simp [minus,Valid,value,hc]
    | cons => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨xl,xsOK⟩ := (Limbs.cons base).mp hx
      obtain ⟨yl,ysOK⟩ := (Limbs.cons base).mp hy
      obtain ⟨fitsWord,bit,word⟩ := minus_correct base baseOK xl yl hc
      obtain ⟨tail,size,last,eq⟩ := ih xsOK ysOK (by simpa using same) bit
      refine ⟨(Limbs.cons base).mpr ⟨fitsWord,tail⟩,congrArg Nat.succ size,last,?_⟩
      have scaled := congrArg (fun n => base*n) eq
      simp only [Nat.mul_add] at scaled
      simp only [minus,value,List.length_cons,Nat.pow_succ]
      rw [Nat.mul_comm _ base, Nat.mul_left_comm _ base]
      rw [Nat.mul_comm _ base] at word
      omega

theorem comparison {xs ys : List Nat} (baseOK : 1 < base)
    (hx : Valid base xs) (hy : Valid base ys) (same : ys.length = xs.length) :
    let out := minus base xs ys 0
    (out.2 = 1 ↔ value base xs < value base ys) ∧
    (if out.2 = 1 then value base xs else value base out.1) =
      canonical (value base ys) (value base xs) := by
  obtain ⟨ok,size,bit,eq⟩ := exact base baseOK hx hy same (by decide : 0 ≤ 1)
  have small := Limbs.fits base ok
  rw [size] at small
  have a := Limbs.fits base hx
  have b := Limbs.fits base hy
  rw [same] at b
  dsimp only
  unfold canonical
  rcases Nat.eq_zero_or_pos (minus base xs ys 0).2 with zero | pos
  · rw [zero,Nat.zero_mul] at eq
    split <;> split <;> omega
  · have one : (minus base xs ys 0).2 = 1 := by omega
    rw [one,Nat.one_mul] at eq
    split <;> split <;> omega

def finish (xs qs : List Nat) : List Nat :=
  let d := minus base xs qs 0
  if d.2 = 1 then xs else d.1

def multiply (xs ys qs : List Nat) : Option (List Nat) := do
  let product ← school base ys xs (List.replicate 9 0)
  let reduced ← cancelRows base qs 4 product
  return finish base (reduced.take 4) qs

theorem reduce_four {xs ys qs : List Nat}
    (pos : 1 < base) (low : value base qs % base = 1)
    (widthX : xs.length = 4) (widthY : ys.length = 4) (widthQ : qs.length = 4)
    (hx : Valid base xs) (hq : Valid base qs)
    (hy : value base ys < value base qs)
    (small : 2*value base qs < base^4) :
    ∃ out, multiply base xs ys qs = some out ∧ out.length = 4 ∧
      Valid base out ∧ value base out = mont base (value base qs) 4 (value base xs) (value base ys) := by
  obtain ⟨product,reduced,mul,red,size,ok,cap,result⟩ :=
    scratch base pos low widthX widthY widthQ hx hy small
  have len : (reduced.take 4).length = 4 := by simp [size]
  have good : Valid base (reduced.take 4) :=
    fun x h => ok x (List.mem_of_mem_take h)
  have trim : value base (reduced.take 4) = value base reduced := by
    have fit := Limbs.fits base good
    rw [len] at fit
    have eq := concat base (reduced.take 4) (reduced.drop 4)
    rw [List.take_append_drop,len] at eq
    have modEq := congrArg (fun n => n % base^4) eq
    dsimp only at modEq
    rw [Nat.mod_eq_of_lt cap,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit] at modEq
    exact modEq.symm
  have same := widthQ.trans len.symm
  obtain ⟨valid,dlen,_⟩ := exact base pos good hq same (by decide : 0 ≤ 1)
  have sel := (comparison base pos good hq same).2
  refine ⟨finish base (reduced.take 4) qs, by rw [multiply,mul]; simp [red], ?_, ?_, ?_⟩
  · simp only [finish]; split <;> omega
  · simp only [finish]; split <;> assumption
  · rw [← result, ← trim, ← sel]
    simp only [finish]
    split <;> rfl

theorem result {xs ys qs : List Nat}
    (pos : 1 < base) (low : value base qs % base = 1)
    (widthX : xs.length = 4) (widthY : ys.length = 4) (widthQ : qs.length = 4)
    (hx : Valid base xs) (hq : Valid base qs)
    (hy : value base ys < value base qs)
    (small : 2*value base qs < base^4) :
    ∃ out, multiply base xs ys qs = some out ∧ out.length = 4 ∧
      Valid base out ∧ value base out < value base qs ∧
      (value base out * base^4) % value base qs =
        value base xs*value base ys % value base qs := by
  obtain ⟨out,ran,len,valid,eq⟩ := reduce_four base pos low widthX widthY widthQ hx hq hy small
  have raw := Limbs.fits base hx
  rw [widthX] at raw
  exact ⟨out,ran,len,valid,by rw [eq]; exact correct (by omega) low raw hy⟩

#print axioms reduce_four
#print axioms result
#print axioms minus_correct
#print axioms exact
#print axioms comparison
end No.Borrow
