import FastExtend
import MaskSampler
import Std.Data.HashMap.Lemmas

/- Store a sampled vector by field point, so that repeated and
   adaptively chosen reads reuse the same transform. -/
namespace No.FastMask
variable {F K V : Type} [Lean.Grind.Field F] [BEq K] [Hashable K]

private def fill (key : F → K) (g : F) (a : Array V) (zero : V) :
    Nat → Nat → F → Std.HashMap K V → Std.HashMap K V
  | 0, _, _, t => t
  | n+1, i, s, t =>
    fill key g a zero n (i+1) (s*g) (t.insert (key s) (a[i]?.getD zero))

structure Cache (F V : Type) where
  read : F → V

instance : CoeFun (Cache F V) (fun _ => F → V) := ⟨Cache.read⟩

def index (key : F → K) (n : Nat) (g s : F) (a : Array V) (zero : V) : Cache F V :=
  let t := fill key g a zero n 0 s (Std.HashMap.emptyWithCapacity n)
  ⟨fun x => t[key x]?.getD zero⟩

section
variable [DecidableEq F] [LawfulBEq K] {key : F → K}

omit [DecidableEq F] in
private theorem head (n : Nat) (g s : F) :
    Coset.points (n+1) g s = s :: Coset.points n g (s*g) := by
  rw [Coset.points,List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Lean.Grind.Semiring.pow_zero,
    Lean.Grind.Semiring.mul_one,Coset.points]
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_def]
  rw [Lean.Grind.Semiring.pow_succ]
  grind

private theorem filled (inj : ∀ x y, key x = key y → x = y) {n i : Nat}
    {g s : F} {a : Array V} {zero : V} {f : F → V} (x : F) (t : Std.HashMap K V)
    (same : ∀ j < n, a[i+j]?.getD zero = f (s*g^j)) :
    (fill key g a zero n i s t)[key x]?.getD zero =
      if x ∈ Coset.points n g s then f x else t[key x]?.getD zero := by
  induction n generalizing s i t with
  | zero => simp [fill,Coset.points]
  | succ n ih =>
    rw [fill,head,ih (same := by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega,same _ (by omega),Lean.Grind.Semiring.pow_succ]
      congr 1; grind)]
    by_cases eq : s = x
    · subst x
      have first := same 0 (by omega)
      simp only [Nat.add_zero,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one] at first
      simp [first]
    · have diff : key s ≠ key x := fun h => eq (inj _ _ h)
      simp [Std.HashMap.getElem?_insert,diff,Ne.symm eq]

theorem index_eq (inj : ∀ x y, key x = key y → x = y) {n : Nat}
    {g s : F} {a : Array V} {zero : V} {f : F → V}
    (same : ∀ i < n, a[i]?.getD zero = f (s*g^i)) (x : F) :
    index key n g s a zero x = if x ∈ Coset.points n g s then f x else zero := by
  dsimp only [index]
  rw [filled inj (f:=f) _ _ (by simpa using same)]
  simp
end

-- A coefficient tape is already in ascending degree order. Twist its
-- first 2n entries once, with zeroes in the remaining half.
def twisted (k : Nat) (s : F) (cs : List F) : Cache Nat F :=
  let a := cs.toArray
  let n : Nat := 2^(k+1)
  let t := FastExtend.powers s n 1 #[]
  ⟨fun i => if i < n then a[i]?.getD 0 * t[i]?.getD 0 else 0⟩

private theorem twisted_eq (k : Nat) (s : F) (cs : List F) :
    (twisted k s cs).read = FFT.padded (k+1) s (fun i => cs[i]?.getD 0) := by
  funext i
  by_cases h : i < 2^(k+1)
  · simp only [twisted,FFT.padded,if_pos h,List.getElem?_toArray,FastExtend.power _ h]
  · simp only [twisted,FFT.padded,if_neg h]

theorem exact {k n : Nat} {g : F} (cert : FFT.root (k+2) g)
    (s : F) (cs : MaskSampler.Coeff F n) (size : n = 2^k)
    {i : Nat} (hi : i < 2^(k+2)) :
    FFT.fft (k+2) g (twisted k s cs.val).read i = MaskSampler.eval cs.val (s*g^i) := by
  subst n
  rw [twisted_eq,← MaskSampler.transformed cert s cs hi,MaskSampler.transform,
    InPlace.forward cert _ hi,FFT.forward cert _ hi]
  rfl

section
variable [DecidableEq F] [LawfulBEq K] {key : F → K} {n k : Nat} {xs : List F}
    {g s : F} (dom : Extraction.Domain n xs) (cs : MaskSampler.Coeff F n)
    (a : Array F) (points : xs = Coset.points (2^(k+2)) g s)
    (same : ∀ i < 2^(k+2), a[i]?.getD 0 = MaskSampler.eval cs.val (s*g^i))
    (inj : ∀ x y, key x = key y → x = y)

include points same inj in
theorem agrees : (index key (2^(k+2)) g s a 0).read = (MaskSampler.sample dom cs).val := by
  funext x
  exact (index_eq inj same x).trans (by simp only [MaskSampler.sample,points])

include points same inj in
def sample : MaskedView.Space n xs :=
  ⟨(index key (2^(k+2)) g s a 0).read,by
    rw [agrees dom cs a points same inj]
    exact (MaskSampler.sample dom cs).property⟩

include points same inj in
theorem sample_eq : sample dom cs a points same inj = MaskSampler.sample dom cs :=
  Subtype.ext (agrees dom cs a points same inj)

include points same in
theorem vector (len : a.size = 2^(k+2)) :
    a = Array.ofFn (fun i : Fin (2^(k+2)) => (MaskSampler.sample dom cs).val (s*g^i.val)) := by
  apply Array.ext (by rw [len,Array.size_ofFn])
  intro i hi _
  have hi' : i < 2^(k+2) := by rwa [len] at hi
  have hit : s*g^i ∈ xs := by
    rw [points]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi',rfl⟩
  have eq := same i hi'
  rw [Array.getElem?_eq_getElem hi,Option.getD_some] at eq
  rw [Array.getElem_ofFn]
  exact eq.trans (if_pos hit).symm
end

#print axioms index_eq
#print axioms exact
#print axioms sample_eq
#print axioms vector
end No.FastMask
