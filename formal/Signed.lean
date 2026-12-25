import Candidates

/- One bounded natural per signed wire. A common public offset preserves
   equality and order. Only the original inputs are biased. The auxiliary
   values of the comparison compiler are ordinary unsigned distances. -/
namespace No.Signed
open Record

-- k counts the magnitude bits of a word of width k+1.
def bias (k : Nat) : Nat := 2^k
def Fits (k : Nat) (x : Int) : Prop := -(bias k : Int) ≤ x ∧ x < (bias k : Int)
def encode (k : Nat) (x : Int) : Nat := (x + (bias k : Int)).toNat
def decode (k u : Nat) : Int := (u : Int) - (bias k : Int)

theorem roundtrip {k x} (h : Fits k x) :
    encode k x < 2^(k+1) ∧ decode k (encode k x) = x := by
  rw [Nat.pow_succ]
  unfold Fits at h
  unfold decode encode
  unfold bias at *
  omega

theorem canonical {k u} (h : u < 2^(k+1)) :
    Fits k (decode k u) ∧ encode k (decode k u) = u := by
  rw [Nat.pow_succ] at h
  unfold Fits encode decode bias
  omega

theorem order {k x y} (hx : Fits k x) (hy : Fits k y) :
    (encode k x < encode k y ↔ x < y) ∧
    (encode k x ≤ encode k y ↔ x ≤ y) ∧
    (encode k x = encode k y ↔ x = y) := by
  have ex := (roundtrip hx).2
  have ey := (roundtrip hy).2
  unfold decode at ex ey
  omega

theorem strict {k x y} (hx : Fits k x) (hy : Fits k y) (d r : Nat) :
    (encode k x + d = encode k y ∧ 1+r = d) ↔
    x < y ∧ (d : Int) = y - x ∧ r = d-1 ∧ d < 2^(k+1) ∧ r < 2^(k+1) := by
  obtain ⟨_,ex⟩ := roundtrip hx
  obtain ⟨bound,ey⟩ := roundtrip hy
  unfold decode at ex ey
  omega

-- A comparison has a single canonical pair of distances even at
-- equality. The zero product implies one of the additions is trivial.
def Gaps (u v s t h : Nat) := u+s = h ∧ v+t = h ∧ s*t = 0

theorem gaps_iff (u v s t h : Nat) :
    Gaps u v s t h ↔ s = v-u ∧ t = u-v ∧ h = max u v := by
  unfold Gaps
  rw [Nat.mul_eq_zero]
  omega

theorem swap {u v s t h} (ok : Gaps u v s t h) : Gaps v u t s h :=
  ⟨ok.2.1,ok.1,(Nat.mul_comm ..).trans ok.2.2⟩

theorem observations {u v s t h} (k : Nat) (ok : Gaps u v s t h) :
    (decode k u ≤ decode k v ↔ t = 0) ∧
    (decode k u ≥ decode k v ↔ s = 0) ∧
    (decode k u < decode k v ↔ ∃ r, 1 + r = s) ∧
    (decode k u > decode k v ↔ ∃ r, 1 + r = t) ∧
    (decode k u = decode k v ↔ s = 0 ∧ t = 0) ∧
    (decode k u ≠ decode k v ↔ ∃ r, 1 + r = s+t) := by
  have succ (n : Nat) : (∃ r, 1 + r = n) ↔ 0 < n := by
    constructor
    · rintro ⟨r, rfl⟩; omega
    · intro h; exact ⟨n-1, by omega⟩
  have := (gaps_iff ..).mp ok
  simp only [decode, succ]
  omega

theorem gap_width {u v s t h cap : Nat} (ok : Gaps u v s t h)
    (hu : u < cap) (hv : v < cap) : h < cap ∧ s+t < cap := by
  have := (gaps_iff ..).mp ok
  omega

-- A symmetric range reserves the top code. Reflection in the central
-- code is total on the remaining words and exchanges the distances.
theorem reflect {m u v s t h : Nat} (ok : Gaps u v s t h)
    (hu : u ≤ 2*m) (hv : v ≤ 2*m) :
    ((2*m-u : Nat) : Int) - (m : Int) = -((u : Int) - (m : Int)) ∧
    2*m-(2*m-u) = u ∧ Gaps (2*m-u) (2*m-v) t s (2*m-min u v) := by
  have := (gaps_iff ..).mp ok
  rw [gaps_iff]
  omega

-- These identities state the exact integer obligations. Natural sums
-- and products on the right may need extra space in a limb compiler.
theorem arithmetic (k u v w : Nat) :
    (decode k u + decode k v = decode k w ↔ u + v = w + bias k) ∧
    (decode k u - decode k v = decode k w ↔ u + bias k = v + w) ∧
    (decode k u * decode k v = decode k w ↔
      u*v + bias k*bias k + bias k = w + bias k*(u+v)) := by
  unfold decode
  refine ⟨by omega, by omega, ?_⟩
  rw [← Int.ofNat_inj]
  simp only [Int.natCast_add, Int.natCast_mul]
  constructor <;> intro h <;> grind

-- Direct connection to the existing plan compiler. These four gates
-- interpret inputs using one shared bias. Mixed biases are out of scope.
def Rel (k : Nat) (v : Values) : Gate → Prop
  | .lt x y => decode k (v x) < decode k (v y)
  | .le x y => decode k (v x) ≤ decode k (v y)
  | .ne x y => decode k (v x) ≠ decode k (v y)
  | .eq x y => decode k (v x) = decode k (v y)
  | _ => False

def OrderGate : Gate → Prop
  | .add .. | .mul .. => False
  | _ => True

theorem transfer (k : Nat) (v : Values) {g : Gate} (h : OrderGate g) :
    g.holds v ↔ Rel k v g := by
  cases g <;> simp [OrderGate,Gate.holds,Rel,decode] at * <;> omega

theorem compiled {k} {p : Plan} {inputs xs} (width : p.width = k+1)
    (ready : prepare p inputs = some xs)
    (cmp : ∀ g ∈ p.gates, OrderGate g) (scratch : List Nat) :
    check (Compare.compile p) (inputs ++ scratch) = true ↔
      (∀ g ∈ p.gates, Rel k (values xs) g) ∧
      scratch = Compare.witness (values xs) p.gates := by
  rw [Compare.compile_iff ready (by omega)]
  simp only [check, ready, List.all_eq_true, test_iff]
  exact and_congr (forall_congr' fun g => forall_congr' fun hg => transfer k _ (cmp g hg)) Iff.rfl

theorem frequent {k} {p : Plan} {inputs xs scratch ys qs} (width : p.width = k+1)
    (ready : prepare p inputs = some xs)
    (cmp : ∀ g ∈ p.gates, OrderGate g)
    (full : prepare (Compare.compile p) (inputs ++ scratch) = some ys)
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Compare.compile p).gates (values ys) q)
    (many : (Bridge.bits p.width (Compare.compile p).gates - 1) / 253 < qs.length) :
    (∀ g ∈ p.gates, Rel k (values xs) g) ∧
    scratch = Compare.witness (values xs) p.gates := by
  obtain ⟨sep,large⟩ := Candidates.bounds unique cert
  exact (compiled width ready cmp scratch).mp
    ((Compare.compile_iff ready (by omega) scratch).mpr
      (Compare.frequent ready (by omega) full sep large passes many))

#print axioms roundtrip
#print axioms canonical
#print axioms order
#print axioms strict
#print axioms gaps_iff
#print axioms swap
#print axioms observations
#print axioms gap_width
#print axioms reflect
#print axioms arithmetic
#print axioms compiled
#print axioms frequent
end No.Signed
