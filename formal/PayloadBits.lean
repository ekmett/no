import ByteRound

/- Expand only the integer payload in physical byte order. Every
   suffix coordinate is an unrestricted field entry. Neither the byte
   addresses nor their bit values depend on a selected characteristic. -/
namespace No.PayloadBits
open Encoding WireSumcheck Wiring

def depth (P S : Nat) :=
  let n := 8*P+S
  if n ≤ 1 then 0 else (n-1).log2+1

theorem fits (P S : Nat) : 8*P+S ≤ 2^depth P S := by
  unfold depth
  dsimp only
  split
  · assumption
  · have := @Nat.lt_log2_self (8*P+S-1)
    omega

theorem minimal {P S d : Nat} (cap : 8*P+S ≤ 2^d) : depth P S ≤ d := by
  unfold depth
  dsimp only
  split
  · exact Nat.zero_le _
  · exact (Nat.log2_lt (by omega)).mpr (by omega)

def digit (x j : Nat) := x / 2^j % 2

def bits (b : Bytes) (i : Nat) := digit (b[i/8]?.getD 0).toNat (i%8)

-- Horner evaluation at 2, starting with the least significant bit.
def group {A : Type} [OfNat A 0] [Add A] (v : Nat → A) (i : Nat) : Nat → A
  | 0 => 0
  | n+1 =>
    let rest := group v (i+1) n
    v i + (rest + rest)

def pack (P : Nat) (v : Nat → Nat) : Bytes :=
  List.ofFn fun i : Fin P => (group v (8*i.val) 8).toUInt8

theorem pack_length (P : Nat) (v : Nat → Nat) : (pack P v).length = P := List.length_ofFn

theorem bits_small (b : Bytes) (i : Nat) : bits b i < 2 :=
  Nat.mod_lt _ (by decide)

theorem bits_at (b : Bytes) {j k : Nat} (byte : j < b.length) (bit : k < 8) :
    bits b (8*j+k) = digit b[j].toNat k := by
  rw [bits,Nat.mul_add_div (by decide),Nat.div_eq_of_lt bit,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt bit,List.getElem?_eq_getElem byte]
  rfl

private theorem digit_succ (x k : Nat) : digit x (k+1) = digit (x/2) k := by
  rw [digit,Nat.pow_succ',digit,Nat.div_div_eq_div_mul]

private theorem split {v : Nat → Nat} {i n : Nat} (small : ∀ j < n, v (i+j) < 2) :
    group v i n < 2^n ∧ ∀ j < n, digit (group v i n) j = v (i+j) := by
  induction n generalizing i with
  | zero => simp [group]
  | succ n ih =>
    have low : v i < 2 := small 0 (Nat.zero_lt_succ _)
    obtain ⟨lt,rest⟩ := ih (i:=i+1) (by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact small _ (by omega))
    rw [Nat.pow_succ,group]
    refine ⟨by omega,?_⟩
    rintro (_|j) hj
    · simp only [digit,Nat.pow_zero,Nat.div_one,Nat.add_zero]
      omega
    · rw [digit_succ,show (v i + (group v (i+1) n + group v (i+1) n))/2 =
        group v (i+1) n by omega,rest j (by omega)]
      rw [show i+1+j = i+(j+1) by omega]

theorem bits_pack {P : Nat} {v : Nat → Nat} (small : ∀ i < 8*P, v i < 2)
    {j : Nat} (lt : j < 8*P) : bits (pack P v) j = v j := by
  let i := j / 8
  have live : i < P := by unfold i; omega
  obtain ⟨bound,digits⟩ := split (v:=v) (n:=8) (i:=8*i)
    (fun k hk => small _ (by omega))
  have byte : (pack P v)[i]?.getD 0 = (group v (8*i) 8).toUInt8 := by
    simp [pack,live]
  change digit ((pack P v)[i]?.getD 0).toNat (j%8) = _
  rw [byte]
  change digit (group v (8*i) 8 % 256) (j%8) = _
  rw [Nat.mod_eq_of_lt bound,digits _ (by omega),Nat.div_add_mod]

private theorem join {v : Nat → Nat} {i x n : Nat} (lt : x < 2^n)
    (raw : ∀ j < n, v (i+j) = digit x j) : group v i n = x := by
  induction n generalizing i x with
  | zero => simp at lt; exact lt.symm
  | succ n ih =>
    rw [Nat.pow_succ] at lt
    have tail := ih (i:=i+1) (x:=x/2) (by omega) (by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega,raw _ (by omega),digit_succ])
    have low := raw 0 (by omega)
    rw [Nat.add_zero,digit,Nat.pow_zero,Nat.div_one] at low
    rw [group,tail,low]
    omega

theorem pack_bits (b : Bytes) : pack b.length (bits b) = b := by
  apply List.ext_getElem (pack_length ..)
  intro j _ hj
  have eq := join (v:=bits b) (i:=8*j) (n:=8) (x:=b[j].toNat) b[j].toNat_lt
    (fun _ hk => bits_at b hj hk)
  simp [pack,eq]

section Field
variable {F : Type} [Lean.Grind.Field F]

def support (F : Type) [Lean.Grind.Field F] (P : Nat) : Vector F :=
  fun i => if i < 8*P then 1 else 0

def collapse (P S : Nat) (v : Vector F) : Vector F := fun i =>
  if i < P then group v (8*i) 8
  else if i < P+S then v (8*P+(i-P)) else 0

def lift (P S : Nat) (w : Vector F) : Vector F := fun i =>
  if i < 8*P then (2:F)^(i%8) * w (i/8)
  else if i < 8*P+S then w (P+(i-8*P)) else 0

theorem lift_bit (P S : Nat) (w : Vector F) {j k : Nat} (byte : j < P) (bit : k < 8) :
    lift P S w (8*j+k) = (2:F)^k * w j := by
  rw [lift,if_pos (by omega),Nat.mul_add_div (by decide),Nat.div_eq_of_lt bit,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt bit]

theorem suffix (P S : Nat) (v w : Vector F) {j : Nat} (lt : j < S) :
    collapse P S v (P+j) = v (8*P+j) ∧ lift P S w (8*P+j) = w (P+j) := by
  simp [collapse,lift,lt] <;> omega

private theorem grouped (v : Vector F) (i n : Nat) (w : F) :
    dot (fun j => v (i+j)) (fun j => (2:F)^j * w) n = w * group v i n := by
  induction n generalizing i w with
  | zero => simp only [dot,group]; grind
  | succ n ih =>
    rw [WireOpening.dot_first,group]
    have offset : (fun j => v (i+(j+1))) = (fun j => v (i+1+j)) := by
      funext j
      rw [show i+(j+1) = i+1+j by omega]
    have next : (fun j : Nat => (2:F)^(j+1) * w) = (fun j : Nat => (2:F)^j * (2*w)) := by
      funext j
      rw [Lean.Grind.Semiring.pow_succ]
      grind
    rw [offset,next,ih,Nat.add_zero,Lean.Grind.Semiring.pow_zero]
    grind

private theorem split_dot (v w : Vector F) (n k : Nat) :
    dot v w (n+k) = dot v w n + dot (fun i => v (n+i)) (fun i => w (n+i)) k := by
  induction k with
  | zero => simp only [dot,Nat.add_zero]; grind
  | succ k ih => rw [Nat.add_succ,dot,ih,dot]; grind

private theorem same {n : Nat} (v : Vector F) {w z : Vector F}
    (h : ∀ i < n, w i = z i) : dot v w n = dot v z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,dot,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem padded (v w : Vector F) {size n : Nat} (bound : size ≤ n)
    (off : ∀ i, size ≤ i → w i * v i = 0) : dot v w n = dot v w size := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le bound
  clear bound
  induction k with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,dot,off _ (Nat.le_add_right ..),ih]; grind

/-- Every request has the same dot product after reassembly, even
    before checking that the corresponding field cells are bits. -/
theorem transpose (P S : Nat) (v w : Vector F) {n m : Nat}
    (bits : 8*P+S ≤ n) (bytes : P+S ≤ m) :
    dot v (lift P S w) n = dot (collapse P S v) w m := by
  have prefix_sum (i : Nat) (le : i ≤ P) :
      dot v (lift P S w) (8*i) = dot (collapse P S v) w i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have block : dot (fun j => v (8*i+j)) (fun j => lift P S w (8*i+j)) 8 =
          w i * group v (8*i) 8 :=
        (same _ (fun _ h => lift_bit P S w (by omega : i < P) h)).trans (grouped ..)
      rw [Nat.mul_succ,split_dot,block,ih (by omega),dot,collapse,if_pos (by omega)]
  have all (j : Nat) (le : j ≤ S) :
      dot v (lift P S w) (8*P+j) = dot (collapse P S v) w (P+j) := by
    induction j with
    | zero => exact prefix_sum P (Nat.le_refl _)
    | succ j ih =>
      obtain ⟨x,y⟩ := suffix P S v w (by omega : j < S)
      rw [Nat.add_succ,Nat.add_succ,dot,dot,ih (by omega),x,y]
  rw [padded _ _ bits,padded _ _ bytes,all S (Nat.le_refl _)]
  · intro i hi
    rw [collapse,if_neg (by omega),if_neg (by omega)]
    grind
  · intro i hi
    rw [lift,if_neg (by omega),if_neg (by omega)]
    grind

variable {q : Nat}

private theorem cast_group (e : Air.Encoding F q) {v : Vector F} {u : Nat → Nat} {i n : Nat}
    (eq : ∀ j < n, v (i+j) = e.cast (u (i+j))) :
    group v i n = e.cast (group u i n) := by
  induction n generalizing i with
  | zero => exact (WireOpening.zero_cast e).symm
  | succ n ih =>
    have low : v i = e.cast (u i) := eq 0 (by omega)
    have tail := ih (i:=i+1) (by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact eq _ (by omega))
    rw [group,group,low,tail,e.add,e.add]

theorem collapse_prefix (e : Air.Encoding F q) (S : Nat) {v : Vector F} {b : Bytes}
    (ok : ∀ i < 8*b.length, v i = e.cast (bits b i)) {j : Nat} (lt : j < b.length) :
    collapse b.length S v j = e.cast b[j].toNat := by
  have byte := join (v:=bits b) (i:=8*j) (n:=8) (x:=b[j].toNat) b[j].toNat_lt
    (fun _ hk => bits_at b lt hk)
  rw [collapse,if_pos lt,← byte]
  exact cast_group e (fun _ hk => ok _ (by omega))

-- The indicator kills the entire polynomial outside the prefix,
-- including when the supplied vector has nonzero padding.
theorem gate_iff (e : Air.Encoding F q) (P : Nat) (v : Vector F) {n : Nat}
    (room : 8*P ≤ n) :
    (∀ i < n, (ByteRound.prefixFor 2 e.cast).gate (v i) (support F P i) = 0) ↔
    (∀ i < 8*P, ∃ j < 2, v i = e.cast j) := by
  have hit (i : Nat) (lt : i < 8*P) :
      (ByteRound.prefixFor 2 e.cast).gate (v i) (support F P i) = 0 ↔
        ∃ j < 2, v i = e.cast j := by
    rw [ByteRound.prefixFor_gate,support,if_pos lt,Lean.Grind.Semiring.one_mul,
      ByteCheck.vanishes]
    simp only [Lean.Grind.Semiring.mul_one]
  constructor
  · exact fun ok i lt => (hit i lt).mp (ok _ (by omega))
  · intro ok i _
    by_cases lt : i < 8*P
    · exact (hit i lt).mpr (ok i lt)
    · rw [ByteRound.prefixFor_gate,support,if_neg lt,Lean.Grind.Semiring.zero_mul]

/-- Interpret precisely the guarded coordinates. Suffix and padding
    values do not enter this reconstruction. -/
theorem recover (e : Air.Encoding F q) {P n : Nat} {v : Vector F} (room : 8*P ≤ n)
    (clean : ∀ i < n, (ByteRound.prefixFor 2 e.cast).gate (v i) (support F P i) = 0) :
    ∃ b : Bytes, b.length = P ∧ ∀ i < 8*P, v i = e.cast (bits b i) := by
  have h := (gate_iff e P v room).mp clean
  let u (i : Nat) := if lt : i < 8*P then (h i lt).choose else 0
  have small (i : Nat) (lt : i < 8*P) : u i < 2 := by
    unfold u
    rw [dif_pos lt]
    exact (h i lt).choose_spec.1
  refine ⟨pack P u,pack_length P u,?_⟩
  intro i lt
  rw [bits_pack small lt]
  unfold u
  rw [dif_pos lt]
  exact (h i lt).choose_spec.2

theorem unique (e : Air.Encoding F q) (large : 2 ≤ q) {b c : Bytes} (len : b.length = c.length)
    (same : ∀ i < 8*b.length, e.cast (bits b i) = e.cast (bits c i)) : b = c := by
  have eq : bits b = bits c := by
    funext i
    by_cases lt : i < 8*b.length
    · have hit := (e.eq _ _).mp (same i lt)
      rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bits_small b i) large),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bits_small c i) large)] at hit
    · rw [bits,bits,List.getElem?_eq_none (by omega : b.length ≤ i/8),
        List.getElem?_eq_none (by omega : c.length ≤ i/8)]
  exact (pack_bits b).symm.trans (by rw [eq,len,pack_bits])

-- This is an ordinary byte prefix or bit prefix, followed by the
-- indicated number of field elements. Extra input is ignored.
def withSuffix (start S : Nat) (front tail : Vector F) : Vector F := fun i =>
  if i < start then front i else if i < start+S then tail (i-start) else 0

def encode (cast : Nat → F) (b : Bytes) (S : Nat) (tail : Vector F) : Vector F :=
  withSuffix (8*b.length) S (cast ∘ bits b) tail

theorem encoded (e : Air.Encoding F q) (b : Bytes) (S : Nat) (tail : Vector F)
    {n : Nat} (room : 8*b.length ≤ n) :
    ∀ i < n, (ByteRound.prefixFor 2 e.cast).gate (encode e.cast b S tail i)
      (support F b.length i) = 0 := by
  apply (gate_iff e b.length _ room).mpr
  intro i lt
  exact ⟨_,bits_small b i,by simp [encode,withSuffix,lt]⟩

theorem collapse_encode (e : Air.Encoding F q) (b : Bytes) (S : Nat) (tail : Vector F) :
    collapse b.length S (encode e.cast b S tail) =
      withSuffix b.length S (fun i => e.cast (b[i]?.getD 0).toNat) tail := by
  funext i
  by_cases lt : i < b.length
  · rw [collapse_prefix e S (b:=b) _ lt,withSuffix,if_pos lt,List.getElem?_eq_getElem lt]
    · rfl
    · intro j hj
      simp [encode,withSuffix,hj]
  · rw [collapse,withSuffix,if_neg lt,if_neg lt]
    split
    · rw [encode,withSuffix,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    · rfl

theorem agreement (e : Air.Encoding F q) (b : Bytes) (S : Nat) (tail w : Vector F)
    {n m : Nat} (nb : 8*b.length+S ≤ n) (mb : b.length+S ≤ m) :
    dot (encode e.cast b S tail) (lift b.length S w) n =
      dot (withSuffix b.length S (fun i => e.cast (b[i]?.getD 0).toNat) tail) w m := by
  rw [transpose _ _ _ _ nb mb,collapse_encode]

end Field

#guard
  let b := (List.range 256).map Nat.toUInt8
  pack 256 (bits b) == b

-- The high and low bits have different weights. The suffix can
-- include negative or fractional values and stays in the same order.
#guard
  let b : Bytes := [1,128,0,255]
  let cast := fun n : Nat => (n : Rat)
  let tail := fun i : Nat => if i = 0 then (-3 : Rat) else 5/2
  let v := encode cast b 2 tail
  let w := fun i : Nat => cast (i+1)
  let gate := (ByteRound.prefixFor 2 cast).gate
  (List.range 16).map v == [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] &&
    v 32 == -3 && v 33 == 5/2 && v 34 == 0 &&
    gate (v 33) (support Rat 4 33) == 0 && gate (5/2) (support Rat 4 31) != 0 &&
    depth 4 2 == 6 && dot v (lift 4 2 w) 64 == 1277 &&
    dot (collapse 4 2 v) w 8 == 1277

#print axioms fits
#print axioms minimal
#print axioms bits_at
#print axioms bits_pack
#print axioms pack_bits
#print axioms lift_bit
#print axioms suffix
#print axioms transpose
#print axioms collapse_prefix
#print axioms gate_iff
#print axioms recover
#print axioms unique
#print axioms encoded
#print axioms collapse_encode
#print axioms agreement
end No.PayloadBits
