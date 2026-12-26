import Record

/- Encoding used as input to No/integer-opening/v1. A plan fixes the
   width and wire order. The hash function itself is external. -/
namespace No.Encoding
open Record

abbrev Bytes := List UInt8

def little : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => x.toUInt8 :: little n (x/256)

def decode : Bytes → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * decode rest

theorem little_length (n x) : (little n x).length = n := by
  induction n generalizing x <;> simp_all [little]

theorem decode_lt (b : Bytes) : decode b < 256^b.length := by
  induction b with
  | nil => decide
  | cons x xs ih =>
    have : x.toNat < 256 := x.toNat_lt
    rw [decode,List.length_cons,Nat.pow_succ]
    omega

theorem little_decode (b : Bytes) : little b.length (decode b) = b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    have lt : x.toNat < 256 := x.toNat_lt
    have low (n : Nat) : (x.toNat+256*n).toUInt8 = x := by
      apply UInt8.toNat_inj.mp
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt lt)
    rw [List.length_cons,decode,little,low,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt lt,Nat.zero_add,ih]

theorem roundtrip {n x : Nat} (fit : x < 256^n) : decode (little n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [little,decode]
    simp at fit
    exact fit.symm
  | succ n ih =>
    rw [Nat.pow_succ] at fit
    rw [little,decode,ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr fit)]
    exact Nat.mod_add_div x 256

def limbBytes : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => little 2 (x%65536) ++ limbBytes n (x/65536)

theorem two_bytes (n x : Nat) : limbBytes n x = little (2*n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [limbBytes, ih, Nat.mul_succ, little, little, little, little, little]
    have lo : (x%65536).toUInt8 = x.toUInt8 := by
      apply UInt8.toNat_inj.mp
      change x%65536%256 = x%256
      exact Nat.mod_mod_of_dvd _ (by decide)
    have hi : ((x%65536)/256).toUInt8 = (x/256).toUInt8 := by
      rw [show 65536=256*256 by decide,Nat.mod_mul_left_div_self]
      apply UInt8.toNat_inj.mp
      exact Nat.mod_mod _ _
    rw [lo,hi,Nat.div_div_eq_div_mul]
    rfl

def cells (n : Nat) (xs : List Nat) : Bytes := xs.flatMap (limbBytes n)

theorem cells_injective {n : Nat} {xs ys : List Nat}
    (width : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < 2^(16*n)) (hy : ∀ y ∈ ys, y < 2^(16*n))
    (same : cells n xs = cells n ys) : xs = ys := by
  have cap : 2^(16*n) = 256^(2*n) := by rw [Nat.pow_mul, Nat.pow_mul 256]
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at width
    | cons y ys =>
      simp only [cells,List.flatMap_cons,two_bytes] at same
      obtain ⟨head,tail⟩ := List.append_inj same
        ((little_length _ _).trans (little_length _ _).symm)
      have eq := congrArg decode head
      rw [roundtrip (cap ▸ hx x (by simp)), roundtrip (cap ▸ hy y (by simp))] at eq
      have rest := ih (by simpa using width : xs.length = ys.length)
        (fun a ha => hx a (by simp [ha])) (fun a ha => hy a (by simp [ha])) tail
      rw [eq,rest]

theorem inputs_unique {slots xs inputs other}
    (a : Binds slots inputs xs) (b : Binds slots other xs) : inputs = other := by
  induction a generalizing other with
  | nil => cases b; rfl
  | constant _ ih => cases b with | constant h => exact ih h
  | variableSlot _ ih => cases b with | variableSlot h => exact congrArg _ (ih h)

def message (n : Nat) (planHash nonce : Bytes) (xs : List Nat) :=
  "No/integer-opening/v1".toUTF8.data.toList ++ (planHash ++ (nonce ++ cells n xs))

/-- Equal preimages for one plan imply the same nonce, all wire values
    and the same input assignment, including repeated and unused wires. -/
theorem unique_opening {p : Plan} {n : Nat} {inputs other xs ys : List Nat}
    {nonce nonce' digest : Bytes} (width : p.width = 16*n)
    (a : prepare p inputs = some xs) (b : prepare p other = some ys)
    (na : nonce.length = 32) (nb : nonce'.length = 32)
    (eq : message n digest nonce xs = message n digest nonce' ys) :
    nonce = nonce' ∧ xs = ys ∧ inputs = other := by
  obtain ⟨ba,ra⟩ := prepare_iff.mp a
  obtain ⟨bb,rb⟩ := prepare_iff.mp b
  unfold message at eq
  have tail := List.append_inj_right (List.append_inj_right eq rfl) rfl
  obtain ⟨same,body⟩ := List.append_inj tail (na.trans nb.symm)
  have cellsEq := cells_injective (ba.width.trans bb.width.symm)
    (by rw [← width]; exact ra.1) (by rw [← width]; exact rb.1) body
  subst ys
  exact ⟨same,rfl,inputs_unique ba bb⟩

#print axioms decode_lt
#print axioms little_decode
#print axioms roundtrip
#print axioms two_bytes
#print axioms cells_injective
#print axioms unique_opening
end No.Encoding
