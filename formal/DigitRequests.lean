import DigitAgreement
import WireSumcheck

/- Apply the exact digit identity to a public request on a fixed byte
   sequence. The field supplies canonical coefficients and response.
   The contents and order of the sequence must be bound separately. -/
namespace No.DigitRequests
open DigitAgreement PrimeField Encoding

-- Convert lists once at the point of partial application. All accesses
-- in the running sums then use the original input indices.
@[macro_inline] def byte (bs : Bytes) : Nat → Nat :=
  let a := bs.toArray
  fun i => (a[i]?.getD 0).toNat

@[macro_inline] def coeff (Q : Modulus) (cs : List (Residue Q)) : Nat → Nat :=
  let a := cs.toArray
  fun i => val Q (a[i]?.getD 0)

theorem byte_lt (bs : Bytes) (i : Nat) : byte bs i < 256 := UInt8.toNat_lt _

theorem coeff_lt (Q : Modulus) (cs : List (Residue Q)) (i : Nat) :
    coeff Q cs i < Q.q := val_lt Q _

theorem mass_bound (bs : Bytes) : mass (byte bs) bs.length ≤ 255*bs.length :=
  mass_le fun i _ => Nat.le_of_lt_succ (byte_lt bs i)

theorem small (bs : Bytes) (short : bs.length ≤ 2^20) :
    mass (byte bs) bs.length < 2^28 := by
  have := mass_bound bs
  omega

theorem cast_total {F : Type} [Lean.Grind.Field F] {q : Nat}
    (e : Air.Encoding F q) (x c : Nat → Nat) (n : Nat) :
    e.cast (total x c n) = Wiring.dot (e.cast ∘ x) (e.cast ∘ c) n := by
  induction n with
  | zero => exact WireOpening.zero_cast e
  | succ n ih =>
    rw [total_succ,e.add,e.mul,ih,Wiring.dot]
    simp only [Function.comp_apply]; grind

theorem linear (Q : Modulus) (bs : Bytes) (cs : List (Residue Q))
    (same : cs.length = bs.length) :
    total (byte bs) (coeff Q cs) bs.length % Q.q =
      val Q (WireOpening.linear (encoding Q).cast cs bs) := by
  have weights : (encoding Q).cast ∘ coeff Q cs = WireSumcheck.vector cs := by
    funext i
    simp only [coeff,Function.comp_apply,List.getElem?_toArray,cast_val,WireSumcheck.vector]
  have inputs : (encoding Q).cast ∘ byte bs =
      (fun i => (bs[i]?.map fun b => (encoding Q).cast b.toNat).getD 0) := by
    funext i
    simp only [byte,Function.comp_apply,List.getElem?_toArray]
    cases bs[i]? <;> rfl
  rw [← val_cast,cast_total,weights,inputs,WireSumcheck.linear_dot _ _ _ _ (Nat.le_refl _) same]

theorem agreement (Q : Modulus) (size : Q.q < 2^254)
    (bs : Bytes) (cs : List (Residue Q)) (same : cs.length = bs.length)
    (short : bs.length ≤ 2^20) (y : Residue Q) :
    y = WireOpening.linear (encoding Q).cast cs bs ↔
      ∃ k < 2^28, pack B (partialSum B (byte bs) (coeff Q cs) bs.length) 8 =
        val Q y + k*Q.q := by
  have pos : 0 < Q.q := Nat.lt_trans (by decide) Q.prime.1
  rw [← DigitAgreement.agreement pos size (val_lt Q y) (fun i _ => coeff_lt Q cs i) (small bs short),
    linear Q bs cs same]
  exact ⟨fun h => congrArg (val Q) h.symm,fun h => Fin.ext h.symm⟩

theorem native (sel : NativeProjection.Selection)
    (bs : Bytes) (cs : List (Residue sel.field)) (same : cs.length = bs.length)
    (short : bs.length ≤ 2^20) (y : Residue sel.field) :
    y = WireOpening.linear (encoding sel.field).cast cs bs ↔
      ∃ k < 2^28, pack B (partialSum B (byte bs) (coeff sel.field cs) bs.length) 8 =
        val sel.field y + k*sel.field.q :=
  agreement _ (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1 bs cs same short y

#print axioms cast_total
#print axioms mass_bound
#print axioms linear
#print axioms agreement
#print axioms native
end No.DigitRequests
