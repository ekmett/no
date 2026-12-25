import Std

/- Decimal spelling shared by bounded records and unbounded answers.
   The width constraint belongs to the reader of each format. -/
namespace No.DecimalText

def digitValue (c : Char) := c.toNat - '0'.toNat
def decimalValue (cs : List Char) := cs.foldl (fun x c => x*10+digitValue c) 0

-- Counting the decimal budget down, independently of the printer's
-- fuel, proves both parse-after-print and the bound on token length.
private theorem printed_prefix {budget n fuel : Nat} (nonzero : 0 < budget)
    (bound : n < 10^budget) (enough : n < fuel) (ds : List Char) :
    ∃ cs, Nat.toDigitsCore 10 fuel n ds = cs ++ ds ∧ cs ≠ [] ∧ cs.length ≤ budget ∧
      (∀ c ∈ cs, c.isDigit = true) ∧ decimalValue cs = n := by
  induction budget generalizing fuel n ds with
  | zero => contradiction
  | succ k ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      have digit : ∀ a : Fin 10, (Nat.digitChar a).isDigit = true ∧
          digitValue (Nat.digitChar a) = a.val := by decide
      have ⟨valid,value⟩ := digit ⟨n%10,by omega⟩
      change (Nat.digitChar (n%10)).isDigit = true at valid
      change digitValue (Nat.digitChar (n%10)) = n%10 at value
      rw [Nat.pow_succ] at bound
      rw [Nat.toDigitsCore]
      split
      · exact ⟨[Nat.digitChar (n%10)],rfl,by simp,by simp,by simpa using valid,by
          simpa [decimalValue,show n%10 = n by omega] using value⟩
      · have pos : 0 < k := by
          cases k with
          | zero => simp at bound; omega
          | succ => omega
        obtain ⟨pre,eq,_,size,digits,parsed⟩ :=
          ih pos (n:=n/10) (fuel:=f) (by omega) (by omega) (Nat.digitChar (n%10) :: ds)
        refine ⟨pre ++ [Nat.digitChar (n%10)],by simp [eq],by simp,by simpa using size,?_,?_⟩
        · exact List.forall_mem_append.mpr ⟨digits,by simpa using valid⟩
        · have fold : decimalValue (pre ++ [Nat.digitChar (n%10)]) =
              decimalValue pre * 10 + digitValue (Nat.digitChar (n%10)) := by simp [decimalValue]
          rw [fold,parsed,value]
          omega

theorem spelling {budget n : Nat} (pos : 0 < budget) (bound : n < 10^budget) :
    (toString n).data ≠ [] ∧ (toString n).data.length ≤ budget ∧
    (∀ c ∈ (toString n).data, c.isDigit = true) ∧ decimalValue (toString n).data = n := by
  obtain ⟨cs,repr,nonempty,size,digits,value⟩ :=
    printed_prefix pos bound (Nat.lt_succ_self _) []
  have same : (toString n).data = cs := repr.trans (List.append_nil _)
  rw [same]
  exact ⟨nonempty,size,digits,value⟩

theorem decimal (n : Nat) :
    (∀ c ∈ (toString n).data, c.isDigit = true) ∧ decimalValue (toString n).data = n := by
  have bound := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self : n < 2^n)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) n)
  exact (spelling (by omega : 0 < n+1) (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))).2.2

#print axioms spelling
#print axioms decimal
end No.DecimalText
