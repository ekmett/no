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

theorem punctuation (n : Nat) :
    let cs := (toString n).data
    (∀ c : Char, c.isDigit = false → c ∉ cs) ∧ cs.filter Char.isDigit = cs ∧
      decimalValue cs = n := by
  obtain ⟨digits,value⟩ := decimal n
  exact ⟨fun c h mem => Bool.noConfusion (h.symm.trans (digits c mem)),
    List.filter_eq_self.mpr digits,value⟩

-- Bare signed words occur in both visible and hidden portions of
-- a checked certificate. A zero magnitude always prints as "0".
def signed (z : Int) :=
  if z < 0 then "-" ++ toString z.natAbs else toString z.natAbs

-- For any fixed head, one ASCII space separates adjacent fields.
def spaced (xs : List String) := xs.flatMap (fun x => ' ' :: x.data)

theorem separated (head : String) (xs : List String) :
    (String.intercalate " " (head::xs)).data = head.data ++ spaced xs := by
  induction xs generalizing head with
  | nil => exact (List.append_nil head.data).symm
  | cons x xs ih =>
    change (String.intercalate " " ((head ++ " " ++ x)::xs)).data = _
    rw [ih]
    simp [spaced]

private theorem first (x : String) (xs : List String) (word : ' ' ∉ x.data) :
    (x.data ++ spaced xs).takeWhile (· != ' ') = x.data := by
  rw [List.takeWhile_append_of_pos]
  · cases xs <;> simp [spaced]
  · exact fun c mem => bne_iff_ne.mpr (fun h => word (h ▸ mem))

theorem spaced_unique {xs ys : List String}
    (left : ∀ x ∈ xs, ' ' ∉ x.data) (right : ∀ y ∈ ys, ' ' ∉ y.data)
    (same : spaced xs = spaced ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [spaced] at *
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hx,tx⟩ := List.forall_mem_cons.mp left
      obtain ⟨hy,ty⟩ := List.forall_mem_cons.mp right
      change ' ' :: (x.data ++ spaced xs) = ' ' :: (y.data ++ spaced ys) at same
      have raw := (List.cons.inj same).2
      have word := congrArg (List.takeWhile (· != ' ')) raw
      rw [first _ _ hx,first _ _ hy] at word
      obtain rfl := String.ext word
      rw [ih tx ty (List.append_cancel_left raw)]

#print axioms spelling
#print axioms decimal
#print axioms punctuation
#print axioms separated
#print axioms spaced_unique
end No.DecimalText
