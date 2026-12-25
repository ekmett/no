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

theorem digitChar {c : Char} (valid : c.isDigit = true) :
    digitValue c < 10 ∧ Nat.digitChar (digitValue c) = c ∧ (digitValue c = 0 ↔ c = '0') := by
  have range : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le] at valid
    exact valid
  have h : ∀ x : Fin 10, (Nat.digitChar x).toNat = x+48 := by decide
  have lt : digitValue c < 10 := by change c.toNat - 48 < 10; omega
  refine ⟨lt,?_,?_⟩
  · apply Char.ext
    apply UInt32.toNat_inj.mp
    have := h ⟨digitValue c,lt⟩
    change (Nat.digitChar (digitValue c)).toNat = digitValue c + 48 at this
    change (Nat.digitChar (digitValue c)).toNat = c.toNat
    rw [this]
    change c.toNat - 48 + 48 = c.toNat
    omega
  · constructor
    · intro z
      apply Char.ext
      apply UInt32.toNat_inj.mp
      change c.toNat = 48
      change c.toNat - 48 = 0 at z
      omega
    · rintro rfl; rfl

private theorem cursorAt (s : String) : ∀ (cs : List Char) (i : String.Pos),
      (∀ j, i ≤ j → s.get j = String.utf8GetAux cs i j) →
      i.byteIdx + String.utf8ByteSize.go cs = s.endPos.byteIdx →
      (s.anyAux s.endPos (fun c => !c.isDigit) i = false ↔ ∀ c ∈ cs, c.isDigit = true) ∧
      ((∀ c ∈ cs, c.isDigit = true) → String.utf8ByteSize.go cs = cs.length ∧
        ∀ {α : Type} (f : α → Char → α) (v : α), String.foldlAux f s s.endPos i v = cs.foldl f v) := by
  intro cs
  induction cs with
  | nil =>
    intro i _ count
    have stop : ¬i < s.endPos := by
      rw [String.Pos.lt_iff]
      simp [String.utf8ByteSize.go] at count
      omega
    rw [String.anyAux,dif_neg stop]
    refine ⟨by simp,fun _ => ⟨rfl,?_⟩⟩
    intro α f v
    rw [String.foldlAux,dif_neg stop]
    rfl
  | cons c cs ih =>
    intro i reads count
    have get : s.get i = c := by rw [reads i (String.Pos.le_iff.mpr (Nat.le_refl _)),String.utf8GetAux]; simp
    rw [String.utf8ByteSize.go] at count ⊢
    have lt : i < s.endPos := by
      have := c.utf8Size_pos
      rw [String.Pos.lt_iff]
      omega
    rw [String.anyAux,dif_pos lt,get]
    by_cases digit : c.isDigit = true
    · have one : c.utf8Size = 1 := by
        simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at digit
        have upper : c.val ≤ 127 := UInt32.le_trans digit.2 (by decide)
        exact if_pos upper
      have pos : (i+c).byteIdx = i.byteIdx + 1 := by simp [String.Pos.addChar_eq,one]
      have rest : ∀ j, i+c ≤ j → s.get j = String.utf8GetAux cs (i+c) j := by
        intro j after
        rw [String.Pos.le_iff,pos] at after
        have diff : i ≠ j := by intro e; subst j; omega
        rw [reads _ (by rw [String.Pos.le_iff]; omega),String.utf8GetAux,if_neg diff]
      obtain ⟨valid,walk⟩ := ih (i+c) rest (by omega)
      refine ⟨by simpa [digit,String.next,get] using valid,fun all => ?_⟩
      obtain ⟨size,fold⟩ := walk (List.forall_mem_cons.mp all).2
      refine ⟨by rw [size,one]; rfl,?_⟩
      intro α f v
      rw [String.foldlAux,dif_pos lt]
      simp only [String.next,get,List.foldl_cons,fold]
    · simp [digit]

theorem cursor (s : String) :
    (s.anyAux s.endPos (fun c => !c.isDigit) 0 = false ↔ ∀ c ∈ s.data, c.isDigit = true) ∧
    ((∀ c ∈ s.data, c.isDigit = true) → s.utf8ByteSize = s.length ∧
      ∀ {α : Type} (f : α → Char → α) (v : α), s.foldl f v = s.data.foldl f v) := by
  exact cursorAt s s.data 0 (by cases s; intros; rfl) (by cases s; simp [String.endPos,String.utf8ByteSize])

private theorem read_bound (cs : List Char) (good : ∀ c ∈ cs, c.isDigit = true)
    {k v} (small : v < 10^k) :
    cs.foldl (fun x c => x*10+digitValue c) v < 10^(k+cs.length) := by
  induction cs generalizing k v with
  | nil => exact small
  | cons c cs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp good
    have bound := (digitChar ok).1
    rw [List.foldl_cons,show k+(c::cs).length = k+1+cs.length by simp;omega]
    apply ih rest
    rw [Nat.pow_succ]
    omega

theorem length_iff (n k : Nat) : (toString n).length ≤ k ↔ 0 < k ∧ n < 10^k := by
  constructor
  · intro fit
    have room : n < 10^(n+1) := Nat.lt_of_lt_of_le
      (Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide) (n+1))
    obtain ⟨nonempty,_,digits,value⟩ := spelling (by omega) room
    have size : (toString n).data.length ≤ k := fit
    have upper : decimalValue (toString n).data < 10^(toString n).data.length := by
      simpa [decimalValue] using read_bound _ digits (by decide : 0 < 10^0)
    rw [value] at upper
    exact ⟨Nat.lt_of_lt_of_le (List.length_pos_iff.mpr nonempty) size,
      Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) size)⟩
  · rintro ⟨pos,bound⟩
    exact (spelling pos bound).2.1

theorem length_mono {m n : Nat} (le : m ≤ n) :
    (toString m).length ≤ (toString n).length := by
  obtain ⟨pos,bound⟩ := (length_iff n _).mp (Nat.le_refl _)
  exact (length_iff ..).mpr ⟨pos,Nat.lt_of_le_of_lt le bound⟩

theorem signed_length (z : Int) :
    (signed z).length = (toString z.natAbs).length + (if z < 0 then 1 else 0) := by
  unfold signed
  split <;> simp [Nat.add_comm,show "-".length = 1 by rfl]

theorem signed_bytes (z : Int) : (signed z).utf8ByteSize = (signed z).length := by
  have same := ((cursor (toString z.natAbs)).2 (decimal z.natAbs).1).1
  unfold signed
  split
  · rw [String.length_append,← same]
    change String.utf8ByteSize.go ('-' :: (toString z.natAbs).data) =
      1 + String.utf8ByteSize.go (toString z.natAbs).data
    rw [String.utf8ByteSize.go,Nat.add_comm]
    rfl
  · exact same

theorem signed_iff (z : Int) (k : Nat) :
    (signed z).length ≤ k ↔
    (if z < 0 then 1 else 0) < k ∧ z.natAbs < 10^(k - if z < 0 then 1 else 0) := by
  have pos := ((length_iff z.natAbs _).mp (Nat.le_refl _)).1
  rw [signed_length]
  split <;> first | exact length_iff .. | skip
  have bound := length_iff z.natAbs (k-1)
  omega

-- On either side of zero, a constant endpoint width covers the
-- entire interval. The sign test is needed for reflected operands.
theorem between {a x b : Int} (lo : a ≤ x) (hi : x ≤ b)
    (sign : a < 0 ↔ b < 0)
    (width : (toString a.natAbs).length = (toString b.natAbs).length) :
    (a < 0 ↔ x < 0) ∧ (toString a.natAbs).length = (toString x.natAbs).length := by
  refine ⟨by omega,?_⟩
  by_cases neg : a < 0
  · have := length_mono (by omega : b.natAbs ≤ x.natAbs)
    have := length_mono (by omega : x.natAbs ≤ a.natAbs)
    omega
  · have := length_mono (by omega : a.natAbs ≤ x.natAbs)
    have := length_mono (by omega : x.natAbs ≤ b.natAbs)
    omega

theorem read_nat (n : Nat) : (toString n).toNat? = some n := by
  obtain ⟨digits,value⟩ := decimal n
  obtain ⟨bytes,fold⟩ := (cursor (toString n)).2 digits
  have nonzero : (toString n).endPos ≠ 0 := by
    intro h
    have empty : (toString n).utf8ByteSize = 0 := congrArg String.Pos.byteIdx h
    have pos := ((length_iff n _).mp (Nat.le_refl _)).1
    omega
  have valid : (toString n).isNat = true := by
    simp [String.isNat,String.isEmpty,nonzero,String.all,String.any,(cursor _).1.mpr digits]
  simp only [String.toNat?,if_pos valid,fold]
  exact congrArg some value

private theorem positive (n : Nat) : (toString n).get 0 ≠ '-' := by
  have pos := ((length_iff n _).mp (Nat.le_refl _)).1
  obtain ⟨digits,_⟩ := decimal n
  generalize text : toString n = s at *
  cases s with
  | mk cs =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have head := digits c (List.mem_cons_self ..)
      change c ≠ '-'
      rintro rfl
      contradiction

-- String.toInt? advances the whole string's cursor past the minus
-- sign. The remaining substring starts at byte one, not byte zero.
private theorem after_minus (n : Nat) :
    (("-" ++ toString n).toSubstring.drop 1).toNat? = some n := by
  let s := "-" ++ toString n
  let start : String.Pos := ⟨1⟩
  have read (j : String.Pos) (after : start ≤ j) :
      s.get j = String.utf8GetAux (toString n).data start j := by
    have nz : (0 : String.Pos) ≠ j := by
      rw [String.Pos.le_iff] at after
      intro bad
      subst j
      contradiction
    change String.utf8GetAux ('-'::(toString n).data) 0 j = _
    rw [String.utf8GetAux,if_neg nz]
    rfl
  have endPos : start.byteIdx + String.utf8ByteSize.go (toString n).data = s.endPos.byteIdx := by
    change _ = String.utf8ByteSize.go ('-'::(toString n).data)
    rw [String.utf8ByteSize.go,Nat.add_comm]
    rfl
  obtain ⟨valid,walk⟩ := cursorAt s _ start read endPos
  obtain ⟨digits,value⟩ := decimal n
  obtain ⟨len,fold⟩ := walk digits
  have pos : 0 < (toString n).data.length := ((length_iff n _).mp (Nat.le_refl _)).1
  have dropped : s.toSubstring.drop 1 = ⟨s,start,s.endPos⟩ := rfl
  have nonempty : (⟨s,start,s.endPos⟩ : Substring).isEmpty = false := by
    simp only [Substring.isEmpty,beq_eq_false_iff_ne]
    change s.endPos.byteIdx - start.byteIdx ≠ 0
    omega
  rw [dropped,Substring.toNat?]
  have ok : (⟨s,start,s.endPos⟩ : Substring).isNat = true := by
    simp [Substring.isNat,nonempty,Substring.all,Substring.any,valid.mpr digits]
  rw [if_pos ok,Substring.foldl,fold]
  exact congrArg some value

theorem read_signed (z : Int) : (signed z).toInt? = some z := by
  rw [signed]
  split
  · have minus : ("-" ++ toString z.natAbs).get 0 = '-' := rfl
    simp [String.toInt?,minus,after_minus]
    omega
  · simp [String.toInt?,positive,read_nat]
    omega

#print axioms read_nat
#print axioms read_signed

#print axioms length_iff
#print axioms length_mono
#print axioms signed_length
#print axioms signed_bytes
#print axioms signed_iff
#print axioms between

#print axioms digitChar
#print axioms cursor
#print axioms spelling
#print axioms decimal
#print axioms punctuation
#print axioms separated
#print axioms spaced_unique
end No.DecimalText
