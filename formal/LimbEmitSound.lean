import LimbEmit

/- Each successful column uniquely determines its scratch cells.
   The three carry gates make the next column read the quotient of the
   current total by the base, since the output digit is smaller than the
   base. No bound on the submitted scratch cells is assumed. -/
namespace No.LimbEmit
open LimbDigits (addr digit base base_pos pack)
open LimbColumns (terms carry limit)
open Compare (Stores stores_append)
set_option autoImplicit false

variable {m i k x y z : Nat} {mul : Bool} {a b c : Nat → Nat} {v : Values}

private def Digits (m : Nat) (v : Values) (x : Nat) (a : Nat → Nat) :=
  ∀ j, j < m → v (addr m x j) = a j

private theorem high_iff (zero : v 0 = 0) (left : Digits m v x a) (right : Digits m v y b) :
    Accept (high m x y) v ↔ ∀ i < m, ∀ j < m, m ≤ i+j → a i * b j = 0 := by
  simp only [Accept,high,List.forall_mem_flatMap,List.forall_mem_map,List.mem_range,
    Gate.holds,zero]
  constructor
  · intro ok p hp q hq sum
    rw [← left p hp,← right q hq]
    exact ok p hp q (List.mem_range'.mpr ⟨q-(m-p),by omega,by simp; omega⟩)
  · intro ok p hp q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hq
    simp only [Nat.one_mul]
    rw [left p hp,right _ (by omega)]
    exact ok p hp _ (by omega) (by omega)

private theorem products_iff (left : Digits m v x a) (right : Digits m v y b) (hk : k < m) :
    Accept (if mul then products m x y k i else []) v ↔
      Stores v i (if mul then terms mul a b k else []) := by
  cases mul with
  | false => simp [Accept,Stores]
  | true =>
    simp only [↓reduceIte,Accept,products,List.forall_mem_map,List.mem_range,
      Gate.holds,Compare.stores_values,terms,List.length_map,List.length_range,
      List.getElem_map,List.getElem_range]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [left j (by omega),right _ (by omega),eq_comm]

private theorem inputs_map (left : Digits m v x a) (right : Digits m v y b) (hk : k < m)
    (prev : k ≠ 0 → v (i-3) = carry mul a b k)
    (store : Stores v i (if mul then terms mul a b k else [])) :
    (inputs m x y mul k i).map v = values mul a b k := by
  rw [inputs,values,List.map_append]
  congr 1
  · cases mul with
    | false => simp [terms,left k hk,right k hk]
    | true =>
      simp only [↓reduceIte] at store ⊢
      apply List.ext_getElem
      · simp [terms]
      · intro j _ hj
        rw [List.getElem_map,List.getElem_range',Nat.one_mul]
        exact (Compare.stores_values ..).mp store j hj
  · split <;> simp_all

private theorem sum_iff {xs : List Nat} (pos : 0 < xs.length) :
    Accept (sumGates i xs) v ↔
      Stores v i (sumWords (xs.map v)) ∧ v (root i xs) = (xs.map v).sum := by
  by_cases h : xs.length ≤ 1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
    simp [sumGates,Accept,sumWords,Stores,root]
  · rw [sumGates,if_neg h,BalancedSum.equation_iff,sumWords,if_neg (by simpa using h),
      stores_append,BalancedSum.sums_length,List.length_map]
    simp only [root,if_neg h,Stores,and_true]
    rw [and_comm,eq_comm (a:=(xs.map v).sum)]
    simp

private def Equation (m : Nat) (mul : Bool) (a b c : Nat → Nat) (k : Nat) :=
  (terms mul a b k).sum + carry mul a b k =
    c k + base * (if k+1 = m then 0 else carry mul a b (k+1))

private theorem values_sum :
    (values mul a b k).sum = (terms mul a b k).sum + carry mul a b k := by
  by_cases h : k = 0
  · simp [values,h,carry]
  · simp [values,h,List.sum_append_nat]

private theorem finish_iff {t : Nat}
    (radix : v 2 = base) (cap : v (if mul then 5 else 1) = limit m mul)
    (out : v (addr m z k) = c k) (small : c k < base)
    (bound : carry mul a b (k+1) ≤ limit m mul)
    (total : v t = (terms mul a b k).sum + carry mul a b k) :
    Accept (finish m z mul k t i) v ↔
      Equation m mul a b c k ∧ Stores v i (tailWords m mul a b k) := by
  by_cases last : k+1 = m
  · simp [finish,last,Accept,Gate.holds,tailWords,Stores,Equation,out,total]
  simp only [finish,if_neg last,Accept,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,Gate.holds,tailWords,Stores,out,total,
    cap,radix,Equation]
  constructor
  · rintro ⟨slack,scaled,eq⟩
    have uniq : carry mul a b (k+1) = v i := by
      rw [carry,← eq,← scaled,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt small,Nat.zero_add]
    rw [uniq]
    exact ⟨by rw [scaled,eq],rfl,by omega,scaled.symm⟩
  · rintro ⟨eq,hc,hs,hm⟩
    rw [hc,hs,hm]
    exact ⟨by omega,rfl,eq.symm⟩

private theorem length_match (m x y i : Nat) (mul : Bool) (a b : Nat → Nat) (k : Nat) :
    (inputs m x y mul k i).length = (values mul a b k).length := by
  rw [inputs_length,values_length]

private theorem products_length (mul : Bool) (a b : Nat → Nat) (k : Nat) :
    (if mul then terms mul a b k else []).length = productCount mul k := by
  cases mul <;> simp [productCount,terms]

private theorem sum_result {xs : List Nat} (pos : 0 < xs.length)
    (store : Stores v i (sumWords (xs.map v))) : v (root i xs) = (xs.map v).sum := by
  by_cases h : xs.length ≤ 1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
    simp [root]
  rw [sumWords,if_neg (by simpa using h),stores_append,BalancedSum.sums_length,
    List.length_map] at store
  rw [root,if_neg h]
  exact store.2.1

private theorem column_iff (radix : v 2 = base)
    (cap : v (if mul then 5 else 1) = limit m mul)
    (left : Digits m v x a) (right : Digits m v y b) (out : Digits m v z c)
    (small : c k < base) (bound : carry mul a b (k+1) ≤ limit m mul)
    (hk : k < m) (prev : k ≠ 0 → v (i-3) = carry mul a b k) :
    Accept (column m x y z mul k i) v ↔ Equation m mul a b c k ∧
      Stores v i (words m mul a b k) := by
  let xs := inputs m x y mul k i
  let j := i + productCount mul k
  have pos : 0 < xs.length := by simp only [xs,inputs_length]; split <;> omega
  have sum : ∀ (_ : Stores v i (if mul then terms mul a b k else [])),
      Accept (sumGates j xs) v ↔ Stores v j (sumWords (values mul a b k)) ∧
        v (root j xs) = (terms mul a b k).sum + carry mul a b k := by
    intro p
    rw [sum_iff pos,show xs.map v = _ from inputs_map left right hk prev p,values_sum]
  simp only [column,Accept,List.forall_mem_append]
  change (Accept (if mul then products m x y k i else []) v ∧ Accept (sumGates j xs) v) ∧
    Accept (finish m z mul k (root j xs) (j+(xs.length-1))) v ↔ _
  rw [products_iff left right hk,words,stores_append,stores_append,
    List.length_append,products_length,sumWords_length,← Nat.add_assoc,
    ← length_match m x y i]
  constructor
  · rintro ⟨⟨p,s⟩,f⟩
    obtain ⟨q,t⟩ := (sum p).mp s
    obtain ⟨ok,last⟩ := (finish_iff radix cap (out k hk) small bound t).mp f
    exact ⟨ok,⟨p,q⟩,last⟩
  · rintro ⟨ok,⟨p,q⟩,last⟩
    have valuesAt : xs.map v = _ := inputs_map left right hk prev p
    have t := sum_result pos (i:=j) (v:=v) (by rw [valuesAt]; exact q)
    rw [valuesAt,values_sum] at t
    exact ⟨⟨p,(sum p).mpr ⟨q,t⟩⟩,(finish_iff radix cap (out k hk) small bound t).mpr ⟨ok,last⟩⟩

private theorem stored_carry (more : k+1 < m) (stored : Stores v i (words m mul a b k)) :
    v (i+columnCost m mul k-3) = carry mul a b (k+1) := by
  rw [words,stores_append,List.length_append,products_length,sumWords_length,values_length,
    tailWords,if_neg (show k+1 ≠ m by omega)] at stored
  rw [columnCost,if_neg (show k+1 ≠ m by omega),← Nat.add_assoc i _ 3,Nat.add_sub_cancel]
  exact stored.2.1

private theorem rows_iff {r : Nat} (size : k+r = m) (radix : v 2 = base)
    (cap : v (if mul then 5 else 1) = limit m mul)
    (left : Digits m v x a) (right : Digits m v y b) (out : Digits m v z c)
    (small : ∀ j < m, c j < base)
    (bound : ∀ j ≤ m, carry mul a b j ≤ limit m mul)
    (prev : k < m → k ≠ 0 → v (i-3) = carry mul a b k) :
    Accept (rows m x y z mul r k i) v ↔
      (∀ j, k ≤ j → j < m → Equation m mul a b c j) ∧
        Stores v i (payload m mul a b r k) := by
  induction r generalizing k i with
  | zero =>
    simp only [Nat.add_zero] at size
    subst k
    simp [rows,payload,Accept,Stores]
    intro j lo hi; omega
  | succ r ih =>
    have hk : k < m := by omega
    rw [rows,payload,stores_append,words_length]
    rw [show Accept (column m x y z mul k i ++ rows m x y z mul r (k+1) (i+columnCost m mul k)) v ↔
        Accept (column m x y z mul k i) v ∧
        Accept (rows m x y z mul r (k+1) (i+columnCost m mul k)) v from List.forall_mem_append]
    rw [column_iff radix cap left right out (small k hk) (bound _ hk) hk (prev hk)]
    constructor
    · rintro ⟨⟨here,store⟩,rest⟩
      obtain ⟨later,tail⟩ := (ih (by omega) (fun more _ => stored_carry more store)).mp rest
      refine ⟨?_,store,tail⟩
      intro j lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl|lt
      · exact here
      · exact later j lt hi
    · rintro ⟨eq,store,tail⟩
      refine ⟨⟨eq k (Nat.le_refl _) hk,store⟩,?_⟩
      exact (ih (by omega) (fun more _ => stored_carry more store)).mpr
        ⟨fun j lo => eq j (by omega),tail⟩

private theorem arithmetic {w : Values}
    (pos : 0 < m) (zero : v 0 = 0) (radix : v 2 = base)
    (cap : v (if mul then 5 else 1) = limit m mul)
    (left : Digits m v x (digit (w x))) (right : Digits m v y (digit (w y)))
    (out : Digits m v z (digit (w z)))
    (sx : w x < base^m) (sy : w y < base^m) (sz : w z < base^m) :
    Accept ((if mul then high m x y else []) ++ rows m x y z mul m 0 i) v ↔
      (if mul then w x * w y else w x + w y) = w z ∧
      Stores v i (payload m mul (digit (w x)) (digit (w y)) m 0) := by
  have hx (j) (_ : j < m) := LimbDigits.digit_small (w x) j
  have hy (j) (_ : j < m) := LimbDigits.digit_small (w y) j
  have hz (j) (_ : j < m) := LimbDigits.digit_small (w z) j
  have law := LimbColumns.good_iff (mul:=mul) pos hx hy hz
  rw [LimbDigits.pack_digit_base sx,LimbDigits.pack_digit_base sy,LimbDigits.pack_digit_base sz] at law
  have carryOK := LimbColumns.carry_bound pos hx hy mul
  have first : Accept (if mul then high m x y else []) v ↔
      (mul = true → ∀ j < m, ∀ l < m, m ≤ j+l → digit (w x) j * digit (w y) l = 0) := by
    cases mul
    · simp [Accept]
    · simpa using high_iff zero left right
  have split (p q : List Gate) : Accept (p ++ q) v ↔ Accept p v ∧ Accept q v :=
    List.forall_mem_append
  rw [split,first,rows_iff (Nat.zero_add m) radix cap left right out hz carryOK
    (fun _ h => False.elim (h rfl)),← law]
  constructor
  · rintro ⟨hi,eq,store⟩
    exact ⟨⟨hi,fun j hj => eq j (Nat.zero_le _) hj,
      fun j hj => carryOK j (Nat.le_of_lt hj)⟩,store⟩
  · rintro ⟨⟨hi,eq,_⟩,store⟩
    exact ⟨hi,fun j _ hj => eq j hj,store⟩

/-- Given the digit representation and public constants, a block accepts
    exactly the true source equation with its canonical scratch cells. -/
theorem exact_iff {g : Gate} {w : Values}
    (size : 1 ≤ m ∧ m ≤ 5) (ring : Compare.Ring g)
    (zero : v 0 = 0) (one : v 1 = 1) (B : v 2 = base) (top : v 5 = m*base-1)
    (digits : ∀ x ∈ g.reads, ∀ j < m, v (addr m x j) = digit (w x) j)
    (small : ∀ x ∈ g.reads, w x < base^m) :
    Accept (emit m i g) v ↔ g.holds w ∧ Stores v i (aux m w g) := by
  cases g with
  | eq x y =>
    simp only [Gate.reads,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true] at digits small
    simp only [emit,Accept,List.forall_mem_map,List.mem_range,Gate.holds,aux,Stores,and_true]
    constructor
    · intro eq
      rw [← LimbDigits.pack_digit_base small.1,← LimbDigits.pack_digit_base small.2]
      exact LimbDigits.pack_congr fun j hj =>
        (digits.1 j hj).symm.trans ((eq j hj).trans (digits.2 j hj))
    · intro eq j hj
      rw [digits.1 j hj,digits.2 j hj,eq]
  | add x y z =>
    simp [Gate.reads] at digits small
    simp only [emit,Gate.holds,aux]
    simpa only [Bool.false_eq_true,if_false,List.nil_append] using
      arithmetic (w:=w) (mul:=false) (x:=x) (y:=y) (z:=z) (i:=i)
        size.1 zero B one digits.1 digits.2.1 digits.2.2 small.1 small.2.1 small.2.2
  | mul x y z =>
    have cap : v (if true then 5 else 1) = limit m true := by
      simp only [if_true,limit]
      exact top
    simp [Gate.reads] at digits small
    simp only [emit,Gate.holds,aux]
    simpa only [if_true] using
      arithmetic (w:=w) (mul:=true) (x:=x) (y:=y) (z:=z) (i:=i)
        size.1 zero B cap digits.1 digits.2.1 digits.2.2 small.1 small.2.1 small.2.2
  | _ => contradiction

#print axioms exact_iff
end No.LimbEmit
