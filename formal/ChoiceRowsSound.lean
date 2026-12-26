import ChoiceRows

namespace No.ChoiceRelation
set_option autoImplicit false
open ChoiceTape (Within)
open OneHot (hot wireValues hot_iff hot_length)
open Compare (Stores)
open UnitFlow (Hot bit)

variable {v : Values} {i n j r : Nat} {ns js : List Nat}

theorem bits_length (h : Within ns js) : (bits ns js).length = ns.sum := by
  induction h with
  | nil => rfl
  | cons lt _ ih => simp [bits,hot_length lt,ih]

theorem bits_small (h : Within ns js) : ∀ x ∈ bits ns js, x ≤ 1 := by
  induction h with
  | nil => simp [bits]
  | cons _ _ ih =>
    rw [bits,List.forall_mem_append]
    exact ⟨by simp [hot,List.mem_replicate]; grind,ih⟩

private theorem hot_store (lt : j < n) :
    wireValues v i n = hot n j ↔ Stores v i (hot n j) := by
  rw [Compare.stores_values]
  constructor
  · intro eq k hk
    simp only [← eq]
    simp [wireValues]
  · intro eq
    apply List.ext_getElem
    · simp [hot_length lt]
    · intro k hk hj
      simpa [wireValues] using eq k hj

theorem rows_iff (one : v 0 = 1) :
    Units v i ns ∧ decode v i ns = js ↔ Within ns js ∧ Stores v i (bits ns js) := by
  induction ns generalizing i js with
  | nil =>
    constructor
    · rintro ⟨_,rfl⟩; exact ⟨.nil,trivial⟩
    · rintro ⟨picks,_⟩; cases picks; exact ⟨by simp [Units,rows],rfl⟩
  | cons n ns ih =>
    have step : Units v i (n::ns) ↔ (wireValues v i n).sum = 1 ∧ Units v (i+n) ns := by
      simp [Units,rows,wireValues,one]
    constructor
    · rintro ⟨ok,rfl⟩
      obtain ⟨unit,rest⟩ := step.mp ok
      obtain ⟨lt,same⟩ := (hot_iff (j:=(wireValues v i n).idxOf 1)).mp ⟨unit,rfl⟩
      obtain ⟨valid,back⟩ := (ih (i:=i+n)).mp ⟨rest,rfl⟩
      rw [decode,bits,Compare.stores_append,hot_length lt]
      exact ⟨.cons lt valid,(hot_store lt).mp same,back⟩
    · rintro ⟨valid,placed⟩
      cases valid with
      | cons lt picks =>
        rw [bits,Compare.stores_append,hot_length lt] at placed
        obtain ⟨unit,atHead⟩ := hot_iff.mpr ⟨lt,(hot_store lt).mpr placed.1⟩
        obtain ⟨good,atTail⟩ := ih.mpr ⟨picks,placed.2⟩
        exact ⟨step.mpr ⟨unit,good⟩,by rw [decode,atHead,atTail]⟩

theorem location (hit : ns[r]? = some n) (i : Nat) :
    ∃ start, (starts i ns)[r]? = some start ∧ start+n ≤ i+ns.sum := by
  induction ns generalizing i r with
  | nil => contradiction
  | cons x xs ih =>
    cases r with
    | zero => cases hit; exact ⟨i,rfl,by rw [List.sum_cons]; omega⟩
    | succ r =>
      obtain ⟨j,same,room⟩ := ih hit (i+x)
      exact ⟨j,same,by rw [List.sum_cons]; omega⟩

private theorem bit_at (inside : j < n) (k : Nat) (hk : k < n) :
    (hot n j)[k]? = some (bit j k) := by
  by_cases early : k < j
  · simp [hot,List.getElem?_append_left,early,bit,show k ≠ j by omega]
  rw [hot,List.getElem?_append_right (by simp;omega),List.length_replicate]
  cases eq : k-j with
  | zero => simp [bit,show k=j by omega]
  | succ t => simp [show t < n-(j+1) by omega,bit,show k ≠ j by omega]

theorem active (chosen : Within ns js) (stored : Stores v i (bits ns js))
    (hit : ns[r]? = some n) :
    ∃ start j, (starts i ns)[r]? = some start ∧ js[r]? = some j ∧ Hot v start n j := by
  induction chosen generalizing i r with
  | nil => contradiction
  | @cons j k ns js bound _ ih =>
    rw [bits,Compare.stores_append,hot_length bound] at stored
    cases r with
    | succ r => exact ih stored.2 hit
    | zero =>
      cases hit
      refine ⟨i,j,rfl,rfl,bound,?_⟩
      intro x hx
      have eq := bit_at bound x hx
      have inside : x < (hot n j).length := by rw [hot_length bound]; exact hx
      rw [List.getElem?_eq_getElem inside] at eq
      exact ((Compare.stores_values ..).mp stored.1 x inside).trans (Option.some.inj eq)

theorem row_range (i : Nat) (ns : List Nat) :
    ∀ a ∈ rows i ns, a.1 = 0 ∧ ∀ x ∈ a.2, x < i + ns.sum := by
  induction ns generalizing i with
  | nil => simp [rows]
  | cons n ns ih =>
    rw [rows,List.forall_mem_cons,List.sum_cons,← Nat.add_assoc]
    refine ⟨⟨rfl,fun x h => ?_⟩,ih (i+n)⟩
    exact Nat.lt_of_lt_of_le (List.mem_range'_1.mp h).2 (Nat.le_add_right ..)

#print axioms rows_iff
#print axioms active
#print axioms row_range
end No.ChoiceRelation
