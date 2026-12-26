import Record

/- Width transfer on the original integer gates. A valid prefix
   justifies narrowing, independently of any choice of residual gates. -/
namespace No.FirstFailure
open Record

def bitlen (x : Nat) := if x = 0 then 0 else x.log2 + 1

def add (a b : Nat) := if min a b = 0 then max a b else max a b + 1

def mul (a b : Nat) :=
  if min a b = 0 then 0 else if min a b = 1 then max a b else a + b

theorem literal (n : Nat) : n < 2^bitlen n := by
  unfold bitlen
  split
  · omega
  · exact Nat.lt_log2_self

theorem widen {x a b : Nat} (h : x < 2^a) (le : a ≤ b) : x < 2^b :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le)

theorem sum {x y a b : Nat} (hx : x < 2^a) (hy : y < 2^b) : x+y < 2^add a b := by
  have left := widen hx (Nat.le_max_left a b)
  have right := widen hy (Nat.le_max_right a b)
  unfold add
  split
  · rcases show a = 0 ∨ b = 0 by omega with h|h
    · subst a; simp at hx; omega
    · subst b; simp at hy; omega
  · rw [Nat.pow_succ]; omega

theorem product {x y a b : Nat} (hx : x < 2^a) (hy : y < 2^b) : x*y < 2^mul a b := by
  unfold mul
  split
  · rcases show a = 0 ∨ b = 0 by omega with h|h
    · subst a; simp at hx; simp [hx]
    · subst b; simp at hy; simp [hy]
  split
  · rcases show a = 1 ∨ b = 1 by omega with h|h
    · subst a
      have le := Nat.mul_le_mul_right y (show x ≤ 1 by omega)
      rw [Nat.one_mul] at le
      exact Nat.lt_of_le_of_lt le (widen hy (Nat.le_max_right ..))
    · subst b
      have le := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
      rw [Nat.mul_one] at le
      exact Nat.lt_of_le_of_lt le (widen hx (Nat.le_max_left ..))
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

abbrev Widths := Array Nat
abbrev Cells := Array (Option Nat)

def initial (w : Nat) (slots : Cells) : Widths :=
  slots.map fun x => match x with
    | none => w
    | some k => min w (bitlen k)

def get (b : Widths) (i : Nat) := b[i]?.getD 0

def narrow (slots : Cells) (b : Widths) (i k : Nat) :=
  if slots[i]? = some none then b.setIfInBounds i (min (get b i) k) else b

def next (slots : Cells) (b : Widths) : Gate → Widths
  | .add x y z => narrow slots b z (add (get b x) (get b y))
  | .mul x y z => narrow slots b z (mul (get b x) (get b y))
  | .lt x y => match slots[y]? with
    | some (some (k+1)) => narrow slots b x (bitlen k)
    | _ => b
  | .le x y => match slots[y]? with
    | some (some k) => narrow slots b x (bitlen k)
    | _ => b
  | _ => b

variable {p : Plan} {inputs xs : List Nat} {v : Values}
    {slots : Cells} {g : Gate} {b : Widths}

def Bounded (v : Values) (b : Widths) := ∀ i, v i < 2^get b i

theorem initial_ok (ready : prepare p inputs = some xs) :
    Bounded (values xs) (initial p.width p.slots.toArray) := by
  obtain ⟨binding,range⟩ := prepare_iff.mp ready
  intro i
  have lt : values xs i < 2^p.width := by
    simp only [values,List.getElem?_toArray]
    cases h : xs[i]? with
    | some x => exact range.1 x (List.mem_of_getElem? h)
    | none => exact Nat.two_pow_pos _
  simp only [get,initial,Array.getElem?_map,List.getElem?_toArray]
  cases slot : p.slots[i]? with
  | none =>
    have empty : xs[i]? = none := List.getElem?_eq_none (by
      rw [binding.width]; exact List.getElem?_eq_none_iff.mp slot)
    simp [values,empty]
  | some entry =>
    cases entry with
    | none => exact lt
    | some x =>
      change values xs i < 2^min p.width (bitlen x)
      rcases Nat.le_total p.width (bitlen x) with h|h
      · rw [Nat.min_eq_left h]; exact lt
      · rw [Nat.min_eq_right h,binding.literal slot]; exact literal _

private theorem narrow_ok {i k : Nat} (h : Bounded v b) (small : v i < 2^k) :
    Bounded v (narrow slots b i k) := by
  unfold narrow
  split
  · intro j
    unfold get
    rw [Array.getElem?_setIfInBounds]
    split
    · subst j
      split
      · change v i < 2^min (get b i) k
        rcases Nat.le_total (get b i) k with le|le
        · rw [Nat.min_eq_left le]; exact h _
        · rw [Nat.min_eq_right le]; exact small
      · rename_i out
        simpa [get,Array.getElem?_eq_none (Nat.le_of_not_lt out)] using h i
    · exact h j
  · exact h

theorem next_ok (binding : Binds p.slots inputs xs)
    (h : Bounded (values xs) b) (ok : g.holds (values xs)) :
    Bounded (values xs) (next p.slots.toArray b g) := by
  cases g <;> simp only [next,Gate.holds,List.getElem?_toArray] at *
  case add x y z => exact narrow_ok h (ok ▸ sum (h x) (h y))
  case mul x y z => exact narrow_ok h (ok ▸ product (h x) (h y))
  case lt x y =>
    split
    · rename_i k eq
      rw [binding.literal eq] at ok
      exact narrow_ok h (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ok) (literal k))
    · exact h
  case le x y =>
    split
    · rename_i k eq
      rw [binding.literal eq] at ok
      exact narrow_ok h (Nat.lt_of_le_of_lt ok (literal k))
    · exact h
  all_goals exact h

private theorem narrow_le (slots : Cells) (b : Widths) (x k i : Nat) :
    get (narrow slots b x k) i ≤ get b i := by
  simp only [narrow,get]
  split
  · rw [Array.getElem?_setIfInBounds]
    split
    · subst i; split <;> simp [Nat.min_le_left]
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem next_le (slots : Cells) (b : Widths) (g : Gate) (i : Nat) :
    get (next slots b g) i ≤ get b i := by
  cases g <;> simp only [next] <;> try split
  all_goals first | exact narrow_le .. | exact Nat.le_refl _

#print axioms initial_ok
#print axioms next_ok
#print axioms next_le
end No.FirstFailure
