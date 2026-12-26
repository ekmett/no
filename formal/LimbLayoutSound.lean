import LimbLayout
import PermutationTape

/- The two cursors advance together at a private word. A literal
   advances only the digit cursor and contributes no input words. -/
namespace No.LimbLayout
open Record (Slots Binds values)
open Compare (Stores stores_append stores_values)
open LimbDigits
open PermutationTape (bind_append public_bind variableCells)
set_option autoImplicit false

variable {w i b : Nat} {slots : Slots} {ins xs : List Nat} {v : Values}

private theorem digits_length (w x : Nat) : (digits w x).length = count w := by
  simp [digits]

private theorem comp_length (w x : Nat) : (complements w x).length = count w := by
  simp [complements]

private theorem digit_count (w : Nat) (xs : List Nat) :
    (xs.flatMap (digits w)).length = xs.length * count w := by
  simp [List.length_flatMap,digits_length,List.map_const',List.sum_replicate_nat]

private theorem complement_count (w : Nat) (xs : List Nat) :
    (xs.flatMap (complements w)).length = xs.length * count w := by
  simp [List.length_flatMap,comp_length,List.map_const',List.sum_replicate_nat]

private theorem digit_binding (w : Nat) (bind : Binds slots ins xs) :
    Binds (digitSlots w slots) (ins.flatMap (digits w)) (xs.flatMap (digits w)) := by
  induction bind with
  | nil => exact .nil
  | @constant _ _ _ k _ ih =>
    exact bind_append (public_bind (digits w k)) ih
  | @variableSlot _ _ _ x _ ih =>
    have start := variableCells (digits w x)
    rw [digits_length] at start
    exact bind_append start ih

theorem front_binding (w : Nat) (bind : Binds slots ins xs) :
    Binds (front w slots) (inputs w ins) (cells w xs ins) := by
  have tail := variableCells (ins.flatMap (complements w))
  rw [complement_count,Compare.count bind] at tail
  exact bind_append (bind_append (public_bind (constants w)) (digit_binding w bind)) tail

private theorem fit_cells (size : 0 < w ∧ w ≤ 512) (xs ins : List Nat) :
    ∀ x ∈ cells w xs ins, x < 2^240 := by
  have bound : base < 2^240 := by decide
  rw [cells,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have carry := Nat.mul_le_mul_right base (count_le size.2)
    have room : 5*base < 2^240 := by decide
    have hi : 2^(top w) ≤ base := Nat.pow_le_pow_right (by decide : 0 < 2) (top_le w)
    simp [constants]
    omega
  · rw [List.forall_mem_flatMap]
    intro x _ a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.lt_trans (digit_small ..) bound
  · rw [List.forall_mem_flatMap]
    intro x _ a ha
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp ha
    have := limit_small size.1 (List.mem_range.mp mem)
    omega

private theorem mapped (v : Values) (i m : Nat) (f : Nat → Nat) :
    Stores v i ((List.range m).map f) ↔ ∀ j < m, v (i+j) = f j := by
  simp [stores_values]

private theorem constants_at (pins : Stores v 0 (constants w)) (j : Nat) :
    v (if j+1 = count w then 4 else 3) = limit w j - 1 := by
  simp [constants,Stores] at pins
  unfold limit
  split <;> simp [pins]

theorem digits_at (stores : Stores v b (xs.flatMap (digits w))) (i : Nat) (hi : i < xs.length)
    (j : Nat) (hj : j < count w) :
    v (b + i * count w + j) = digit (values xs i) j := by
  induction xs generalizing b i with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,stores_append,digits_length] at stores
    cases i with
    | zero => simpa [values] using (mapped ..).mp stores.1 j hj
    | succ i =>
      simpa [values,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih stores.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem matches_digits (pins : Stores v 0 (constants w))
    (body : Stores v 6 (xs.flatMap (digits w))) : Matches w xs v := by
  simp [constants,Stores] at pins
  exact ⟨pins.1,pins.2.1,pins.2.2.1,pins.2.2.2.2.2,digits_at body⟩

private theorem gates (pos : 0 < w) (bind : Binds slots ins xs)
    (fit : ∀ x ∈ xs, x < 2^w) (pins : Stores v 0 (constants w))
    (words : Stores v i (xs.flatMap (digits w)))
    (extra : Stores v b (ins.flatMap (complements w))) :
    Accept (bounds w slots i b) v := by
  induction bind generalizing i b with
  | nil => simp [bounds,Accept]
  | constant _ ih =>
    rw [List.flatMap_cons,stores_append,digits_length] at words
    exact ih (List.forall_mem_cons.mp fit).2 words.2 extra
  | @variableSlot _ _ _ x _ ih =>
    rw [List.flatMap_cons,stores_append,digits_length] at words
    rw [List.flatMap_cons,stores_append,comp_length] at extra
    rw [bounds,independent]
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp fit
    refine ⟨?_,ih rest words.2 extra.2⟩
    intro g mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have lo := List.mem_range.mp hj
    rw [Gate.holds,constants_at pins,(mapped ..).mp words.1 j lo,(mapped ..).mp extra.1 j lo]
    have := digit_lt pos first lo
    omega

theorem open_forward (size : 0 < w ∧ w ≤ 512) (bind : Binds slots ins xs)
    (fit : ∀ x ∈ xs, x < 2^w) :
    Binds (front w slots) (inputs w ins) (cells w xs ins) ∧
    (∀ x ∈ cells w xs ins, x < 2^240) ∧
    ∀ v : Values, Stores v 0 (cells w xs ins) → Accept (boundGates w slots) v ∧ Matches w xs v := by
  refine ⟨front_binding w bind,fit_cells size xs ins,?_⟩
  intro v store
  rw [cells,stores_append,stores_append,List.length_append,digit_count,bind.width,
    Nat.zero_add,Nat.zero_add] at store
  exact ⟨gates size.1 bind fit store.1.1 store.1.2 store.2,matches_digits store.1.1 store.1.2⟩

private def Fixed (v : Values) (i : Nat) (ss : Slots) :=
  ∀ (j n : Nat), ss[j]? = some (some n) → v (i+j) = n

private theorem fixed_append {left right : Slots} (h : Fixed v i (left ++ right)) :
    Fixed v i left ∧ Fixed v (i+left.length) right := by
  constructor
  · intro j n hit
    exact h j n ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose).trans hit)
  intro j n hit
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  exact hit

private theorem fixed_store (fixed : Fixed v i (xs.map some)) : Stores v i xs := by
  rw [stores_values]
  intro j hj
  exact fixed j _ (by simp [hj])

-- A private digit and its complement add to the public maximum.
-- This enforces the precise top width and fixes the complement.
private theorem recover (slotBound : ∀ k, some k ∈ slots → k < 2^w)
    (pins : Stores v 0 (constants w)) (fixed : Fixed v i (digitSlots w slots))
    (ok : Accept (bounds w slots i b) v) :
    ∃ a ys, Binds slots a ys ∧ (∀ x ∈ ys, x < 2^w) ∧
      Stores v i (ys.flatMap (digits w)) ∧ Stores v b (a.flatMap (complements w)) := by
  induction slots generalizing i b with
  | nil => exact ⟨[],[],.nil,by simp,trivial,trivial⟩
  | cons s slots ih =>
    have tail : ∀ k, some k ∈ slots → k < 2^w :=
      fun k mem => slotBound _ (List.mem_cons_of_mem _ mem)
    cases s with
    | some x =>
      change Fixed v i ((digits w x).map some ++ digitSlots w slots) at fixed
      obtain ⟨head,rest⟩ := fixed_append fixed
      rw [List.length_map,digits_length] at rest
      obtain ⟨a,ys,bind,fit,words,extra⟩ := ih tail rest ok
      refine ⟨a,x::ys,.constant bind,List.forall_mem_cons.mpr
        ⟨slotBound _ List.mem_cons_self,fit⟩,?_,extra⟩
      rw [List.flatMap_cons,stores_append,digits_length]
      exact ⟨fixed_store head,words⟩
    | none =>
      change Fixed v i (List.replicate (count w) none ++ digitSlots w slots) at fixed
      have rest := (fixed_append fixed).2
      rw [List.length_replicate] at rest
      rw [bounds,independent] at ok
      obtain ⟨a,ys,bind,fit,words,extra⟩ := ih tail rest ok.2
      let d := fun j => v (i+j)
      have sum (j : Nat) (hj : j < count w) : d j + v (b+j) = limit w j - 1 := by
        have law := ok.1 _ (List.mem_map_of_mem (List.mem_range.mpr hj))
        rw [Gate.holds,constants_at pins] at law
        exact law
      have bound : ∀ j < count w, d j < limit w j := by
        intro j hj
        have total := sum j hj
        have pos := limit_pos w j
        omega
      let x := pack (count w) d
      refine ⟨x::a,x::ys,.variableSlot bind,List.forall_mem_cons.mpr ⟨pack_lt bound,fit⟩,?_,?_⟩
      · rw [List.flatMap_cons,stores_append,digits_length]
        exact ⟨(mapped ..).mpr (fun _ hj => (digit_pack bound hj).symm),words⟩
      · rw [List.flatMap_cons,stores_append,comp_length]
        refine ⟨(mapped ..).mpr ?_,extra⟩
        intro j hj
        rw [show digit x j = d j from digit_pack bound hj]
        have := sum j hj
        omega

theorem open_backward (size : 0 < w ∧ w ≤ 512)
    (slotBound : ∀ k, some k ∈ slots → k < 2^w)
    (bind : Binds (front w slots) ins xs)
    (v : Values) (stores : Stores v 0 xs) (ok : Accept (boundGates w slots) v) :
    ∃ orig ys, Binds slots orig ys ∧ (∀ x ∈ ys, x < 2^w) ∧ Matches w ys v ∧
      ins = inputs w orig := by
  have fixed : Fixed v 0 (front w slots) := by
    intro j k hit
    have len : j < xs.length := by
      rw [bind.width]
      exact (List.getElem?_eq_some_iff.mp hit).choose
    rw [(stores_values ..).mp stores j len]
    simpa [values,len] using bind.literal hit
  obtain ⟨head,rest⟩ := fixed_append (fixed_append fixed).1
  rw [List.length_map,Nat.zero_add] at rest
  have pins := fixed_store head
  obtain ⟨orig,ys,source,fit,body,extra⟩ := recover slotBound pins rest ok
  have placed : Stores v 0 (cells w ys orig) := by
    rw [cells,stores_append,stores_append,List.length_append,digit_count,source.width,
      Nat.zero_add,Nat.zero_add]
    exact ⟨⟨pins,body⟩,extra⟩
  have binding := (open_forward size source fit).1
  have same := Compare.unique stores placed (bind.width.trans binding.width.symm)
  exact ⟨orig,ys,source,fit,matches_digits pins body,
    Boundary.inputs_eq bind binding (fun _ _ => by rw [same])⟩

-- Only the private slots need complements. At 118 bits the top digit
-- has one bit even though every target word has 240 bits.
#guard Id.run do
  let slots : Slots := [some 0,none,some base,none]
  let p : Record.Plan := ⟨240,front 118 slots,boundGates 118 slots⟩
  let record := inputs 118 [2^118-1,0]
  return record == [base-1,1,0,0,0,0,base-1,1] && Record.check p record &&
    !Record.check p (record.set 1 2) && !Record.check p (record.set 6 0)

#print axioms front_binding
#print axioms digits_at
#print axioms open_forward
#print axioms open_backward
end No.LimbLayout
