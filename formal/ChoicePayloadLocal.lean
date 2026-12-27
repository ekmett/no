import ChoicePayload

namespace No.ChoiceRelation.Payload
set_option autoImplicit false
open Compare (Stores)
open Record (Binds)
open PermutationTape (bind_append public_bind variableCells)
variable {s : Spec} {q : Job} {a : Assignment} {v : Values} {input next n : Nat}

def Selected (v : Values) (a : Assignment) (q : Job) :=
  v q.on = (q.selected a.choices.toArray).toNat

def Fits (n : Nat) (q : Job) := q.test.left.fits n ∧ q.test.right.fits n
def Small (xs : List Nat) := ∀ k ∈ xs, k < 2^256

def Job.words (a : Assignment) (q : Job) := q.scratch a.choices.toArray a.values.toArray
def Job.cells (a : Assignment) (q : Job) := q.fixed ++ q.words a

private theorem arg_read (x : Arg) (xs : List Nat) :
    x.read xs.toArray = x.eval xs := by cases x <;> simp [Arg.read,Arg.eval]

private theorem arg_size {x : Arg} (fits : x.fits a.values.length)
    (small : Small a.values) : x.eval a.values < 2^256 ∧ Small x.fixed := by
  cases x with
  | lit n => simpa [Arg.fits,Arg.eval,Arg.fixed,Small] using fits
  | cell i =>
    have lt : i < a.values.length := of_decide_eq_true fits
    simpa [Arg.eval,Arg.fixed,Small,lt] using small _ (List.getElem_mem lt)

private theorem arg_wire {x : Arg} (fits : x.fits a.values.length)
    (payload : Stores v input a.values) (held : Stores v next x.fixed) :
    v (x.wire input next) = x.eval a.values := by
  cases x with
  | lit _ => exact held.1
  | cell i =>
    have lt : i < a.values.length := of_decide_eq_true fits
    simpa [Arg.wire,Arg.eval,lt] using (Compare.stores_values ..).mp payload i lt

theorem holds_iff (xs : List Nat) (t : Test) : t.holds xs.toArray ↔ t.Holds xs := by
  cases t <;> simp [Test.holds,Test.Holds,arg_read]

namespace Job

theorem bound (fits : Fits a.values.length q) (small : Small a.values) :
    Binds q.slots (words a q) (cells a q) ∧ Small (cells a q) := by
  obtain ⟨x,cx⟩ := arg_size fits.1 small
  obtain ⟨y,cy⟩ := arg_size fits.2 small
  have size : (words a q).length = q.width := by
    unfold words scratch width
    cases q.test <;> split <;> rfl
  constructor
  · have h := variableCells (words a q)
    rw [size] at h
    exact bind_append (public_bind q.fixed) h
  · unfold Small cells fixed
    rw [List.forall_mem_append,List.forall_mem_append]
    refine ⟨⟨cx,cy⟩,?_⟩
    cases tag : q.selected a.choices.toArray <;>
      cases h : q.test <;> by_cases on : q.on = 0 <;>
      simp [words,scratch,h,on,tag,arg_read,Test.left,Test.right] at x y ⊢ <;> omega

-- The inactive inequality reads 0 < 1 (or 0 ≠ 1). A live
-- inequality reads both original operands. Every product and slack
-- is forced even on the inactive arm.
theorem exact_step (one : v 0 = 1) (fits : Fits a.values.length q)
    (payload : Stores v input a.values) (active : Selected v a q)
    (held : Stores v next q.fixed) :
    Accept (q.step input next) v ↔
      q.Enabled a ∧ Stores v (next+q.fixed.length) (words a q) := by
  have ⟨l,r⟩ := (Compare.stores_append ..).mp held
  have px := arg_wire fits.1 payload l
  have py := arg_wire fits.2 payload r
  have choose : q.Enabled a ↔ (q.selected a.choices.toArray → q.test.Holds a.values) := by
    simp [Enabled,selected]
  rw [choose]
  unfold Selected at active
  by_cases on : q.on = 0
  · have yes : q.selected a.choices.toArray = true := by
      rw [on,one] at active
      cases h : q.selected a.choices.toArray <;> simp [h] at active ⊢
    cases h : q.test <;>
      simp only [h,Test.left,Test.right] at px py <;>
      simp [step,words,scratch,on,yes,h,Test.left,Test.right,Accept,Gate.holds,Test.Holds,px,py,Stores]
  cases tag : q.selected a.choices.toArray <;>
    cases h : q.test <;>
    simp only [step,words,scratch,if_neg on,Accept,tag,h,Test.left,Test.right,Gate.holds,
      arg_read,Test.Holds] at px py ⊢ <;>
    simp [px,py,active,tag,Stores,one,Nat.add_assoc] <;> omega

end Job
#print axioms Job.bound
#print axioms Job.exact_step

def Pins (v : Values) (i : Nat) (slots : Record.Slots) :=
  ∀ j k, slots[j]? = some (some k) → v (i+j) = k

theorem pins_append {left right : Record.Slots} :
    Pins v next (left ++ right) ↔ Pins v next left ∧ Pins v (next+left.length) right := by
  constructor
  · intro pinned
    constructor
    · intro j k hit
      apply pinned
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]
    · intro j k hit
      rw [Nat.add_assoc]
      apply pinned
      simp [List.getElem?_append_right,hit]
  · rintro ⟨l,r⟩ j k hit
    by_cases small : j < left.length
    · rw [List.getElem?_append_left small] at hit
      exact l j k hit
    · have step := Nat.le_of_not_lt small
      rw [List.getElem?_append_right step] at hit
      simpa [Nat.add_assoc,Nat.add_sub_of_le step] using r _ k hit

theorem pins_store {xs : List Nat} (p : Pins v next (xs.map some)) : Stores v next xs := by
  rw [Compare.stores_values]
  intro j lt
  apply p
  simp [lt]

theorem pinned {slots : Record.Slots} {ws xs : List Nat}
    (h : Binds slots ws xs) (kept : Stores v next xs) : Pins v next slots := by
  intro j k seen
  have read := h.literal seen
  have inside := (List.getElem?_eq_some_iff.mp seen).choose
  rw [← h.width] at inside
  simpa [Record.values,inside,(Compare.stores_values ..).mp kept j inside] using read

variable {qs : List Job}

theorem bound (fits : ∀ q ∈ qs, Fits a.values.length q) (small : Small a.values) :
    Binds (qs.flatMap Job.slots) (qs.flatMap (Job.words a)) (qs.flatMap (Job.cells a)) ∧
    Small (qs.flatMap (Job.cells a)) := by
  induction qs with
  | nil => exact ⟨.nil,by simp [Small]⟩
  | cons q qs ih =>
    obtain ⟨b,r⟩ := Job.bound (fits q List.mem_cons_self) small
    obtain ⟨bs,rs⟩ := ih (fun _ h => fits _ (List.mem_cons_of_mem _ h))
    exact ⟨bind_append b bs,List.forall_mem_append.mpr ⟨r,rs⟩⟩

theorem emit_iff (one : v 0 = 1) (fits : ∀ q ∈ qs, Fits a.values.length q)
    (small : Small a.values) (payload : Stores v input a.values)
    (active : ∀ q ∈ qs, Selected v a q) (held : Pins v next (qs.flatMap Job.slots)) :
    Accept (emit input next qs) v ↔
      (∀ q ∈ qs, q.Enabled a) ∧ Stores v next (qs.flatMap (Job.cells a)) := by
  induction qs generalizing next with
  | nil => simp [emit,Accept,Stores]
  | cons q qs ih =>
    rw [List.flatMap_cons,pins_append] at held
    rw [List.forall_mem_cons] at fits active
    have stored := pins_store (pins_append.mp held.1).1
    have len := (Job.bound fits.1 small).1.width
    rw [emit,independent,Job.exact_step one fits.1 payload active.1 stored,
      ih fits.2 active.2 held.2,List.forall_mem_cons,List.flatMap_cons,Compare.stores_append,len]
    simp only [Job.cells,Compare.stores_append,stored,true_and]
    exact and_and_and_comm

#print axioms emit_iff
end No.ChoiceRelation.Payload
