import LimbCompiler

/- The admission fold computes both lengths of the actual layout.
   It need not allocate any limb cells or generate the gates. -/
namespace No.LimbCompiler
open LimbEmit (column columnCost cells rows)
open LimbDigits (count)
open LimbSuffix (charge)
set_option autoImplicit false

private theorem column_length (m x y z mul k i) :
    (column m x y z mul k i).length = columnCost m mul k + if k+1 = m then 1 else 0 := by
  have sums (j xs) : (LimbEmit.sumGates j xs).length = xs.length-1 := by
    unfold LimbEmit.sumGates
    split <;> simp [BalancedSum.equation_length] <;> omega
  cases mul <;> by_cases last : k+1 = m <;>
    simp [column,columnCost,LimbEmit.finish,sums,LimbEmit.products,LimbEmit.productCount,
      LimbEmit.inputs_length,last] <;> omega

private theorem rows_length {m x y z mul k r i} (len : k+r = m) (pos : 0 < r) :
    (rows m x y z mul r k i).length = cells m mul r k + 1 := by
  induction r generalizing k i with
  | zero => omega
  | succ r ih =>
    rw [rows,List.length_append,column_length,cells]
    cases r with
    | zero => simp [show k+1 = m by omega,rows,cells]
    | succ r => rw [ih (by omega) (by omega),if_neg (by omega)]; omega

private theorem bounds_length (w : Nat) (ss : Record.Slots) (i j : Nat) :
    (LimbLayout.bounds w ss i j).length = count w * ss.count none := by
  induction ss generalizing i j with
  | nil => simp [LimbLayout.bounds]
  | cons x xs ih =>
    cases x <;> simp [LimbLayout.bounds,ih,Nat.mul_succ] <;> omega

variable {m : Nat}

private theorem charge_eq (size : 1 ≤ m ∧ m ≤ 5) (i s g : Nat) (op : Gate)
    (ring : Compare.Ring op) :
    charge m (s,g) op =
      some (s+LimbEmit.cost m op,g+(LimbEmit.emit m i op).length) := by
  have rowCount : ∀ x y z mul i, (rows m x y z mul m 0 i).length = cells m mul m 0 + 1 :=
    fun _ _ _ _ _ => rows_length (Nat.zero_add m) size.1
  cases op <;> try contradiction
  all_goals
    simp only [charge,LimbEmit.cost,LimbEmit.emit,List.length_map,List.length_append,
      rowCount,LimbEmit.high,List.length_flatMap,List.length_range',List.length_range]
    obtain rfl|rfl|rfl|rfl|rfl : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
    all_goals rfl

private theorem fold_iff (size : 1 ≤ m ∧ m ≤ 5) (gs : List Gate) (i s g u v : Nat) :
    gs.foldlM (charge m) (s,g) = some (u,v) ↔
      (∀ op ∈ gs, Compare.Ring op) ∧ s+cost m gs = u ∧ g+(blocks m i gs).length = v := by
  induction gs generalizing i s g with
  | nil => simp [blocks,cost]
  | cons op gs ih =>
    simp only [List.foldlM_cons,List.forall_mem_cons]
    by_cases ring : Compare.Ring op
    · rw [charge_eq size i s g op ring]
      simp only [Option.bind_eq_bind,Option.bind_some,ring,true_and,blocks,List.length_append]
      rw [ih (i+LimbEmit.cost m op)]
      simp [cost,Nat.add_assoc]
    · cases op <;> simp [Compare.Ring] at ring <;> simp [charge,Compare.Ring]

theorem fullCost_iff (text : String) (r : Record.Plan) (s g : Nat)
    (size : 1 ≤ count r.width ∧ count r.width ≤ 5) :
    LimbSuffix.fullCost text r = some (s,g) ↔
      (∀ op ∈ r.gates, Compare.Ring op) ∧
      (rawLayout text r).slots.length = s ∧ (rawLayout text r).gates.length = g := by
  dsimp only [LimbSuffix.fullCost]
  rw [← show count r.width = (r.width+116)/117 by rfl]
  rw [fold_iff size r.gates (LimbLayout.front r.width r.slots).length]
  simp only [rawLayout,LimbLayout.boundGates,List.length_append,bounds_length,
    List.length_replicate,LimbSuffix.length,LimbLayout.front_length]
  rw [Nat.mul_comm r.slots.length,Nat.mul_comm (r.slots.count none)]
  simp only [and_congr_right_iff]
  intro _
  omega

theorem cost_iff (text : String) (r : Record.Plan) (s g : Nat)
    (size : 1 ≤ count r.width ∧ count r.width ≤ 5) :
    LimbSuffix.cost text r = some (s,g) ↔
      (∀ op ∈ r.gates, Compare.Ring op) ∧
      (layout text r).slots.length = s ∧ (layout text r).gates.length = g := by
  have le := LimbSuffix.effective_width_le text r
  have pos := LimbSuffix.effective_pos text (r := r) (by unfold count at size; omega)
  rw [LimbSuffix.cost_selected,fullCost_iff _ _ _ _
    (by unfold count at *; omega),LimbSuffix.effective_gates]
  rfl

-- A failed one-digit preflight rules out every positive width, including
-- the previously selected narrower banks.
theorem room_of_fits {text : String} {r : Record.Plan} (pos : 0 < r.width)
    (fits : (rawLayout text r).slots.length ≤ 4096) :
    LimbSuffix.room text r = true := by
  simp only [rawLayout,List.length_append,List.length_replicate,LimbSuffix.length,
    LimbLayout.front_length] at fits
  have digits := LimbDigits.positive pos
  have all := Nat.mul_le_mul_left r.slots.length digits
  have priv := Nat.mul_le_mul_left (r.slots.count none) digits
  unfold LimbSuffix.room
  exact decide_eq_true (by omega)

#print axioms room_of_fits

theorem layout_preserved {text : String} {r : Record.Plan}
    (size : 1 ≤ count r.width ∧ count r.width ≤ 5)
    (ring : ∀ op ∈ r.gates, Compare.Ring op)
    (fits : (rawLayout text r).slots.length ≤ 4096)
    (few : (rawLayout text r).gates.length ≤ 16384)
    (bytes : (Compare.render (rawLayout text r)).utf8ByteSize ≤ 262144) :
    layout text r = rawLayout text r := by
  have hit := (fullCost_iff text r _ _ size).mpr ⟨ring,rfl,rfl⟩
  have same := LimbSuffix.preferred hit fits few bytes
  rw [layout,LimbSuffix.prefix_preferred (by rw [same]; exact hit) fits few
    (by rw [same]; exact bytes),same]

#print axioms layout_preserved

theorem admitted_lengths {text : String} {r : Record.Plan}
    (ok : LimbSuffix.admit text r = true) :
    (layout text r).slots.length ≤ 4096 ∧ (layout text r).gates.length ≤ 16384 := by
  obtain ⟨_,pos,upper⟩ := LimbSuffix.admit_valid ok
  obtain ⟨s,g,hit,small,few⟩ := LimbSuffix.admit_cost ok
  have size : 1 ≤ count r.width ∧ count r.width ≤ 5 :=
    ⟨LimbDigits.positive pos,LimbDigits.count_le upper⟩
  obtain ⟨_,rfl,rfl⟩ := (cost_iff _ _ _ _ size).mp hit
  exact ⟨small,few⟩

theorem Target.lengths {text : String} {p : Record.Plan} (t : Target text p) :
    t.plan.slots.length ≤ 4096 ∧ t.plan.gates.length ≤ 16384 := by
  rw [t.built]
  exact admitted_lengths t.admitted

#print axioms cost_iff
#print axioms admitted_lengths
#print axioms Target.lengths
end No.LimbCompiler
