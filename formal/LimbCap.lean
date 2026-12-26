import LimbCompilerSound
import LimbProtected

/- Every multiplication operand in the emitted plan is read-only.
   The constant bank, digit complements and carry slacks keep each
   factor at most 120 bits through byte packing and affine replay. -/
namespace No.LimbCompiler
set_option autoImplicit false
open LimbDigits (base count top)
open LimbLayout (constants front front_length bounds boundGates)
open LimbWidth (Limit Protected)
open Record (Plan Slots)
open LimbEmit (Block)

variable {p : Plan} {text : String} {d m n i : Nat}

private theorem bounds_safe (w : Nat) (slots : Slots) (a b : Nat) (lo : 6 ≤ i) :
    Block d i i (bounds w slots a b) := by
  refine ⟨lo,Nat.le_refl _,?_⟩
  intro g mem
  suffices ∃ x y z, g = Gate.add x y z ∧ (z = 3 ∨ z = 4) by
    obtain ⟨_,_,z,rfl,h⟩ := this
    exact Or.inl (by omega)
  clear lo
  induction slots generalizing a b with
  | nil => contradiction
  | cons u tail ih =>
    cases u with
    | some => exact ih _ _ mem
    | none =>
      rcases List.mem_append.mp mem with hit|hit
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
        exact ⟨_,_,_,rfl,by split <;> simp⟩
      · exact ih _ _ hit

private theorem blocks_safe {gs : List Gate} (ring : ∀ g ∈ gs, Compare.Ring g)
    (start : 6+n*m ≤ i) (scope : ∀ g ∈ gs, ∀ j ∈ g.reads, j < n) :
    Block (6+n*m) i (i+cost m gs) (blocks m i gs) := by
  induction gs generalizing i with
  | nil => exact ⟨by omega,Nat.le_add_right ..,by simp [blocks]⟩
  | cons g gs ih =>
    simp only [List.forall_mem_cons] at ring scope
    rw [blocks,cost_cons,← Nat.add_assoc]
    exact (LimbEmit.block ring.1 start scope.1).append (ih ring.2 (by omega) scope.2)

private theorem pin (text : String) (p : Plan) (size : count p.width ≤ 5)
    (hi : i < 6) : Limit (rawLayout text p) i := by
  have max := Nat.pow_le_pow_right (by decide : 0 < 2) (LimbDigits.top_le p.width)
  have bound := Nat.mul_le_mul_right base size
  have small : 5 * base < 2^120 := by decide
  have exponent : base = 2^117 := rfl
  have slot : (rawLayout text p).slots[i]? = ((constants p.width).map some)[i]? := by
    simp only [rawLayout,front]
    repeat rw [List.getElem?_append_left (by simp [constants];omega)]
  unfold Limit
  rw [slot]
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [constants] <;> omega

private theorem protected_factor {w : Nat} {slots : Slots} {gs : List Gate}
    (core : p = ⟨240,front w slots ++ List.replicate n none ++ LimbSuffix.slots text,
      boundGates w slots ++ gs⟩)
    (small : ∀ j, j < 6 → Limit p j)
    (safe : Block (6+slots.length*count w) (front w slots).length
      ((front w slots).length+n) p.gates)
    (arg : LimbEmit.Factor (6+slots.length*count w) (front w slots).length
      ((front w slots).length+n) p.gates i) : Protected p i := by
  have lo := front_length w slots
  rcases arg with prior|⟨fromBank,toEnd,read,c,k,gate,cap⟩
  · constructor
    · intro written
      have loc := safe.writes written
      unfold LimbEmit.Source at prior
      unfold LimbEmit.Sink at loc
      omega
    rcases prior with scale|⟨a,b⟩
    · exact .inl (small i (by omega))
    have frontSlot : p.slots[i]? = (front w slots)[i]? := by
      rw [core]
      simp only [List.getElem?_append_left (by simp;omega : i <
        (front w slots ++ List.replicate n none).length),
        List.getElem?_append_left (by omega : i < (front w slots).length)]
    rcases LimbLayout.digit_protected a b with ⟨v,pin,fits⟩|⟨free,c,k,gate,cap⟩
    · exact .inl ⟨v,frontSlot.trans pin,fits⟩
    · exact .inr ⟨frontSlot.trans free,c,k,by rw [core]; exact List.mem_append_left _ gate,
        small k (by omega)⟩
  · refine ⟨read,.inr ⟨?_,c,k,gate,small k cap⟩⟩
    unfold FlowBound.free
    rw [core]
    simp only [List.getElem?_append_left (by simpa using toEnd :
      i < (front w slots ++ List.replicate n none).length),
      List.getElem?_append_right fromBank]
    simp [show i-(front w slots).length < n by omega]

private theorem rawLayout_ring_bits (text : String) (width : p.width ≤ 512)
    (ring : ∀ g ∈ p.gates, Compare.Ring g)
    (scope : ∀ g ∈ p.gates, ∀ j ∈ g.reads, j < p.slots.length) :
    let q := rawLayout text p
    (∀ g ∈ q.gates, Compare.Ring g) ∧
    RetainedBound.bits (Compare.compile q) (CompareWidths.profile q) ≤ 241 := by
  let m := count p.width
  let bank := front p.width p.slots
  let plan := rawLayout text p
  have size : m ≤ 5 := LimbDigits.count_le width
  have start : 6+p.slots.length*m ≤ bank.length := by
    unfold bank
    rw [front_length]
    exact Nat.le_add_right ..
  have safe : Block (6+p.slots.length*m) bank.length
      (bank.length+cost m p.gates) plan.gates :=
    (bounds_safe _ _ _ _ (by omega)).append (blocks_safe ring start scope)
  refine ⟨safe.ring,?_⟩
  apply LimbWidth.retained_bits rfl safe.ring (rawLayout_scope text ring scope)
  intro x y z mem
  have pair := safe.safe _ mem
  have get {i} (arg : LimbEmit.Factor (6+p.slots.length*m) bank.length
      (bank.length+cost m p.gates) plan.gates i) : Protected plan i :=
    protected_factor (text:=text) (gs:=blocks m bank.length p.gates) rfl
      (fun _ => pin text p size) safe arg
  exact ⟨get pair.1,get pair.2.1⟩

private theorem layout_ring_bits (text : String) (width : p.width ≤ 512)
    (ring : ∀ g ∈ p.gates, Compare.Ring g)
    (scope : ∀ g ∈ p.gates, ∀ j ∈ g.reads, j < p.slots.length) :
    let q := layout text p
    (∀ g ∈ q.gates, Compare.Ring g) ∧
    RetainedBound.bits (Compare.compile q) (CompareWidths.profile q) ≤ 241 := by
  have h := LimbSuffix.selected_keeps text p
  exact rawLayout_ring_bits (p := LimbSuffix.effective text p) text
    (Nat.le_trans (LimbSuffix.effective_width_le text p) width)
    (by rw [LimbSuffix.effective_gates]; exact ring) (h.scope scope)

theorem layout_bits (text : String) (width : p.width ≤ 512)
    (ring : ∀ g ∈ p.gates, Compare.Ring g)
    (scope : ∀ g ∈ p.gates, ∀ j ∈ g.reads, j < p.slots.length) :
    let q := layout text p
    RetainedBound.bits (Compare.compile q) (CompareWidths.profile q) ≤ 241 :=
  (layout_ring_bits text width ring scope).2

private theorem Target.properties (t : Target text p)
    (parsed : TextRecord.decodePlan text = some p) :
    (∀ g ∈ t.plan.gates, Compare.Ring g) ∧
    RetainedBound.bits (Compare.compile t.plan) (CompareWidths.profile t.plan) ≤ 241 := by
  obtain ⟨k,w,lo,hi,_⟩ := TextRecord.decoded_layout parsed
  rw [t.built]
  have width : (Compare.compile p).width ≤ 512 := by
    change p.width ≤ 512
    omega
  exact layout_ring_bits text width (Compare.ring _ _ _)
    (Compare.compiled_scope (TextRecord.decoded_scope parsed))

theorem Target.ring (t : Target text p) (parsed : TextRecord.decodePlan text = some p) :
    ∀ g ∈ t.plan.gates, Compare.Ring g :=
  (t.properties parsed).1

theorem Target.zero_cap (t : Target text p) (parsed : TextRecord.decodePlan text = some p) :
    GoldTrial.cap t.plan = 0 :=
  FlowBound.zero_cap (Nat.le_trans (t.properties parsed).2 (by decide))

#print axioms layout_bits
#print axioms Target.ring
#print axioms Target.zero_cap
end No.LimbCompiler
