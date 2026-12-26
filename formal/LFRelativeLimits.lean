import LFRelativeSelect
import LFRelativeSelectComplete
import FlowAdmission
import MarginalBound

/- The public cap follows from the shape of the selector equations,
   including on a branch layout that admits no satisfying assignment. -/
namespace No.LFRelative.Select
set_option autoImplicit false
open FlowBound

variable {bs : Marginal.Banks} {b : Marginal.Block} {i : Nat}

-- Each long row pays for all but two of its inputs in scratch cells.
-- The preceding literal and at least one target fill the other two.
private theorem fan (pass : Marginal.build bs i = some b) (pos : 0 < i) :
    ∀ group ∈ bs, ∀ row ∈ group, row.length ≤ 2^12 := by
  intro group hg row hr
  obtain ⟨k,idx⟩ := List.mem_iff_getElem?.mp hg
  have len := (List.getElem?_eq_some_iff.mp idx).choose
  obtain ⟨_,lo,hi,_⟩ := UnitFlow.emit_row (Marginal.row_iff.mpr ⟨group,idx,hr⟩)
    i 0 (i+bs.length)
  have := (Marginal.limits pass).1
  have := (Marginal.emitted pass).2.1
  omega

-- Two rows at the same target. The singleton gives an upper bound
-- on the target. Transfer it back to every free input of the other row.
private theorem transfer (pass : Marginal.build bs i = some b) (pos : 0 < i)
    {f : Nat → Prop} {h : Nat → Nat} (closed : Closed b.gates h f)
    (room : ∀ j, 0 < j → j < i+b.slots.length → f j) :
    ∀ group ∈ bs, ∀ x, [x] ∈ group → h x ≤ 1 →
      ∀ row ∈ group, (∀ y ∈ row, y ≠ 0) → ∀ y ∈ row, h y ≤ 1 := by
  intro group hg x singleton small row hr live
  obtain ⟨k,idx⟩ := List.mem_iff_getElem?.mp hg
  have len := (List.getElem?_eq_some_iff.mp idx).choose
  obtain ⟨emit,size,_⟩ := Marginal.emitted pass
  rw [emit] at closed
  obtain ⟨a,_,_,one⟩ := UnitFlow.emit_row (Marginal.row_iff.mpr ⟨group,idx,singleton⟩)
    i 0 (i+bs.length)
  simp only [List.map_cons,List.map_nil,Nat.zero_add] at one
  have target : h (i+k) ≤ 1 := by
    have head := (BalancedSum.up (B:=1) (closed.mono one)
      (by simpa using small) (by simp; intros; omega) (room _ (by omega) (by omega))).1
    have depth := (BalancedSum.depth_le_iff [x] 0).mpr (by simp)
    omega
  obtain ⟨start,lo,hi,sub⟩ := UnitFlow.emit_row (Marginal.row_iff.mpr ⟨group,idx,hr⟩)
    i 0 (i+bs.length)
  simp at sub
  have fresh (y : Nat) (hy : y ∈ row) : f y := by
    have before := Marginal.before pass y ⟨group,hg,row,hr,hy⟩
    exact room y (Nat.pos_of_ne_zero (live y hy)) (by omega)
  exact (BalancedSum.down (closed.mono sub) target
    (fun j l u => room j (by omega) (by omega)) fresh).1

-- The affine reader may see arbitrary bytes. No addition writes to the
-- selector prefix. All other definitions lie in balanced rows.
private theorem prices (pass : Marginal.build bs i = some b) (pos : 0 < i)
    {f : Nat → Prop} {h : Nat → Nat} (closed : Closed b.gates h f)
    (room : ∀ j, 0 < j → j < i+b.slots.length → f j)
    (seed : Span h 0 i 1) :
    Span h 0 (i+b.slots.length) 13 ∧
    ∀ r, Origin b.gates h r 0 (i+b.slots.length) → Driven b.gates r 32 := by
  have terms := fan pass pos
  have sums := Marginal.honest pass seed closed
    (fun j l => room j (by omega)) terms
  constructor
  · intro j l u
    by_cases prior : j < i
    · have := seed j l prior; omega
    exact sums j (by omega) u
  intro r origin
  have base : Span r 0 i 20 := by
    intro j l u
    rcases origin j l (by omega) with first | ⟨a,c,add,_⟩
    · have := seed j l u; omega
    have := (Marginal.destination pass a c j add).1
    omega
  exact Marginal.driven pass base (fun j l u => Nat.add_le_add_right (sums j l u) 7)
    (fun j _ => origin j (Nat.zero_le j)) terms

variable {n : Nat} {l : Layout} {p : Record.Plan} {tail : Record.Slots}
  {m : Marginal.Block}

private theorem writable
    (ready : Marginal.build bs (1+wireCount l) = some m)
    (layout : p.slots = (slots l ++ m.slots) ++ tail) :
    ∀ j, 0 < j → j < 1+wireCount l+m.slots.length → free p j := by
  intro j pos inside
  cases j with
  | zero => omega
  | succ j =>
    unfold free
    rw [layout, List.getElem?_append_left (by simp [slots]; omega)]
    by_cases wire : j < wireCount l
    · rw [List.getElem?_append_left (by simp [slots]; omega)]
      simp [slots,wire]
    rw [List.getElem?_append_right (by simp [slots]; omega)]
    have index : j+1 - (slots l).length < m.slots.length := by
      simp [slots]; omega
    rw [Marginal.slots ready,List.getElem?_replicate,if_pos index]

variable {q : Tape}

theorem simple (ok : build n l = some q) : FlowBound.Simple q.plan.gates := by
  obtain ⟨_,ready,rfl⟩ := built ok
  exact Marginal.shape ready

-- The suffix may hold arbitrary packed source words. All gate operands
-- and destinations lie strictly before it.
theorem bit_bound (ok : build n l = some q)
    (layout : p.slots = q.plan.slots ++ tail) (gates : p.gates = q.plan.gates) :
    RetainedBound.bits (Compare.compile p) (CompareWidths.profile p) ≤ 33 := by
  have kind : Simple p.gates := by rw [gates]; exact simple ok
  have pin (j k : Nat) (bound : j < q.plan.slots.length)
      (literal : p.slots[j]? = some (some k)) : k ≤ 1 := by
    rw [layout,List.getElem?_append_left bound] at literal
    exact Nat.le_of_eq (literals ok _ _ literal)
  have reads : ∀ g ∈ p.gates, ∀ j ∈ g.reads, j < q.plan.slots.length := by
    rw [gates]; exact (limits ok).2.2
  obtain ⟨m,ready,rfl⟩ := built ok
  change p.slots = (slots l ++ m.slots) ++ tail at layout
  change p.gates = m.gates at gates
  have closed : Closed m.gates (honest p) (free p) := by rw [← gates]; exact honest_closed p
  have fixed : honest p 0 ≤ 1 := honest_pin (k:=1) (by rw [layout]; rfl) (by decide)
  have room := writable ready layout
  have seed : Span (honest p) 0 (1+wireCount l) 1 := fun j _ =>
    choices_bound fixed (fun g hg =>
      transfer ready (by omega) closed room g (choices_subset n l hg)) j
  obtain ⟨span,drive⟩ := prices ready (by omega) closed room seed
  have len : (tape l m).plan.slots.length = 1+wireCount l+m.slots.length := by
    simp [tape,slots]; omega
  rw [len] at pin reads
  have inside : 1+wireCount l+m.slots.length ≤ p.slots.length := by
    simp [layout,slots]; omega
  apply retained_bits (bits:=13) (depth:=12) kind reads inside pin
  · exact span
  · rw [gates]; exact drive

theorem admission (ok : build n l = some q)
    (layout : p.slots = q.plan.slots ++ tail) (gates : p.gates = q.plan.gates)
    (width : p.width = 256) (decoded : TextRecord.decodePlan (Compare.render p) = some p) :
    Compare.supported p = true ∧ ProtectedSetup.Limits p ∧ GoldTrial.cap p = 0 := by
  have kind : Simple p.gates := by rw [gates]; exact simple ok
  have checked := FlowBound.supported kind decoded
  exact ⟨checked,FlowBound.limits checked width,
    zero_cap (Nat.le_trans (bit_bound ok layout gates) (by decide))⟩

#print axioms simple
#print axioms bit_bound
#print axioms admission
end No.LFRelative.Select
