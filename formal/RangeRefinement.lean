import RangeReplay

/- The synthesis decoder chooses a head, then chooses a checked operand
   spine uniformly within that head. These are two requests on the same
   cursor. Measure the inner cells at the depth after the first request. -/
namespace No.RangeBound
open Window (Bits scan)

def Request.width (r : Request) (w : Window) :=
  r.boundary w (r.index+1) - r.boundary w r.index

-- Rescaling during renormalization changes the local width and depth
-- together. A singleton returns the entire cursor, including unused bits.
structure Cursor.Child (s : Cursor) (r : Request) (t : Cursor) : Prop where
  legal : r.valid
  inside : r.index < r.count
  forced : r.count = 1 → t = s
  finer : s.window.depth ≤ t.window.depth
  low : t.window.origin t.used + t.window.low =
    (s.window.origin s.used + r.boundary s.window r.index) * 2^(t.window.depth-s.window.depth)
  high : t.window.origin t.used + t.window.high =
    (s.window.origin s.used + r.boundary s.window (r.index+1)) * 2^(t.window.depth-s.window.depth)

variable {s h t : Cursor} {input : Bits} {r : Request}

theorem Cursor.Child.width (step : s.Child r t) :
    t.window.high - t.window.low = r.width s.window * 2^(t.window.depth-s.window.depth) := by
  rw [← Nat.add_sub_add_left (t.window.origin t.used),step.high,step.low,
    ← Nat.sub_mul,Nat.add_sub_add_left,Request.width]

theorem Cursor.Valid.child (ok : s.Valid input) (hit : s.take r = some t) : s.Child r t := by
  rw [take] at hit
  split at hit <;> try contradiction
  rename_i legal
  have part := r.partition legal ok.room
  split at hit
  · rename_i one
    split at hit <;> try contradiction
    rename_i zero
    cases hit
    have last := part.last
    rw [one] at last
    exact ⟨legal,by omega,fun _ => rfl,Nat.le_refl _,
      by simp [zero,part.first],by simp [zero,last]⟩
  rename_i many
  let cut := r.boundary s.window
  let probe := scan r.count cut s.window s.rest
  change (if probe.choice = some r.index then some ⟨probe.state cut,
    s.used ++ s.rest.take (s.rest.length-probe.unused.length),probe.unused⟩ else none) = some t at hit
  split at hit <;> try contradiction
  rename_i chosen
  obtain ⟨used,words,fit⟩ := Window.scanned ok.range part s.rest
  change probe.Fits s.window cut r.count (s.used ++ used) at fit
  have consume : s.rest.take (s.rest.length-probe.unused.length) = used := by
    have size : s.rest.length = used.length + probe.unused.length :=
      (congrArg List.length words).trans List.length_append
    rw [size,Nat.add_sub_cancel]
    conv => lhs; rw [words,List.take_left]
  rw [consume] at hit
  cases hit
  obtain ⟨inside,_,norm⟩ := fit.selected part ok.range.bounds.2.2.2 chosen
  have offset : (probe.target cut r.index).origin (s.used ++ used) = s.window.origin s.used := by
    have committed := ok.range.committed
    simp only [Window.origin,Window.Read.target,fit.first,fit.delayed,
      List.take_append_of_le_length (by omega : s.window.emitted ≤ s.used.length)]
  have depth : (probe.target cut r.index).depth = s.window.depth := fit.same
  have lo := norm.left
  have hi := norm.right
  rw [offset,depth] at lo hi
  exact ⟨legal,inside,fun e => (many e).elim,Nat.le_trans (Nat.le_of_eq depth.symm) norm.increase,lo,hi⟩

variable {n low high j : Nat} {cut : Nat → Nat}

-- The child widths telescope, even when clamping or rounding makes
-- adjacent widths unequal. Each half-open cell belongs to one ordinal.
theorem Partition.total (part : Partition n low high cut) :
    ((List.range n).map fun k => cut (k+1) - cut k).sum = high - low := by
  have upto (i : Nat) (le : i ≤ n) :
      ((List.range i).map fun k => cut (k+1) - cut k).sum + low = cut i := by
    induction i with
    | zero => simpa using part.first.symm
    | succ i ih =>
      have := part.rises i le
      specialize ih (by omega)
      rw [List.range_succ,List.map_append,List.sum_append_nat,List.map_singleton,List.sum_cons,List.sum_nil]
      omega
  have eq := upto n (Nat.le_refl _)
  rw [part.last] at eq
  omega

theorem Partition.exclusive (part : Partition n low high cut) {addr}
    (left : low ≤ addr) (right : addr < high) (k : Nat) :
    locate n cut addr = k ↔ k < n ∧ cut k ≤ addr ∧ addr < cut (k+1) := by
  obtain ⟨bound,lo,hi⟩ := part.located left right
  constructor
  · rintro rfl
    exact ⟨bound,lo,hi⟩
  rintro ⟨inside,l,r⟩
  have mono {a b} (le : a ≤ b) (valid : b ≤ n) : cut a ≤ cut b := by
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact Nat.le_refl _
    exact Nat.le_of_lt (part.strict lt valid)
  rcases Nat.lt_trichotomy (locate n cut addr) k with lt|eq|gt
  · exact (Nat.not_le_of_lt hi (Nat.le_trans (mono lt (Nat.le_of_lt inside)) l)).elim
  · exact eq
  · exact (Nat.not_le_of_lt r (Nat.le_trans (mono gt (Nat.le_of_lt bound)) lo)).elim

-- A uniform share gets one cell above the quotient when adding the
-- next share carries the remainder over the denominator.
theorem uniform_width (pos : 0 < n) (w : Window) (k : Nat) :
    let width := w.high - w.low
    uniform n w.low w.high (k+1) - uniform n w.low w.high k =
      width / n + if n ≤ width*k % n + width % n then 1 else 0 := by
  dsimp only
  rw [uniform,uniform,Nat.add_sub_add_left,Nat.mul_succ,Nat.add_div pos,
    Nat.add_assoc,Nat.add_sub_cancel_left]

-- At the selected head's depth all spine ordinals share a common
-- grid. No second weight vector participates in this partition.
def Window.share (w : Window) (n k : Nat) :=
  uniform n w.low w.high (k+1) - uniform n w.low w.high k

structure Refinement (s : Cursor) (head : Request) (h : Cursor) (n : Nat) : Prop where
  selected : s.Child head h
  partition : Partition n h.window.low h.window.high (uniform n h.window.low h.window.high)
  total : ((List.range n).map (h.window.share n)).sum =
    head.width s.window * 2^(h.window.depth-s.window.depth)
  balanced : ∀ k < n, ∀ l < n, h.window.share n k ≤ h.window.share n l + 1

-- The complete group already has a budget before enough bits are
-- available to choose a particular spine.
theorem Cursor.Valid.group (ok : s.Valid input) (head : s.take r = some h)
    (size : 0 < n ∧ n ≤ 2^30) : Refinement s r h n := by
  have selected := ok.child head
  have room := (ok.step head).room
  have part : Partition n h.window.low h.window.high (uniform n h.window.low h.window.high) :=
    even size.1 (by omega)
  refine ⟨selected,part,part.total.trans selected.width,?_⟩
  intro k _ l _
  unfold Window.share
  rw [uniform_width size.1,uniform_width size.1]
  split <;> split <;> omega

theorem Cursor.singleton (h : Cursor) : h.take ⟨1,[],0⟩ = some h := by
  simp [take,Request.valid]

-- Use the same cursor for both decisions. At the final depth, the
-- exact width is the chosen local share scaled by renormalization.
theorem Cursor.Valid.refined (ok : s.Valid input) (head : s.take r = some h)
    (spine : h.take ⟨n,[],j⟩ = some t) :
    Refinement s r h n ∧ h.Child ⟨n,[],j⟩ t ∧ t.Valid input ∧
    t.window.high - t.window.low =
      h.window.share n j * 2^(t.window.depth-h.window.depth) := by
  have valid := ok.step head
  have chosen := valid.child spine
  have size : 0 < n ∧ n ≤ 2^30 := by simpa [Request.valid] using chosen.legal
  exact ⟨ok.group head size,chosen,valid.step spine,chosen.width⟩

-- The displayed receipt at the final precision carries exactly this
-- share. The decoder may have doubled its local coordinates meanwhile.
theorem Cursor.Valid.displayed {α : Type} (ok : s.Valid input) (head : s.take r = some h)
    (spine : h.take ⟨n,[],j⟩ = some t) (answer : Option α) :
    (DyadicExposure.aligned t.window.depth (t.receipt answer).observation).width =
      h.window.share n j * 2^(t.window.depth-h.window.depth) := by
  obtain ⟨_,_,last,width⟩ := ok.refined head spine
  change (DyadicExposure.aligned t.window.depth (t.window.observe t.used answer)).width = _
  rw [(last.range.exact answer).2,Exposure.Path.width]
  simpa [Nat.add_sub_add_left] using width

#print axioms Cursor.Valid.displayed
#print axioms Cursor.Valid.child
#print axioms Cursor.Child.width
#print axioms Partition.total
#print axioms Partition.exclusive
#print axioms uniform_width
#print axioms Cursor.singleton
#print axioms Cursor.Valid.group
#print axioms Cursor.Valid.refined

-- Two operands under the first head share three quarters of the root.
-- The pending prefix identifies that head without selecting an operand.
#guard Id.run do
  let head : Request := ⟨2,[3,1],0⟩
  let offered := fun bits j => replay bits [head,⟨2,[],j⟩]
  let some left := offered [false,true,false] 0 | return false
  let some right := offered [true,false] 1 | return false
  let some forced := replay [true,true,false] [⟨2,[3,1],1⟩,⟨1,[],0⟩] | return false
  let showAt := fun (s : Cursor) => DyadicExposure.aligned 3 (s.receipt (some ())).observation
  return (replay [false] [head]).isSome && (offered [false] 0).isNone &&
    (showAt left).lo == 0 && (showAt left).hi == 3 &&
    (showAt right).lo == 3 && (showAt right).hi == 6 &&
    (showAt forced).lo == 6 && (showAt forced).hi == 8 && forced.rest == [false]

-- Three ordinals divide one half of the root. An extra cell goes to
-- the last ordinal. Compare the actual observations at a common depth.
#guard Id.run do
  let head : Request := ⟨2,[1,1],0⟩
  let cells := fun bits j => (replay bits [head,⟨3,[],j⟩]).map fun t =>
    (DyadicExposure.aligned 33 (t.receipt (some ())).observation).width
  let some a := cells [false,false,false] 0 | return false
  let some b := cells [false,true,false,false] 1 | return false
  let some c := cells [false,true,true] 2 | return false
  return a == b && c == b+1 && a+b+c == 2^32 && (cells [false,true,true] 1).isNone

end No.RangeBound
